#include "build/windows_link.h"
#include "build_progress.h"
#include "codegen_identity.h"
#include "device_toolchain.h"
#include "driver_internal.h"
#include "yugo/device_backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/gpu_profiles.h"
#include "yugo/module_cache.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <chrono>
#include <sstream>
#include <unistd.h>

namespace yugo {
namespace {
#ifndef YUGO_DEFAULT_ELF_LINKER
#define YUGO_DEFAULT_ELF_LINKER "ld.lld"
#endif
#ifndef YUGO_DEFAULT_DSYMUTIL
#define YUGO_DEFAULT_DSYMUTIL "dsymutil"
#endif
template <class Action> auto timed(Compilation& c, std::string name, Action action) {
    auto start = std::chrono::steady_clock::now();
    auto result = action();
    c.timings.push_back({std::move(name), std::chrono::duration<double, std::milli>(
                                              std::chrono::steady_clock::now() - start)
                                              .count()});
    return result;
}
} // namespace
// Binary distributions can move away from the original LLVM installation.
std::string default_coff_linker() {
#ifdef YUGO_DEFAULT_COFF_LINKER
    std::error_code ec;
    if (std::filesystem::is_regular_file(YUGO_DEFAULT_COFF_LINKER, ec)) {
        return YUGO_DEFAULT_COFF_LINKER;
    }
#endif
    return "lld-link";
}
std::string wasm_linker(std::string_view requested) {
    std::error_code ec;
#ifdef YUGO_DEFAULT_WASM_LINKER
    if (requested.empty() && std::filesystem::is_regular_file(YUGO_DEFAULT_WASM_LINKER, ec)) {
        return YUGO_DEFAULT_WASM_LINKER;
    }
#endif
    std::filesystem::path name(requested.empty() ? "wasm-ld" : requested);
    if (!name.has_parent_path()) {
        // Preserve the symlink name: LLD selects its driver from argv[0].
        std::istringstream search(process_environment("PATH").value_or("/usr/bin:/bin"));
        for (std::string directory; std::getline(search, directory, ':');) {
            auto path = std::filesystem::path(directory) / name;
            if (std::filesystem::is_regular_file(path, ec) && access(path.c_str(), X_OK) == 0) {
                return std::filesystem::absolute(path).string();
            }
        }
    }
    return name.string();
}
bool uses_gpu(const mir::Module& module) {
    for (const auto& function : module.functions) {
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if ((in.op == mir::Op::Raw && cfg::raw_gpu_host(in.raw)) ||
                    in.op == mir::Op::GpuSubmit || in.op == mir::Op::GpuHandle) {
                    return true;
                }
            }
        }
    }
    return false;
}
static std::string unsupported_dispatch(const DeviceTarget& target) {
    if (target.api == DeviceApi::Metal) {
        return "code generation for the GPU target " + target.name +
               " is unsupported; use a Metal target or --interpret";
    }
    auto flag = target.api == DeviceApi::Vulkan ? "--emit-spirv" : "--emit-ptx";
    return "native dispatch for " + target.name + " is unsupported; use " + flag +
           " for a host application or --interpret";
}
bool device_artifacts(Compilation& c, GpuLibrary mode, DeviceArtifacts& artifacts,
                      LibraryObjectCache* device_cache) {
    artifacts = {};
    auto cuda =
        std::find_if(c.options.devices.begin(), c.options.devices.end(),
                     [](const DeviceTarget& target) { return target.api == DeviceApi::Cuda; });
    if (assembles_cuda(mode) && cuda == c.options.devices.end()) {
        std::string flag = mode == GpuLibrary::Hybrid ? "hybrid" : "cubin";
        c.diagnostics.error("E0608", {},
                            "--gpu-library=" + flag + " needs a CUDA target such as sm_86");
        return false;
    }
    if (cuda != c.options.devices.end() && (!c.module.entries.empty() || uses_gpu(c.module))) {
        if (std::any_of(c.options.devices.begin(), c.options.devices.end(),
                        [](const DeviceTarget& target) { return target.api != DeviceApi::Cuda; })) {
            c.diagnostics.error("E0608", {},
                                "native CUDA requires only CUDA profiles; use --gpu-target=" +
                                    cuda->name + " or --interpret");
            return false;
        }
        if (!validate_cuda_host(c, mode)) {
            return false;
        }
        if (c.module.entries.empty()) {
            // Device.system can be used without a kernel. With no bundle to query,
            // discovery only needs the least demanding requested capability.
            artifacts.api = DeviceApi::Cuda;
            artifacts.target = *std::min_element(c.options.devices.begin(), c.options.devices.end(),
                                                 [](const auto& a, const auto& b) {
                                                     return gpu::cuda_capability(a.name) <
                                                            gpu::cuda_capability(b.name);
                                                 });
        }
    }
    if (c.module.entries.empty()) {
        return true;
    }
    if (c.module.devices.empty()) {
        c.diagnostics.error("E0608", {},
                            "kernels need a GPU target to build; " + c.module.target.triple +
                                " has none (use --gpu-target, or run them with --interpret)");
        return false;
    }
    // Reject an unsupported profile before running any external tools. A successful
    // build must contain every requested image.
    for (const auto& target : c.options.devices) {
        if (!device_backend(target) || !device_toolchain(target.api)) {
            c.diagnostics.error("E0608", {}, unsupported_dispatch(target));
            return false;
        }
    }
    auto emit = [&](const mir::Module& module, const device::Program* program, DeviceImage& image) {
        const auto* profile = module.device_target();
        const auto* backend = profile ? device_backend(*profile) : nullptr;
        const auto* toolchain = profile ? device_toolchain(profile->api) : nullptr;
        if (!backend || !toolchain || !program) {
            c.diagnostics.error("E0608", {}, "missing GPU program or device toolchain");
            return false;
        }
        auto phase = std::string(backend->language());
        if (!c.device_variants.empty()) {
            phase = profile->name + "/" + phase;
        }
        auto code = timed(c, phase, [&] { return backend->emit(module, *program, c.sources); });
        if (code.problem) {
            auto message = code.problem->message;
            if (!c.device_variants.empty()) {
                message = profile->name + ": " + message;
            }
            c.diagnostics.error("E0608", code.problem->span, std::move(message));
            return false;
        }
        image.target = *profile;
        image.api = profile->api;
        image.language = profile->name;
        image.format = code.format;
        image.bytes = std::move(code.bytes);
        image.sites = std::move(code.sites);
        if (!toolchain->finish(c, mode, image, device_cache)) {
            return false;
        }
        image.entries = device::reflect(module, *program);
        if (image.entries.size() > 1 && code.ptx_offsets.size() == image.entries.size() &&
            (image.format == YUGO_GPU_FORMAT_PTX || !image.fallback_ptx.empty())) {
            for (size_t i = 0; i < image.entries.size(); ++i) {
                image.entries[i].ptx_offset = code.ptx_offsets[i];
            }
        }
        return true;
    };
    DeviceArtifacts result;
    if (!emit(c.module, c.device.get(), result)) {
        return false;
    }
    result.additional.reserve(c.device_variants.size());
    for (const auto& variant : c.device_variants) {
        if (!emit(variant.module, variant.device.get(), result.additional.emplace_back())) {
            return false;
        }
    }
    artifacts = std::move(result);
    return true;
}
bool links_gpu_runtime(const Compilation& c) {
    return std::any_of(c.source_modules.begin(), c.source_modules.end(),
                       [](const SourceModule& module) { return module.name == "gpu"; }) &&
           uses_gpu(c.module);
}
DeviceApi gpu_runtime_api(const Compilation& c) {
    auto target = c.module.device_target();
    return target ? target->api : DeviceApi::Metal;
}
std::vector<std::filesystem::path> runtime_archives(const Compilation& c,
                                                    const BuildOptions& options) {
    std::vector<std::filesystem::path> result;
    const auto& target = c.module.target;
    if (target.runtime_profile.external()) {
        result.push_back(c.options.runtime_archive);
    } else if (target.has_runtime() || target.is_wasm()) {
        result.push_back(options.runtime.empty() ? default_runtime(target, options.compiler)
                                                 : options.runtime);
    }
    if (links_gpu_runtime(c) &&
        (target.os == OperatingSystem::MacOS || gpu_runtime_api(c) == DeviceApi::Cuda)) {
        if (const auto* toolchain = device_toolchain(gpu_runtime_api(c))) {
            if (auto archive = toolchain->runtime_archive(options); !archive.empty()) {
                result.push_back(std::move(archive));
            }
        }
    }
    return result;
}
std::filesystem::path default_runtime(const TargetInfo& target, const std::string& compiler) {
    auto installed = [&](std::string_view relative) -> std::filesystem::path {
        if (compiler.empty()) {
            return {};
        }
        std::error_code ec;
        auto path =
            std::filesystem::weakly_canonical(compiler, ec).parent_path().parent_path() / relative;
        return !ec && std::filesystem::is_regular_file(path) ? path : std::filesystem::path{};
    };
    if (target.is_wasm()) {
        if (auto path = installed(YUGO_INSTALL_LIBDIR "/yugo/wasm32/libyugo_wasm.a");
            !path.empty()) {
            return path;
        }
#ifdef YUGO_BUILD_WASM_ARCHIVE
        return YUGO_BUILD_WASM_ARCHIVE;
#else
        return {};
#endif
    }
    bool instrumented = target.runtime == RuntimeFlavor::Instrumented;
    if (target.os == OperatingSystem::Windows) {
        std::string archive = instrumented ? "yugo_runtime_instrumented.lib" : "yugo_runtime.lib";
        auto relative = (target.uses_libc() ? "hosted/" : "freestanding/") + archive;
        std::string root = target.architecture == Architecture::X86
                               ? (target.simd ? "x86-windows" : "x86-x87-windows")
                               : "x86_64-windows";
        if (auto path = installed(YUGO_INSTALL_LIBDIR "/yugo/" + root + "/" + relative);
            !path.empty()) {
            return path;
        }
#ifdef YUGO_BUILD_WINDOWS_RUNTIME
        return std::filesystem::path(YUGO_BUILD_WINDOWS_RUNTIME).parent_path() / root / relative;
#else
        return {};
#endif
    }
    std::string archive = instrumented ? "libyugo_runtime_instrumented.a" : "libyugo_runtime.a";
    if (target.os == OperatingSystem::Linux && !target.uses_libc()) {
        auto architecture = std::string(architecture_info(target.architecture).name);
        if (target.architecture == Architecture::X86 && !target.simd) {
            architecture += "-x87";
        }
        if (auto path = installed(YUGO_INSTALL_LIBDIR "/yugo/" + architecture +
                                  "-linux/freestanding/" + archive);
            !path.empty()) {
            return path;
        }
#ifdef YUGO_BUILD_LINUX_RUNTIME_ROOT
        auto path = std::filesystem::path(YUGO_BUILD_LINUX_RUNTIME_ROOT) /
                    (architecture + "-linux") / "freestanding" / archive;
        return std::filesystem::is_regular_file(path) ? path : std::filesystem::path{};
#else
        return {};
#endif
    }
    if (auto path = installed(YUGO_INSTALL_LIBDIR "/" + archive); !path.empty()) {
        return path;
    }
    return instrumented ? YUGO_BUILD_RUNTIME_INSTRUMENTED : YUGO_BUILD_RUNTIME;
}
#ifdef YUGO_HAS_LLVM
namespace {
std::string record_configuration(const Compilation& c, const BackendOptions& backend) {
    const auto& module = c.module;
    return sha256_hex(
        "yugo-modul-configuration-1\n" + module.target.triple + "\n" +
        std::to_string(backend.optimization) + "\n" +
        std::to_string(static_cast<int>(backend.debug_info)) + "\n" +
        std::to_string(module.overflow_checked) + std::to_string(module.borrow_checked) +
        std::to_string(backend.instrument_functions) + std::to_string(backend.entry_wrapper) +
        "\n" + std::to_string(static_cast<int>(c.options.profile)) + "\n" +
        std::to_string(c.options.test) + std::to_string(c.options.asm_references) +
        "/gpu=" + c.device_identity() + module.target.runtime_profile.identity());
}
std::string source_digest(const Compilation& c, SourceModuleId id) {
    const auto& module = c.source_modules[id.value];
    Sha256 digest;
    digest.update("yugo-modul-sources-1\n" + module.name + "\n");
    for (auto file : module.files) {
        const auto& source = c.sources.file(file);
        digest.update(std::to_string(source.name.size()) + ":" + source.name + "\n" +
                      std::to_string(source.text.size()) + ":");
        digest.update(source.text);
    }
    resource_key(c, id.value, digest);
    return hex_digest(digest.finish());
}
std::string unit_configuration(const Compilation& c, const BackendOptions& backend,
                               const BuildOptions& options) {
    auto identity = compiler_identity(options.compiler);
    if (!identity) {
        return {};
    }
    std::ostringstream out;
    out << "compiler " << *identity << "\n" << YUGO_CODEGEN_IDENTITY << "\n";
    out << "profile " << static_cast<int>(c.options.profile) << " test " << c.options.test
        << " safety " << static_cast<int>(c.options.default_safety) << " checks "
        << c.module.overflow_checked << c.module.borrow_checked << c.options.asm_references
        << " gpu " << c.device_identity() << "\n";
    out << "backend " << static_cast<int>(backend.kind) << ' ' << backend.optimization << ' '
        << backend.entry_wrapper << ' ' << static_cast<int>(backend.debug_info) << ' '
        << backend.instrument_functions << backend.keep_unreferenced << backend.report_passes
        << backend.sign_return_address << backend.branch_targets << backend.strict_align << ' '
        << static_cast<int>(backend.trap_messages) << ' ' << backend.max_frame << ' '
        << backend.stack_report << "\n";
    // The version is part of LLVM's triple (target_llvm_triple), not of TargetInfo::triple.
    out << "llvm-triple " << target_llvm_triple(c.module.target) << "\n";
    for (const auto& [from, to] : c.sources.output_paths().rules()) {
        out << "map " << from.size() << ':' << from << ' ' << to.size() << ':' << to << "\n";
    }
    if (backend.debug_info != DebugInfoLevel::None) {
        std::error_code ec;
        auto directory = std::filesystem::current_path(ec);
        out << "directory " << (ec ? std::string("?") : directory.string()) << "\n";
    }
    return sha256_hex(out.str());
}
std::map<uint32_t, BackendOptions::PreloadedObject>
recorded_objects(const Compilation& c, const BackendOptions& backend, const BuildOptions& options,
                 const std::vector<std::string>& keys) {
    std::map<uint32_t, BackendOptions::PreloadedObject> objects;
    if (options.module_records.empty() || !options.module_cache) {
        return objects;
    }
    ModuleRecordStore store(options.module_records /
                            record_configuration(c, backend).substr(0, 16));
    for (uint32_t m = 1; m < keys.size(); ++m) {
        if (keys[m].empty()) {
            continue;
        }
        auto record = store.load(c.source_modules[m].name);
        if (!record || record->source_key != keys[m]) {
            continue;
        }
        if (auto bytes = options.module_cache->load(record->object)) {
            objects[m] = {record->object, std::move(*bytes)};
        }
    }
    return objects;
}
std::string record_unit(const Compilation& c, const BackendOptions& backend,
                        const std::filesystem::path& records, const UnitObject& unit,
                        const std::string& source_key) {
    if (unit.key.empty()) {
        return {};
    }
    if (unit.unit == 0 || unit.unit >= c.source_modules.size()) {
        // The program unit depends on every module: it has no record of its own.
        return unit.reused ? "object-unchanged" : "program-unit";
    }
    ModuleRecord current;
    current.compiler = YUGO_CODEGEN_IDENTITY;
    current.configuration = record_configuration(c, backend);
    current.module = unit.name;
    current.sources = source_digest(c, SourceModuleId{unit.unit});
    current.object = unit.key;
    current.object_bytes = unit.bytes.size();
    current.source_key = source_key;
    std::vector<bool> seen(c.source_modules.size(), false);
    std::vector<uint32_t> pending{unit.unit};
    seen[unit.unit] = true;
    while (!pending.empty()) {
        auto next = pending.back();
        pending.pop_back();
        for (const auto& import : c.source_modules[next].imports) {
            auto target = import.target.value;
            if (target && target < seen.size() && !seen[target]) {
                seen[target] = true;
                pending.push_back(target);
                current.dependencies.push_back(
                    {c.source_modules[target].name, source_digest(c, SourceModuleId{target})});
            }
        }
    }
    std::sort(current.dependencies.begin(), current.dependencies.end(),
              [](const auto& a, const auto& b) { return a.module < b.module; });
    if (records.empty()) {
        return unit.skipped ? "record-hit" : unit.reused ? "object-unchanged" : "no-record";
    }
    ModuleRecordStore store(records / current.configuration.substr(0, 16));
    auto previous = store.load(unit.name);
    auto reason = unit.skipped  ? std::string("record-hit")
                  : unit.reused ? std::string("object-unchanged")
                                : module_rebuild_reason(previous, current);
    if (!previous || !(*previous == current)) {
        store.store(current);
    }
    return reason;
}
} // namespace
#endif
BuildResult build_executable(Compilation& c, const BuildOptions& options) {
    return build_executable(c, options, nullptr, {});
}

BuildResult build_executable(Compilation& c, const BuildOptions& options, BuildProgress* progress,
                             std::string_view project_name) {
    BuildResult result;
#ifdef YUGO_HAS_LLVM
    auto backend = options.backend;
    backend.kind = OutputKind::Object;
    const auto& profile = c.module.target.runtime_profile;
    if (profile.provider() ||
        (profile.external() && (!options.runtime.empty() || options.linker_script.empty()))) {
        c.diagnostics.error("E0855", {},
                            "a runtime profile image needs a linker script and no process runtime "
                            "override. Compile providers separately with -c");
        return result;
    }
    if (c.module.target.is_wasm()) {
        if (!options.objects.empty() || !options.runtime.empty() ||
            !options.linker_script.empty()) {
            c.diagnostics.error("E0842", {},
                                "wasm32 modules cannot use native link objects, "
                                "a runtime override or a linker script");
            return result;
        }
        if (!options.stack_usage.empty() || !options.gpu_runtime.empty()) {
            c.diagnostics.error("E0842", {},
                                "wasm32 does not support stack reports or a GPU runtime");
            return result;
        }
        if (c.module.main ||
            !std::ranges::any_of(c.module.functions, [](const auto& fn) { return fn.exported; })) {
            c.diagnostics.error("E0853", {},
                                "a wasm32 module needs at least one @export(\"C\") "
                                "function and no main function");
            return result;
        }
        backend.entry_wrapper = false;
    }
    if (options.windows_gui &&
        (options.emit_dll || c.module.target.os != OperatingSystem::Windows)) {
        c.diagnostics.error("E0300", {}, "the GUI subsystem requires a Windows executable");
        return result;
    }
    if (options.emit_dll) {
        auto exported = [](const auto& item) { return item.exported; };
        if (c.module.target.os != OperatingSystem::Windows || c.module.main ||
            options.output.extension() != ".dll" ||
            (!std::ranges::any_of(c.module.functions, exported) &&
             !std::ranges::any_of(c.module.globals, exported))) {
            c.diagnostics.error("E0300", {},
                                "a Windows DLL needs a .dll output, at least one "
                                "@export and no main function");
            return result;
        }
        backend.entry_wrapper = false;
    }
    DeviceArtifacts artifacts;
    if (!device_artifacts(c, options.gpu_library, artifacts, options.device_cache.get())) {
        return result;
    }
    std::vector<std::string> gpu_link;
    if (links_gpu_runtime(c)) {
        const auto* toolchain = device_toolchain(gpu_runtime_api(c));
        if (!toolchain) {
            c.diagnostics.error("E0608", {}, unsupported_dispatch(*c.module.device_target()));
            return result;
        }
        if (gpu_runtime_api(c) == DeviceApi::Metal &&
            c.module.target.os != OperatingSystem::MacOS) {
            c.diagnostics.error("E0608", {},
                                "native GPU programs need macOS (Metal); run them "
                                "with --interpret");
            return result;
        }
        if (!toolchain->link(c, options, gpu_link)) {
            return result;
        }
    }
    if (!artifacts.target.name.empty()) {
        backend.device = &artifacts;
    }
    BackendOutput emitted;
    bool units = false;
    if (options.module_objects || options.module_cache) {
        c.scope_statistics.unit_fallback = unit_emission_blocker(c.module, backend);
        units = c.scope_statistics.unit_fallback.empty();
    }
    if (units) {
        backend.unit_cache = options.module_cache;
        std::vector<std::string> names;
        for (const auto& module : c.source_modules) {
            names.push_back(module.name);
        }
        // Records whose module source keys are unchanged stand in for the modules' IR, except
        // when the stack analysis reads every unit's code (W0009, --stack-usage).
        std::vector<std::string> keys;
        std::map<uint32_t, BackendOptions::PreloadedObject> recorded;
        if (!options.module_records.empty() && options.module_cache && !backend.stack_report &&
            !c.diagnostics.warning_enabled("W0009")) {
            timed(c, "module-records", [&] {
                if (auto configuration = unit_configuration(c, backend, options);
                    !configuration.empty()) {
                    keys = module_source_keys(c, configuration);
                    recorded = recorded_objects(c, backend, options, keys);
                }
                return true;
            });
        }
        // A module lowered only where reached has no complete unit to generate.
        for (uint32_t m = 0; m < c.unlowered_modules.size(); ++m) {
            if (c.unlowered_modules[m] && (options.check_records || !recorded.contains(m))) {
                result.incomplete = true;
                return result;
            }
        }
        keys.resize(c.source_modules.size());
        backend.preloaded = &recorded;
        backend.check_preloaded = options.check_records;
        auto generated = timed(c, "llvm", [&] {
            return emit_llvm_units(c.module, c.sources, c.diagnostics, backend, names,
                                   options.jobs);
        });
        emitted.success = generated.success && !generated.objects.empty();
        emitted.phases = std::move(generated.phases);
        emitted.functions_emitted = generated.functions_emitted;
        c.scope_statistics.unit_objects = generated.objects.size();
        // The program unit is the primary object; the link step takes the rest in order.
        for (size_t i = 0; i < generated.objects.size(); ++i) {
            const auto& object = generated.objects[i];
            c.scope_statistics.unit_reused += object.reused;
            c.scope_statistics.unit_skipped += object.skipped;
            c.scope_statistics.units.push_back(
                {object.name, object.reused, object.bytes.size(),
                 record_unit(c, backend, options.module_records, object,
                             object.unit < keys.size() ? keys[object.unit] : std::string())});
            if (i == 0) {
                emitted.bytes = std::move(generated.objects[i].bytes);
            } else {
                emitted.library_objects.push_back(std::move(generated.objects[i].bytes));
            }
        }
    } else {
        backend.split_codegen = options.parallel_codegen;
        backend.jobs = options.jobs;
        if (options.codegen_part_instructions) {
            backend.split_instructions = options.codegen_part_instructions;
        }
        emitted = timed(c, "llvm",
                        [&] { return emit_llvm(c.module, c.sources, c.diagnostics, backend); });
        c.scope_statistics.codegen_parts = emitted.codegen_parts;
    }
    for (const auto& phase : emitted.phases) {
        c.timings.push_back({phase.name, phase.milliseconds});
    }
    c.diagnostics.publish_warnings();
    if (!emitted.success || !c.ok()) {
        return result;
    }
    const auto& target = c.module.target;
    if (target.architecture == Architecture::X86 && target.os == OperatingSystem::MacOS) {
        c.diagnostics.error("E0301", {}, "x86-macos supports object emission only; use -c");
        return result;
    }
    const bool darwin_link =
        target.os == OperatingSystem::MacOS && host_operating_system() == OperatingSystem::MacOS;
    if (target.uses_libc() && target.os != OperatingSystem::Windows && !target_is_host(target) &&
        !darwin_link) {
        c.diagnostics.error("E0301", {},
                            "hosted executables must be linked on their target OS; emit an "
                            "object with -c or use Linux --link-libc=off");
        return result;
    }
    TempDirectory temporary;
    bool packaged =
        backend.debug_info != DebugInfoLevel::None && target.os == OperatingSystem::MacOS;
    auto name = options.output.filename().empty() ? std::filesystem::path("program")
                                                  : options.output.filename();
    // The binary keeps its final name so a dSYM bundle's DWARF file matches it.
    auto binary = temporary.path() / name;
    auto object = packaged && options.keep_object
                      ? std::filesystem::path(options.output.string() + ".o")
                      : temporary.path() / "program.o";
    std::string error;
    if (!write_file(object, emitted.bytes, error) ||
        (!options.stack_usage.empty() &&
         !write_file(options.stack_usage, emitted.stack_report, error))) {
        c.diagnostics.error("E0002", {}, error);
        return result;
    }
    std::filesystem::path runtime;
    if (profile.external()) {
        runtime = c.options.runtime_archive;
        if (!validate_runtime_archive(target, runtime.string(), c.diagnostics)) {
            return result;
        }
    } else if (target.has_runtime() || target.is_wasm()) {
        runtime =
            options.runtime.empty() ? default_runtime(target, options.compiler) : options.runtime;
        if (!std::filesystem::is_regular_file(runtime)) {
            c.diagnostics.error(
                "E0301", {},
                target.is_wasm() ? "wasm32 compiler helpers missing; build yugo_wasm_support"
                : target.os == OperatingSystem::Windows
                    ? "Windows runtime archive was not found; build yugo_windows_runtime with "
                      "llvm-dlltool available or supply --runtime PATH"
                    : "runtime archive was not found; supply --runtime PATH");
            return result;
        }
    }
    std::vector<std::string> command;
    std::vector<std::string> library_objects;
    for (size_t i = 0; i < emitted.library_objects.size(); ++i) {
        auto suffix = ".library-" + std::to_string(i) + ".o";
        auto path = packaged && options.keep_object
                        ? std::filesystem::path(options.output.string() + suffix)
                        : temporary.path() / ("program" + suffix);
        if (!write_file(path, emitted.library_objects[i], error)) {
            c.diagnostics.error("E0002", {}, error);
            return result;
        }
        library_objects.push_back(path.string());
    }
    auto import_library = binary;
    import_library.replace_extension(".lib");
    if (target.os == OperatingSystem::Windows) {
        command =
            build::windows_link(options.linker.empty() ? default_coff_linker() : options.linker,
                                binary.string(), options.emit_dll ? import_library.string() : "",
                                options.windows_gui, {}, target.architecture == Architecture::X86);
        command.push_back(object.string());
    } else if (target.is_wasm()) {
        command = {wasm_linker(options.linker),
                   "--no-entry",
                   "--gc-sections",
                   "--stack-first",
                   "-z",
                   "stack-size=1048576",
                   "--export-memory",
                   "--fatal-warnings"};
        for (const auto& fn : c.module.functions) {
            if (fn.exported) {
                command.push_back("--export=" + fn.symbol);
            }
        }
        command.push_back(object.string());
    } else if (!target.has_runtime()) {
        command = {options.linker.empty() ? YUGO_DEFAULT_ELF_LINKER : options.linker,
                   "-m",
                   std::string(architecture_info(target.architecture).elf_emulation),
                   "-static",
                   "--gc-sections",
                   "--build-id=sha1",
                   "-T",
                   options.linker_script.string(),
                   object.string()};
    } else if (target.uses_libc()) {
        command = {options.cc, object.string()};
        if (target.os == OperatingSystem::Linux) {
            command.push_back("-pthread");
        }
        if (target.os == OperatingSystem::MacOS) {
            command.insert(command.end(),
                           {"-arch", std::string(architecture_info(target.architecture).name)});
            // The executable's minimum macOS is its objects': without this the driver
            // takes MACOSX_DEPLOYMENT_TARGET or, unset, the SDK's own version.
            command.push_back("-mmacosx-version-min=" +
                              (target.macos_deployment_target.empty()
                                   ? std::string(default_macos_deployment_target())
                                   : target.macos_deployment_target));
        }
    } else {
        command = {options.linker.empty() ? YUGO_DEFAULT_ELF_LINKER : options.linker,
                   "-m",
                   std::string(architecture_info(target.architecture).elf_emulation),
                   "-static",
                   "--no-dynamic-linker",
                   "-e",
                   "_start",
                   "-u",
                   "_start",
                   "--build-id=sha1",
                   object.string()};
    }
    command.insert(command.end(), options.objects.begin(), options.objects.end());
    command.insert(command.end(), library_objects.begin(), library_objects.end());
    if (units && target.os == OperatingSystem::MacOS) {
        // A module's object defines all of its functions; one object held only what the
        // program reaches. The linker drops the rest.
        command.push_back("-Wl,-dead_strip");
    }
    // Before the runtime archive, whose trap functions the GPU runtime calls.
    command.insert(command.end(), gpu_link.begin(), gpu_link.end());
    if (!runtime.empty()) {
        command.push_back(runtime.string());
    }
    if (target.has_runtime() && target.uses_libc() && target.os == OperatingSystem::Linux) {
        command.push_back("-ldl");
    }
    if (target.os != OperatingSystem::Windows) {
        command.insert(command.end(), {"-o", binary.string()});
    }
    if (progress) {
        progress->phase("Linking", project_name);
    }
    auto linked = timed(c, "link", [&] { return run_process(command); });
    if (!linked.ok()) {
        std::vector<std::string> notes;
        if (!linked.error.empty()) {
            notes.push_back(linked.error);
        }
        if (target.os == OperatingSystem::MacOS &&
            (linked.err.find("_yugo_rt_abi_") != std::string::npos ||
             linked.err.find("incompatible architecture") != std::string::npos ||
             linked.err.find("ignoring file") != std::string::npos)) {
            notes.emplace_back("Use a matching Yugo runtime and native libraries with a macOS " +
                               std::string(architecture_info(target.architecture).name) +
                               " slice. Check each archive with lipo -archs.");
        }
        if (target.os == OperatingSystem::Windows) {
            if (linked.err.find("undefined symbol: _yugo_sys_") != std::string::npos) {
                notes.emplace_back(
                    "This system operation may be unavailable in the Windows runtime.");
            }
            if (linked.err.find("_yugo_rt_abi_") != std::string::npos) {
                notes.emplace_back("Use matching --link-libc settings for every Yugo object and "
                                   "the Windows runtime archive.");
            } else if (linked.err.find("undefined symbol:") != std::string::npos &&
                       !target.uses_libc() && linked.err.find("_yugo_") == std::string::npos) {
                notes.emplace_back("For Windows C runtime functions, try --link-libc=on.");
            }
            notes.emplace_back("Windows links use lld-link and matching COFF objects or import "
                               "libraries. Use --linker PATH to select lld-link.");
        }
        if (target.is_wasm()) {
            notes.emplace_back("Use --linker PATH to select wasm-ld. Declare host functions "
                               "with @extern(\"C\").");
        }
        std::string_view report = linked.err;
        while (!report.empty() && notes.size() < 12) {
            auto end = report.find('\n');
            auto line = report.substr(0, end);
            if (line.find_first_not_of(" \t\r") != std::string_view::npos) {
                notes.emplace_back(line);
            }
            report = end == std::string_view::npos ? std::string_view{} : report.substr(end + 1);
        }
        if (report.find_first_not_of(" \t\r\n") != std::string_view::npos) {
            notes.push_back("(the linker's report continues)");
        }
        c.diagnostics.emit(
            {Severity::Error,
             "E0301",
             target.is_wasm() ? "WebAssembly linking failed" : "native linking failed",
             {},
             {},
             std::move(notes),
             {}});
        return result;
    }
    if (packaged && !options.keep_object) {
        auto bundle = std::filesystem::path(options.output.string() + ".dSYM");
        auto tool = options.dsymutil.empty() ? YUGO_DEFAULT_DSYMUTIL : options.dsymutil;
        auto packed = timed(c, "dsymutil", [&] {
            return run_process({tool, binary.string(), "-o", bundle.string()}, 120);
        });
        if (!packed.ok()) {
            c.diagnostics.emit({Severity::Error,
                                "E0303",
                                "debug information could not be packaged",
                                {},
                                {},
                                {"dsymutil did not produce " + bundle.string(), packed.error,
                                 packed.err, "use -g0 to build without debug information"},
                                {}});
            return result;
        }
    }
    std::error_code ec;
    std::filesystem::copy_file(binary, options.output,
                               std::filesystem::copy_options::overwrite_existing, ec);
    if (!ec && options.emit_dll) {
        auto destination = options.output;
        destination.replace_extension(".lib");
        std::filesystem::copy_file(import_library, destination,
                                   std::filesystem::copy_options::overwrite_existing, ec);
        if (ec) {
            c.diagnostics.error("E0002", {}, "cannot write import library: " + ec.message());
            return result;
        }
    }
    if (!ec && target.os != OperatingSystem::Windows) {
        std::filesystem::permissions(options.output,
                                     std::filesystem::perms::owner_exec |
                                         std::filesystem::perms::group_exec |
                                         std::filesystem::perms::others_exec,
                                     target.is_wasm() ? std::filesystem::perm_options::remove
                                                      : std::filesystem::perm_options::add,
                                     ec);
    }
    if (ec) {
        c.diagnostics.error("E0002", {}, "cannot write executable: " + ec.message());
        return result;
    }
    result.success = true;
    result.executable = options.output;
#else
    (void)options;
    (void)progress;
    (void)project_name;
    c.diagnostics.error(
        "E0300", {},
        c.module.target.is_wasm()
            ? "wasm32 code generation requires LLVM. Use --check or --emit-mir"
            : "this compiler was built without LLVM; use --check, --emit-mir, or --interpret");
#endif
    return result;
}
} // namespace yugo
