#include "device_toolchain.h"
#include "yugo/frontend.h"
#include "yugo/gpu_profiles.h"
#include "yugo/sha256.h"
#include <charconv>
#include <chrono>
#include <mutex>
#include <sstream>
#include <sys/stat.h>
#include <unistd.h>

namespace yugo {
std::filesystem::path cuda_assembler() {
    std::filesystem::path name = "ptxas";
    if (auto path = process_environment("YUGO_PTXAS"); path && !path->empty()) {
        name = *path;
        if (name.has_parent_path()) {
            return name;
        }
    }
    std::istringstream search(process_environment("PATH").value_or("/usr/bin:/bin"));
    for (std::string directory; std::getline(search, directory, ':');) {
        if (directory.empty()) {
            continue;
        }
        auto path = std::filesystem::path(directory) / name;
        std::error_code error;
        if (std::filesystem::is_regular_file(path, error) && access(path.c_str(), X_OK) == 0) {
            return path;
        }
    }
    return {};
}

// Keep the executable fingerprint and the per-module cache in sync. Avoid
// reading the entire assembler binary for every profile on every build.
std::string cuda_assembler_identity(const std::filesystem::path& assembler) {
    struct stat info{};
    if (stat(assembler.c_str(), &info) != 0 || !S_ISREG(info.st_mode) ||
        access(assembler.c_str(), X_OK) != 0) {
        return {};
    }
    std::error_code ec;
    auto path = std::filesystem::absolute(assembler, ec);
    if (ec) {
        return {};
    }
#ifdef __APPLE__
    auto changed = info.st_ctimespec;
    auto modified = info.st_mtimespec;
#else
    auto changed = info.st_ctim;
    auto modified = info.st_mtim;
#endif
    return path.string() + "\n" + std::to_string(info.st_dev) + ":" + std::to_string(info.st_ino) +
           ":" + std::to_string(info.st_size) + ":" + std::to_string(changed.tv_sec) + ":" +
           std::to_string(changed.tv_nsec) + ":" + std::to_string(modified.tv_sec) + ":" +
           std::to_string(modified.tv_nsec);
}

namespace {
struct MetalToolchain {
    std::string metal, metallib, version;
    bool empty() const {
        return version.empty();
    }
};
const MetalToolchain& metal_toolchain() {
    static std::once_flag probed;
    static MetalToolchain toolchain;
    std::call_once(probed, [] {
        const char* selected = std::getenv("DEVELOPER_DIR");
        std::error_code ignored;
        auto developer =
            selected ? std::string(selected)
                     : std::filesystem::read_symlink("/var/db/xcode_select_link", ignored).string();
        auto stamp = [](const std::string& path) {
            std::error_code error;
            auto size = std::filesystem::file_size(path, error);
            auto time = std::filesystem::last_write_time(path, error);
            return error ? std::string()
                         : std::to_string(size) + ":" +
                               std::to_string(
                                   static_cast<long long>(time.time_since_epoch().count()));
        };
        auto cache = user_cache_directory(process_environment);
        auto record = cache ? *cache / "v1" / "metal" / "toolchain" : std::filesystem::path{};
        std::string error;
        if (!record.empty()) {
            if (auto text = read_file(record, error)) {
                std::vector<std::string> lines;
                std::string line;
                std::istringstream in(*text);
                while (std::getline(in, line)) {
                    lines.push_back(line);
                }
                if (lines.size() == 5 && lines[0] == developer && !lines[3].empty() &&
                    stamp(lines[1]) == lines[3] && std::filesystem::exists(lines[2], ignored)) {
                    toolchain = {lines[1], lines[2], lines[4]};
                    return;
                }
            }
        }
        auto metal = run_process({"/usr/bin/xcrun", "-sdk", "macosx", "-f", "metal"}, 60);
        auto library = run_process({"/usr/bin/xcrun", "-sdk", "macosx", "-f", "metallib"}, 60);
        if (!metal.ok() || !library.ok()) {
            return;
        }
        auto path = metal.out.substr(0, metal.out.find('\n'));
        auto version = run_process({path, "--version"}, 60);
        if (!version.ok() || !version.out.starts_with("Apple metal")) {
            return;
        }
        toolchain = {path, library.out.substr(0, library.out.find('\n')),
                     version.out.substr(0, version.out.find('\n'))};
        if (!record.empty()) {
            std::filesystem::create_directories(record.parent_path(), ignored);
            write_file(record,
                       developer + "\n" + toolchain.metal + "\n" + toolchain.metallib + "\n" +
                           stamp(toolchain.metal) + "\n" + toolchain.version + "\n",
                       error);
        }
    });
    return toolchain;
}
// Metal reports the mapped Yugo path and line from #line. Its column refers
// to expanded placeholders, so point at the original literal in diagnostics.
SourceSpan native_error(const Compilation& c, std::string_view language, std::string_view text) {
    auto error = text.find(": error:");
    if (error == text.npos) {
        return {};
    }
    auto start = text.rfind('\n', error);
    start = start == text.npos ? 0 : start + 1;
    auto location = text.substr(start, error - start);
    auto column = location.rfind(':');
    if (column == location.npos || column == 0) {
        return {};
    }
    auto line = location.rfind(':', column - 1);
    if (line == location.npos) {
        return {};
    }
    uint32_t number = 0;
    auto parsed = std::from_chars(location.data() + line + 1, location.data() + column, number);
    if (parsed.ec != std::errc{} || parsed.ptr != location.data() + column) {
        return {};
    }
    auto* module = &c.module;
    for (const auto& variant : c.device_variants) {
        if (variant.module.device_target()->name == language) {
            module = &variant.module;
            break;
        }
    }
    for (const auto& fn : module->functions) {
        for (const auto& block : fn.gpu_native_blocks) {
            auto span = block.template_span;
            if (span.file && c.sources.output_name(span.file) == location.substr(0, line) &&
                c.sources.position(span).line <= number &&
                c.sources.position({span.file, span.end, span.end}).line >= number) {
                return span;
            }
        }
    }
    return {};
}
std::optional<std::string> metallib(Compilation& c, const std::string& source,
                                    const std::string& language) {
    const auto& toolchain = metal_toolchain();
    // Precompiled libraries must use the same precise math as runtime compilation.
    // Include the flags in the cache key so older approximate libraries are not reused.
    const std::vector<std::string> math = {"-fmetal-math-mode=safe",
                                           "-fmetal-math-fp32-functions=precise"};
    std::string flags;
    for (const auto& flag : math) {
        flags += flag + "\n";
    }
    auto key = sha256_hex("yugo-metallib-2\n" + toolchain.version + "\n" + language + "\n" + flags +
                          source);
    auto cache = user_cache_directory(process_environment);
    auto cached = cache ? *cache / "v1" / "metal" / (key + ".metallib") : std::filesystem::path{};
    std::string error;
    if (!cached.empty()) {
        if (auto bytes = read_file(cached, error)) {
            return bytes;
        }
    }
    TempDirectory temporary;
    auto metal = temporary.path() / "kernels.metal";
    auto air = temporary.path() / "kernels.air";
    auto library = temporary.path() / "kernels.metallib";
    if (!write_file(metal, source, error)) {
        c.diagnostics.error("E0002", {}, error);
        return std::nullopt;
    }
    for (const auto& command : std::vector<std::vector<std::string>>{
             [&] {
                 std::vector<std::string> compile{toolchain.metal, "-std=" + language};
                 compile.insert(compile.end(), math.begin(), math.end());
                 compile.insert(compile.end(), {"-c", metal.string(), "-o", air.string()});
                 return compile;
             }(),
             {toolchain.metallib, air.string(), "-o", library.string()}}) {
        auto result = run_process(command, 300);
        if (!result.ok()) {
            auto details = result.err.substr(0, 4000);
            auto span = native_error(c, language, details);
            std::vector<std::string> notes;
            if (!c.device_variants.empty()) {
                notes.push_back("while compiling GPU profile " + language);
            }
            if (!result.error.empty()) {
                notes.push_back(result.error);
            }
            if (!details.empty()) {
                notes.push_back(std::move(details));
            }
            if (span.file) {
                notes.push_back("check the inline MSL after operand substitution");
            } else {
                notes.push_back("check the Metal toolchain or use --gpu-library=source to "
                                "compile on the device");
            }
            c.diagnostics.emit({Severity::Error,
                                "E0307",
                                "the Metal toolchain could not compile the GPU entries",
                                span,
                                {},
                                std::move(notes),
                                {}});
            return std::nullopt;
        }
    }
    auto bytes = read_file(library, error);
    if (!bytes) {
        c.diagnostics.error("E0307", {}, "the Metal toolchain produced no library: " + error);
        return std::nullopt;
    }
    if (!cached.empty()) {
        std::error_code ec;
        std::filesystem::create_directories(cached.parent_path(), ec);
        std::string ignored;
        write_file_atomic(cached, *bytes, ignored);
    }
    return bytes;
}
std::filesystem::path installed(const std::string& compiler, std::string_view relative) {
    if (compiler.empty()) {
        return {};
    }
    std::error_code ec;
    auto path =
        std::filesystem::weakly_canonical(compiler, ec).parent_path().parent_path() / relative;
    return !ec && std::filesystem::is_regular_file(path) ? path : std::filesystem::path{};
}
class Metal final : public DeviceToolchain {
  public:
    bool finish(Compilation& c, GpuLibrary mode, DeviceImage& code,
                LibraryObjectCache*) const override {
        if (mode == GpuLibrary::Source) {
            return true;
        }
        if (metal_toolchain().empty()) {
            if (mode == GpuLibrary::Metallib) {
                c.diagnostics.emit({Severity::Error,
                                    "E0307",
                                    "the Metal toolchain is not installed",
                                    {},
                                    {},
                                    {"install it with `xcodebuild -downloadComponent "
                                     "MetalToolchain`, or use --gpu-library=source to compile "
                                     "kernels at run time"},
                                    {}});
                return false;
            }
            return true;
        }
        auto start = std::chrono::steady_clock::now();
        auto compiled = metallib(c, code.bytes, code.language);
        c.timings.push_back({"metallib", std::chrono::duration<double, std::milli>(
                                             std::chrono::steady_clock::now() - start)
                                             .count()});
        if (!compiled) {
            return false;
        }
        code.format = YUGO_GPU_FORMAT_METALLIB;
        code.bytes = std::move(*compiled);
        return true;
    }
    std::filesystem::path runtime_archive(const BuildOptions& options) const override {
        auto runtime = options.gpu_runtime.empty()
                           ? installed(options.compiler, YUGO_INSTALL_LIBDIR "/libyugo_gpu_metal.a")
                           : options.gpu_runtime;
#ifdef YUGO_BUILD_GPU_RUNTIME
        if (runtime.empty()) {
            runtime = YUGO_BUILD_GPU_RUNTIME;
        }
#endif
        return runtime;
    }
    bool link(Compilation& c, const BuildOptions& options,
              std::vector<std::string>& arguments) const override {
        auto runtime = runtime_archive(options);
        if (!std::filesystem::is_regular_file(runtime)) {
            c.diagnostics.error("E0301", {}, "the GPU runtime archive was not found");
            return false;
        }
        // Before the runtime archive, whose trap functions the GPU runtime calls.
        arguments.insert(arguments.end(), {runtime.string(), "-framework", "Metal", "-framework",
                                           "Foundation", "-lc++"});
        return true;
    }
};
bool assemble_cuda(Compilation& c, GpuLibrary mode, DeviceImage& code, LibraryObjectCache* cache) {
    const auto& device = code.target;
    auto fail = [&](std::string reason, std::string detail = {}) {
        std::vector<std::string> notes;
        if (!detail.empty()) {
            notes.push_back(detail.substr(0, 4000));
        }
        notes.emplace_back("put NVIDIA ptxas on PATH or set YUGO_PTXAS to its executable path; "
                           "use --gpu-library=source or --emit-ptx for toolkit-free PTX");
        c.diagnostics.emit({Severity::Error,
                            "E0307",
                            "ptxas " + reason + " for " + device.name,
                            {},
                            {},
                            std::move(notes),
                            {}});
        return false;
    };
    auto assembler = cuda_assembler();
    if (assembler.empty()) {
        return fail("was not found");
    }
    auto start = std::chrono::steady_clock::now();
    const std::string arch = "--gpu-name=" + device.name;
    const std::string math = "--fmad=false";
    auto valid = [&](std::string_view binary) {
        return gpu::valid_cuda_image(YUGO_GPU_FORMAT_CUBIN, binary,
                                     gpu::cuda_capability(device.name));
    };
    auto publish = [&](std::string binary) {
        if (mode == GpuLibrary::Hybrid) {
            code.fallback_ptx = std::move(code.bytes);
            code.fallback_ptx.push_back('\0');
        }
        code.bytes = std::move(binary);
        code.format = YUGO_GPU_FORMAT_CUBIN;
    };
    auto timing = [&](const char* phase) {
        c.timings.push_back({device.name + phase, std::chrono::duration<double, std::milli>(
                                                      std::chrono::steady_clock::now() - start)
                                                      .count()});
    };
    // Only the assembled module is reusable. Reflection and trap locations
    // come from this compilation even when the PTX is byte-for-byte identical.
    std::string key;
    auto identity = cache ? cuda_assembler_identity(assembler) : std::string();
    if (!identity.empty()) {
        Sha256 hash;
        hash.update("yugo-cubin-1\n" + identity + "\n" + arch + "\n" + math + "\n");
        hash.update(code.bytes);
        key = hex_digest(hash.finish());
        if (auto binary = cache->load(key); binary && valid(*binary)) {
            check_cancelled(c.options.cancel);
            publish(std::move(*binary));
            timing("/cubin-cache-hit");
            return true;
        }
    }
    TempDirectory temporary;
    auto source = temporary.path() / "kernels.ptx";
    auto output = temporary.path() / "kernels.cubin";
    std::string error;
    if (!write_file(source, code.bytes, error)) {
        c.diagnostics.error("E0002", {}, error);
        return false;
    }
    ProcessOptions options;
    options.timeout_milliseconds = 300000;
    options.output_limit = 65536;
    options.cancelled = [&] {
        return c.options.cancel && c.options.cancel->load(std::memory_order_relaxed);
    };
    auto result = run_process(
        {assembler.string(), arch, math, "-o", output.string(), source.string()}, options);
    timing("/ptxas");
    check_cancelled(c.options.cancel);
    if (!result.ok()) {
        return fail(result.timed_out ? "timed out" : "failed",
                    result.error + result.err + result.out);
    }
    auto binary = read_file(output, error, 256u << 20);
    if (!binary || !valid(*binary)) {
        return fail("did not produce a matching CUDA binary", error);
    }
    if (!key.empty() && cuda_assembler_identity(assembler) == identity) {
        cache->store(key, *binary);
    }
    publish(std::move(*binary));
    return true;
}

class Cuda final : public DeviceToolchain {
  public:
    bool finish(Compilation& c, GpuLibrary mode, DeviceImage& code,
                LibraryObjectCache* cache) const override {
        if (assembles_cuda(mode)) {
            return assemble_cuda(c, mode, code, cache);
        }
        // cuModuleLoadData reads a C string. Standalone exports remain plain text.
        code.bytes.push_back('\0');
        code.format = YUGO_GPU_FORMAT_PTX;
        return true;
    }
    std::filesystem::path runtime_archive(const BuildOptions& options) const override {
        auto runtime = options.gpu_runtime.empty()
                           ? installed(options.compiler, YUGO_INSTALL_LIBDIR "/libyugo_gpu_cuda.a")
                           : options.gpu_runtime;
#ifdef YUGO_BUILD_CUDA_RUNTIME
        if (runtime.empty()) {
            runtime = YUGO_BUILD_CUDA_RUNTIME;
        }
#endif
        return runtime;
    }
    bool link(Compilation& c, const BuildOptions& options,
              std::vector<std::string>& arguments) const override {
        if (!target_is_host(c.module.target)) {
            c.diagnostics.error("E0301", {},
                                "hosted CUDA executables must be linked on Linux; "
                                "emit an object with -c and link on x86-64 Linux");
            return false;
        }
        auto runtime = runtime_archive(options);
        if (!std::filesystem::is_regular_file(runtime)) {
            c.diagnostics.error("E0301", {},
                                "the Linux CUDA runtime archive libyugo_gpu_cuda.a "
                                "was not found; use -c and link on Linux");
            return false;
        }
        arguments.insert(arguments.end(), {runtime.string(), "-lstdc++"});
        return true;
    }
};
} // namespace

bool validate_cuda_host(Compilation& c, GpuLibrary mode) {
    const auto& host = c.module.target;
    if (host.os != OperatingSystem::Linux || host.architecture != Architecture::X86_64 ||
        !host.uses_libc() || !host.has_runtime()) {
        c.diagnostics.error("E0608", {},
                            "native CUDA dispatch is unsupported for this host; use "
                            "--target=x86_64-linux --link-libc=on or --emit-ptx");
        return false;
    }
    if (mode == GpuLibrary::Metallib) {
        c.diagnostics.error("E0608", {},
                            "CUDA supports --gpu-library=auto, source, cubin or hybrid");
        return false;
    }
    return true;
}

const DeviceToolchain* device_toolchain(DeviceApi api) {
    static const Metal metal;
    static const Cuda cuda;
    switch (api) {
    case DeviceApi::Metal:
        return &metal;
    case DeviceApi::Cuda:
        return &cuda;
    case DeviceApi::Vulkan:
        break;
    }
    return nullptr;
}
} // namespace yugo
