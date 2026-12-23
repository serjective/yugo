#include "yugo/json.h"
#include "yugo/project.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <set>

#ifndef YUGO_BUILD_BINDGEN
#define YUGO_BUILD_BINDGEN "yugo-bindgen"
#endif
#ifndef YUGO_FFI_CLANG
#define YUGO_FFI_CLANG "clang"
#endif

namespace yugo::project {
namespace {
std::optional<json::Value> read_json(const std::filesystem::path& path) {
    std::string error;
    auto contents = read_file(path, error, 32 * 1024 * 1024);
    return contents ? json::parse(*contents, {32 * 1024 * 1024, 64}).value : std::nullopt;
}
std::string fingerprint(const std::filesystem::path& path) {
    std::string error;
    auto contents = read_file(path, error, 128 * 1024 * 1024);
    return contents ? sha256_hex(*contents) : std::string{};
}
bool current_inputs(const json::Value& metadata) {
    auto inputs = metadata.find("dependencies");
    if (!inputs || !inputs->is_array()) {
        return false;
    }
    for (const auto& input : inputs->items()) {
        auto path = input.string_field("path"), hash = input.string_field("sha256");
        auto exists = input.bool_field("exists");
        if (!path || !hash || !exists) {
            return false;
        }
        std::error_code error;
        if (*exists ? fingerprint(std::string(*path)) != *hash
                    : std::filesystem::exists(std::string(*path), error)) {
            return false;
        }
        if (error) {
            return false;
        }
    }
    return true;
}
bool binding_diagnostics(std::string_view text, const std::filesystem::path& directory,
                         SourceSpan configuration, Sources& sources, Diagnostics& diagnostics) {
    bool emitted = false;
    size_t cursor = 0;
    while (cursor < text.size()) {
        auto end = text.find('\n', cursor);
        if (end == std::string_view::npos) {
            end = text.size();
        }
        auto item = json::parse(text.substr(cursor, end - cursor));
        cursor = end + 1;
        if (!item.value) {
            continue;
        }
        auto code = item.value->string_field("code"), message = item.value->string_field("message");
        if (!code || !message) {
            continue;
        }
        SourceSpan span = configuration;
        if (auto path = item.value->string_field("file"); path && !path->empty()) {
            auto resolved = (directory / *path).lexically_normal();
            auto file = sources.find(resolved.string());
            if (!file) {
                std::string error;
                if (auto contents = read_file(resolved, error, 16 * 1024 * 1024)) {
                    file = sources.add(resolved.string(), std::move(*contents));
                }
            }
            auto line = item.value->integer_field("line").value_or(0);
            auto column = item.value->integer_field("column").value_or(0);
            if (file && line > 0 && size_t(line) <= sources.file(file).lines.size() && column > 0) {
                const auto& source = sources.file(file);
                auto offset =
                    std::min<uint64_t>(source.text.size(), source.lines[line - 1] + column - 1);
                span = {file, uint32_t(offset),
                        uint32_t(std::min<uint64_t>(offset + 1, source.text.size()))};
            }
        }
        auto severity =
            item.value->string_field("severity") == "warning" ? Severity::Warning : Severity::Error;
        diagnostics.emit({severity,
                          std::string(*code),
                          std::string(*message),
                          span,
                          {{configuration, "C binding unit configured here"}},
                          {},
                          {}});
        emitted = true;
    }
    return emitted;
}
bool current_object(const std::filesystem::path& object, const json::Value& metadata,
                    std::string_view configuration) {
    if (metadata.string_field("configuration") != configuration ||
        metadata.string_field("object") != fingerprint(object)) {
        return false;
    }
    return current_inputs(metadata);
}
} // namespace
std::string default_clang() {
    return process_environment("YUGO_CLANG").value_or(YUGO_FFI_CLANG);
}
std::optional<FfiArtifacts> prepare_ffi(PackageGraph& graph, const FfiOptions& options,
                                        Sources& sources, Diagnostics& diagnostics) {
    FfiArtifacts result;
    const bool windows = options.target.os == OperatingSystem::Windows;
    const auto triple = options.target.os == OperatingSystem::MacOS
                            ? target_llvm_triple(options.target)
                            : options.target.triple;
    const auto platform_flag = windows ? "-ffreestanding" : "-fPIC";
    if (graph.packages.empty()) {
        return result;
    }
    auto generator = options.generator.empty()
                         ? process_environment("YUGO_BINDGEN").value_or(YUGO_BUILD_BINDGEN)
                         : options.generator;
    if (options.generator.empty() && !process_environment("YUGO_BINDGEN") &&
        !options.compiler.empty()) {
        auto sibling = std::filesystem::path(options.compiler).parent_path() / "yugo-bindgen";
        std::error_code ec;
        if (std::filesystem::is_regular_file(sibling, ec)) {
            generator = sibling.string();
        }
    }
    auto clang = options.clang.empty() ? default_clang() : options.clang;
    std::vector<std::pair<size_t, ModuleFiles>> modules;
    auto cache = graph.packages[0].root / "build" / "ffi" / sha256_hex(triple).substr(0, 16);
    auto error = [&](SourceSpan span, std::string message) {
        diagnostics.error("E0807", span, std::move(message));
    };
    for (size_t p = 0; p < graph.packages.size(); ++p) {
        auto& package = graph.packages[p];
        if (package.authority && !package.ffi.empty()) {
            diagnostics.error(
                "E0711", package.ffi.front().span,
                "a restricted dependency cannot configure C bindings or native C sources: " +
                    package.authority->origin);
            return {};
        }
        for (const auto& unit : package.ffi) {
            // Header generation, dependency scanning and C compilation must
            // agree on the CRT model, including when reusing cached objects.
            auto c_arguments = unit.arguments;
            if (options.target.architecture == Architecture::X86) {
                auto target = options.target;
                if (auto problem = resolve_cpu_features(target); !problem.empty()) {
                    error(unit.span, problem);
                    return {};
                }
                // These arguments participate in header scanning and the object cache key.
                c_arguments.insert(c_arguments.end(), {"-march=i686", "-ffreestanding"});
                if (target.simd) {
                    c_arguments.push_back("-msse2");
                } else {
                    c_arguments.insert(c_arguments.end(), {"-mno-mmx", "-mno-sse", "-mno-sse2"});
                }
            }
            if (windows && options.target.uses_libc()) {
                c_arguments.insert(c_arguments.begin(), {"-D_MT=1", "-D_DLL=1"});
            }
            if (std::any_of(package.sources.modules.begin(), package.sources.modules.end(),
                            [&](const auto& module) { return module.name == unit.name; })) {
                error(unit.span,
                      "C binding module '" + unit.name + "' conflicts with a source module");
                return {};
            }
            auto directory = cache /
                             sha256_hex(package.identity + package.root.string()).substr(0, 16) /
                             unit.name;
            std::vector<std::string> command{
                generator,   "--json",           "--directory", package.root.string(),
                "--out-dir", directory.string(), "--target",    triple,
                "--std",     unit.standard,      "--clang",     clang};
            command.insert(command.end(), {"--c-arg", platform_flag, "--c-arg",
                                           "-O" + std::to_string(options.optimization), "--c-arg",
                                           "-I" + package.root.string()});
            for (const auto& header : unit.headers) {
                command.insert(command.end(), {"--header", header});
            }
            for (const auto& allow : unit.allow) {
                command.insert(command.end(), {"--allow", allow});
            }
            for (const auto& argument : c_arguments) {
                command.insert(command.end(), {"--c-arg", argument});
            }
            ProcessOptions process;
            process.timeout_milliseconds = options.timeout_milliseconds;
            process.output_limit = 4 * 1024 * 1024;
            process.input = "";
            auto generated = run_process(command, process);
            bool reported =
                binding_diagnostics(generated.err, package.root, unit.span, sources, diagnostics);
            if (!generated.ok()) {
                if (!reported || !diagnostics.error_count()) {
                    error(unit.span, "C binding generation for '" + unit.name + "' failed: " +
                                         (generated.timed_out ? "deadline exceeded\n" : "") +
                                         generated.error + generated.err);
                }
                return {};
            }
            auto publication = read_json(directory / "current.json");
            auto source = publication ? publication->string_field("source") : std::nullopt;
            auto helpers = publication ? publication->string_field("helpers") : std::nullopt;
            auto generation = publication ? publication->string_field("generation") : std::nullopt;
            if (!source || !helpers || !generation || generation->size() != 64 ||
                generation->find_first_not_of("0123456789abcdef") != std::string_view::npos ||
                *source != std::string(*generation) + "/bindings.yugo" ||
                *helpers != std::string(*generation) + "/helpers.c") {
                error(unit.span, "the C binding generator did not publish a valid bundle");
                return {};
            }
            auto generated_source = directory / *source;
            auto helper_source = directory / *helpers;
            result.metadata.push_back(generated_source.parent_path() / "metadata.json");
            modules.emplace_back(p, ModuleFiles{unit.name, {generated_source}, {}});
            if (!options.native) {
                continue;
            }
            std::vector<std::filesystem::path> sources_to_compile;
            std::string problem;
            auto helper = read_file(helper_source, problem);
            if (!helper) {
                error(unit.span, problem);
                return {};
            }
            if (!helper->empty()) {
                sources_to_compile.push_back(helper_source);
            }
            for (const auto& source : unit.sources) {
                sources_to_compile.push_back(package.root / source);
            }
            auto toolchain = run_process({clang, "--no-default-config", "--version"}, process);
            if (!toolchain.ok()) {
                error(unit.span, "cannot identify C compiler: " + toolchain.err + toolchain.error);
                return {};
            }
            for (const auto& input : sources_to_compile) {
                auto path = std::filesystem::absolute(input).lexically_normal();
                auto scan_directory =
                    directory / ("inputs-" + sha256_hex(path.string()).substr(0, 16));
                std::vector<std::string> scan{
                    generator,       "--json",
                    "--directory",   package.root.string(),
                    "--out-dir",     scan_directory.string(),
                    "--target",      triple,
                    "--std",         unit.standard,
                    "--clang",       clang,
                    "--scan-source", path.string(),
                    "--allow",       "__yugo_dependency_scan_no_exports",
                    "--c-arg",       platform_flag,
                    "--c-arg",       "-O" + std::to_string(options.optimization),
                    "--c-arg",       "-I" + package.root.string()};
                for (const auto& argument : c_arguments) {
                    scan.insert(scan.end(), {"--c-arg", argument});
                }
                auto scanned = run_process(scan, process);
                if (!scanned.ok()) {
                    if (!binding_diagnostics(scanned.err, package.root, unit.span, sources,
                                             diagnostics)) {
                        error(unit.span,
                              "C dependency scan failed: " + scanned.error + scanned.err);
                    }
                    return {};
                }
                auto scan_publication = read_json(scan_directory / "current.json");
                auto scan_generation =
                    scan_publication ? scan_publication->string_field("generation") : std::nullopt;
                if (!scan_generation || scan_generation->size() != 64 ||
                    scan_generation->find_first_not_of("0123456789abcdef") !=
                        std::string_view::npos) {
                    error(unit.span, "invalid C dependency scan publication");
                    return {};
                }
                auto inputs = read_json(scan_directory / *scan_generation / "metadata.json");
                if (!inputs || !current_inputs(*inputs)) {
                    error(unit.span, "C source inputs changed during preparation; retry");
                    return {};
                }
                auto identity = path.string() + "\n" + std::string(*generation) + "\n" +
                                toolchain.out + "\n" + clang + "\n" + unit.standard + "\n" +
                                triple + "\n" + std::to_string(options.optimization);
                identity += "\n" + scan_publication->dump();
                for (const auto& argument : c_arguments) {
                    identity += "\n" + argument;
                }
                auto configuration = sha256_hex(identity);
                auto object = directory / (configuration + (windows ? ".obj" : ".o"));
                auto metadata_path = directory / (configuration + ".json");
                auto metadata = read_json(metadata_path);
                if (!metadata || !current_object(object, *metadata, configuration)) {
                    TempDirectory temporary;
                    auto output = temporary.path() / "foreign.o";
                    std::vector<std::string> compile{clang,
                                                     "--no-default-config",
                                                     "--target=" + triple,
                                                     "-x",
                                                     "c",
                                                     "-std=" + unit.standard,
                                                     "-O" + std::to_string(options.optimization),
                                                     platform_flag,
                                                     "-I" + package.root.string()};
                    if (windows || options.target.architecture == Architecture::X86) {
                        compile.push_back("-fno-stack-protector");
                    }
                    compile.insert(compile.end(), c_arguments.begin(), c_arguments.end());
                    compile.insert(compile.end(), {"-c", path.string(), "-o", output.string()});
                    process.directory = package.root;
                    auto built = run_process(compile, process);
                    if (!built.ok()) {
                        error(unit.span, "native C compilation failed for " + path.string() + ": " +
                                             (built.timed_out ? "deadline exceeded\n" : "") +
                                             built.error + built.err);
                        return {};
                    }
                    auto bytes = read_file(output, problem, 128 * 1024 * 1024);
                    if (!bytes) {
                        error(unit.span, problem);
                        return {};
                    }
                    if (!current_inputs(*inputs)) {
                        error(unit.span, "C inputs changed during native compilation; retry");
                        return {};
                    }
                    auto written = json::Value::object();
                    written.set("configuration", configuration);
                    written.set("object", sha256_hex(*bytes));
                    written.set("dependencies", *inputs->find("dependencies"));
                    if (!write_file_atomic(object, *bytes, problem) ||
                        !write_file_atomic(metadata_path, written.dump(), problem)) {
                        error(unit.span, problem);
                        return {};
                    }
                }
                result.objects.push_back(object.string());
            }
            for (const auto& link : unit.link) {
                result.objects.push_back((package.root / link).string());
            }
            for (const auto& library : unit.libraries) {
                result.objects.push_back(windows ? library + ".lib" : "-l" + library);
            }
        }
    }
    for (auto& [package, module] : modules) {
        graph.packages[package].sources.modules.push_back(std::move(module));
    }
    return result;
}
} // namespace yugo::project
