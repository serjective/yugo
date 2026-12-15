#include "async_policy.h"
#include "collect/agreement.h"
#include "yugo/cfg/matrix.h"
#include "yugo/frontend.h"
#include "yugo/gpu_profiles.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <cctype>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>

namespace yugo {
namespace {
bool bundled_source(std::string_view module, const SourceInput& input) {
#if YUGO_ENABLE_USER_ASYNC
    (void)module;
    return input.bundled_standard_library;
#else
    if (!input.bundled_standard_library) {
        return false;
    }
    using Entry = std::pair<std::string_view, std::string_view>;
    static constexpr Entry files[] = {
#include "bundled_stdlib.inc"
    };
    std::string key(module);
    std::replace(key.begin(), key.end(), '.', '/');
    key += '/';
    key += std::string_view(input.name).substr(input.name.find_last_of('/') + 1);
    auto found = std::ranges::lower_bound(files, key, {}, &Entry::first);
    return found != std::end(files) && found->first == key &&
           found->second == sha256_hex(input.text);
#endif
}

bool module_name(std::string_view name) {
    if (name.empty()) {
        return false;
    }
    for (size_t i = 0; i < name.size(); ++i) {
        auto ch = static_cast<unsigned char>(name[i]);
        if (!(std::isalpha(ch) || ch == '_' || (i && std::isdigit(ch)))) {
            return false;
        }
    }
    return true;
}
void check_cycles(Compilation& c) {
    struct Frame {
        SourceModuleId module;
        size_t next = 0;
    };
    std::vector<uint8_t> color(c.source_modules.size(), 0);
    std::vector<Frame> stack{{SourceModuleId{1}, 0}};
    color[1] = 1;
    while (!stack.empty() && !c.diagnostics.full()) {
        auto& frame = stack.back();
        const auto& imports = c.source_modules[frame.module.value].imports;
        if (frame.next == imports.size()) {
            color[frame.module.value] = 2;
            stack.pop_back();
            continue;
        }
        auto edge = imports[frame.next++];
        if (color[edge.target.value] == 2) {
            continue;
        }
        if (color[edge.target.value] == 1) {
            Diagnostic diagnostic{Severity::Error,
                                  "E0241",
                                  "cyclic module imports",
                                  c.ast[edge.syntax].span,
                                  {},
                                  {},
                                  {}};
            std::string chain;
            for (auto step : stack) {
                if (!chain.empty()) {
                    chain += " -> ";
                }
                chain += c.source_modules[step.module.value].name;
                if (step.next) {
                    auto import = c.source_modules[step.module.value].imports[step.next - 1];
                    diagnostic.labels.push_back(
                        {c.ast[import.syntax].span, "import in this cycle"});
                }
            }
            chain += " -> " + c.source_modules[edge.target.value].name;
            diagnostic.notes.push_back(chain);
            c.diagnostics.emit(std::move(diagnostic));
            continue;
        }
        color[edge.target.value] = 1;
        stack.push_back({edge.target, 0});
    }
}
}
std::span<const std::string_view> standard_module_names() {
    static constexpr std::string_view names[] = {
        "core",     "raw",    "text",   "unicode", "io",    "system",  "sync",
        "task",     "debug",  "test",   "gpu",     "metal", "math",    "simd",
        "tile",     "arm64",  "x86_64", "net",     "time",  "time_os", "tzdb",
        "encoding", "locale", "dylib",  "bare",    "bits",  "mmio",    "system.jit",
        "binary",   "digest", "regexp", "win32",   "linux", "darwin"};
    return names;
}
bool same_package(const Compilation& c, SourceModuleId first, SourceModuleId second) {
    const auto& a = c.source_modules.at(first.value);
    const auto& b = c.source_modules.at(second.value);
    bool standard_a = a.builtin || standard_module_name(a.name);
    bool standard_b = b.builtin || standard_module_name(b.name);
    if (standard_a || standard_b) {
        return standard_a && standard_b;
    }
    return a.scope == b.scope;
}
bool standard_module_name(std::string_view name) {
    auto names = standard_module_names();
    return std::find(names.begin(), names.end(), name) != names.end();
}
std::string_view standard_module_target_problem(std::string_view name, const TargetInfo& target) {
    if (name == "win32" && target.os != OperatingSystem::Windows) {
        return "requires x86_64-windows";
    }
    if (name == "darwin" && target.os != OperatingSystem::MacOS) {
        return "requires a macOS target";
    }
    if (name == "linux" &&
        (target.os != OperatingSystem::Linux || (target.architecture != Architecture::Arm64 &&
                                                 target.architecture != Architecture::X86_64))) {
        return "requires arm64-linux or x86_64-linux userspace";
    }
    return {};
}
bool test_source_name(std::string_view name) {
    auto slash = name.find_last_of('/');
    auto file = slash == std::string_view::npos ? name : name.substr(slash + 1);
    if (!file.ends_with(".yugo")) {
        return false;
    }
    file.remove_suffix(5);
    return file.ends_with(".test") && file.size() > 5;
}
bool valid_module_key(std::string_view key) {
    if (key.empty() || key.size() > 256 || !module_name(key.substr(0, 1)) || key.back() == '.' ||
        key.find("..") != std::string_view::npos) {
        return false;
    }
    return std::all_of(key.begin(), key.end(), [](char c) {
        auto byte = static_cast<unsigned char>(c);
        return std::isalnum(byte) || c == '_' || c == '@' || c == '~' || c == '-' || c == '/' ||
               c == '.';
    });
}
std::string module_path_problem(std::string_view path) {
    if (path.size() > 128) {
        return "a module path has at most 128 bytes";
    }
    size_t components = 0;
    for (size_t begin = 0;;) {
        auto end = std::min(path.find('.', begin), path.size());
        auto component = path.substr(begin, end - begin);
        if (!module_name(component)) {
            return component.empty() ? "a module path has an empty component"
                                     : "'" + std::string(component) +
                                           "' in a module path is not an ASCII identifier";
        }
        if (++components > 8) {
            return "a module path has at most 8 components";
        }
        if (end == path.size()) {
            return {};
        }
        begin = end + 1;
    }
}
void load_sources(Compilation& c, std::vector<SourceInput> inputs) {
    if (c.options.module_name == "builtin" || c.options.module_name == "target") {
        c.diagnostics.error("E0240", {},
                            c.options.module_name +
                                " is a compiler-provided module and cannot be replaced");
        return;
    }
    if (auto problem = module_path_problem(c.options.module_name); !problem.empty()) {
        c.diagnostics.error("E0240", {}, "invalid module name: " + problem);
        return;
    }
    struct Pending {
        SourceModuleId module;
        std::vector<SourceInput> files;
        SourceSpan origin = {};
    };
    std::vector<Pending> pending{{SourceModuleId{1}, std::move(inputs)}};
    c.source_modules.push_back({c.options.module_name, {}, {}});
    c.source_modules.back().default_safety = c.options.default_safety;
    c.source_modules.back().scope = c.options.root_scope;
    c.source_modules.back().root_package = true;
    c.source_modules.back().origin = c.options.root_origin;
    std::unordered_map<std::string, SourceModuleId> loaded{
        {c.options.module_name, SourceModuleId{1}}};
    std::map<std::tuple<uint32_t, std::string, bool>, SourceModuleId> resolved;
    std::unordered_map<std::string, FileId> filenames;
    auto request_module = [&](const std::string& name, SourceSpan origin, ScopeId scope,
                              bool test_file) -> SourceModuleId {
        auto key = name;
        ScopeId module_scope;
        ModuleOrigin probes;
        bool compiler_module = name == "builtin" || name == "target";
        if (c.options.resolve_module && !compiler_module) {
            auto cache = std::make_tuple(scope.value, name, test_file);
            if (auto found = resolved.find(cache); found != resolved.end()) {
                return found->second;
            }
            ModuleResolution resolution;
            try {
                resolution = c.options.resolve_module(scope, name, test_file);
            } catch (const std::bad_alloc&) {
                throw;
            } catch (const std::exception& error) {
                resolution.error = error.what();
            }
            if (resolution.error.empty() && !valid_module_key(resolution.key)) {
                resolution.error =
                    "the module resolver returned an invalid key '" + resolution.key + "'";
            }
            if (!resolution.error.empty()) {
                c.diagnostics.emit({Severity::Error,
                                    resolution.code.empty() ? "E0240" : resolution.code,
                                    "cannot import '" + name + "': " + resolution.error,
                                    origin,
                                    {},
                                    std::move(resolution.notes),
                                    {}});
                if (c.source_modules.size() >= 4096) {
                    return {};
                }
                // An empty stand-in keeps the import bound, so its uses are not reported
                // again; its name cannot collide with a key.
                SourceModuleId placeholder{static_cast<uint32_t>(c.source_modules.size())};
                c.source_modules.push_back({name + "?", {}, {}});
                c.source_modules.back().scope = scope;
                resolved.emplace(cache, placeholder);
                return placeholder;
            }
            key = resolution.key;
            module_scope = resolution.scope;
            if (auto found = loaded.find(key); found != loaded.end()) {
                auto& known = c.source_modules[found->second.value].origin;
                known.absent.insert(known.absent.end(), resolution.absent.begin(),
                                    resolution.absent.end());
                known.passed.insert(known.passed.end(), resolution.passed.begin(),
                                    resolution.passed.end());
                resolved.emplace(cache, found->second);
                return found->second;
            }
            probes.absent = std::move(resolution.absent);
            probes.passed = std::move(resolution.passed);
            if (c.source_modules.size() < 4096) {
                resolved.emplace(cache,
                                 SourceModuleId{static_cast<uint32_t>(c.source_modules.size())});
            }
        } else if (auto found = loaded.find(name); found != loaded.end()) {
            return found->second;
        }
        if (c.source_modules.size() >= 4096) {
            c.diagnostics.error("E0900", origin, "module graph exceeds the limit of 4096");
            return {};
        }
        SourceModuleId target{static_cast<uint32_t>(c.source_modules.size())};
        c.source_modules.push_back({key, {}, {}, name == "builtin"});
        c.source_modules.back().scope = module_scope;
        c.source_modules.back().root_package =
            c.options.resolve_module && module_scope && module_scope == c.options.root_scope;
        if (auto restricted = c.options.authority.find(module_scope.value);
            module_scope && restricted != c.options.authority.end()) {
            c.source_modules.back().authority = restricted->second;
        }
        loaded.emplace(key, target);
        if (auto problem = standard_module_target_problem(key, c.module.target); !problem.empty()) {
            c.diagnostics.error("E0240", origin,
                                "module '" + name + "' " + std::string(problem) +
                                    " (current target is " + c.module.target.triple + ")");
            return target;
        }
        ModuleLoadResult result;
        if (name == "builtin") {
            result = builtin_module();
        } else if (name == "target") {
            auto boolean = [](bool value) { return value ? "true" : "false"; };
            std::string text = "public const is_linux = ";
            text += boolean(c.module.target.os == OperatingSystem::Linux);
            text += "\npublic const is_macos = ";
            text += boolean(c.module.target.os == OperatingSystem::MacOS);
            text += "\npublic const is_windows = ";
            text += boolean(c.module.target.os == OperatingSystem::Windows);
            const auto& target = c.module.target;
            text += "\npublic const is_arm64 = ";
            text += boolean(target.architecture == Architecture::Arm64);
            text += "\npublic const is_x86_64 = ";
            text += boolean(target.architecture == Architecture::X86_64);
            text += "\npublic const is_riscv64 = ";
            text += boolean(target.architecture == Architecture::RiscV64);
            text += "\npublic const link_libc = ";
            text += boolean(target.uses_libc());
            text += "\npublic const has_runtime = ";
            text += boolean(target.has_runtime());
            for (const auto& environment : environment_table()) {
                if (!environment.constant.empty()) {
                    text += "\npublic const " + std::string(environment.constant) + " = ";
                    text += boolean(target.environment == environment.environment);
                }
            }
            text +=
                "\npublic const pointer_bits = " + std::to_string(target.layout.data_pointer.bits);
            text += "\npublic const little_endian = ";
            text += boolean(target.layout.little_endian);
            for (const auto& feature : cpu_feature_table()) {
                text += "\npublic const cpu_has_" + std::string(feature.name) + " = ";
                text += boolean(target.cpu_features.contains(feature.feature));
            }
            text += "\npublic const cpu_has_simd = ";
            text += boolean(target.simd);
            text += "\npublic enum CpuFeature: u32 {";
            for (const auto& feature : cpu_feature_table()) {
                text += "\n    case " + std::string(feature.name) + " = " +
                        std::to_string(static_cast<unsigned>(feature.feature));
            }
            text += "\n}";
            const DeviceTarget* device = c.module.device_target();
            DeviceCapabilities none{};
            const auto& caps = device ? device->capabilities : none;
            auto api = [&](DeviceApi kind) { return boolean(device && device->api == kind); };
            text += "\npublic const has_gpu = ";
            text += boolean(device);
            text += "\npublic const gpu_is_simulator = ";
            text += boolean(c.module.gpu_is_simulator);
            text += "\npublic const gpu_is_metal = ";
            text += api(DeviceApi::Metal);
            // Major * 10 + minor. A device constant, never a runtime capability probe.
            text += "\npublic const gpu_metal_version = ";
            text += std::to_string(device ? gpu::metal_version(device->name) : 0);
            text += "\npublic const gpu_is_cuda = ";
            text += api(DeviceApi::Cuda);
            text += "\npublic const gpu_is_vulkan = ";
            text += api(DeviceApi::Vulkan);
            text += "\npublic const gpu_has_f16 = ";
            text += boolean(device && caps.f16);
            text += "\npublic const gpu_has_bf16 = ";
            text += boolean(device && caps.bf16);
            text += "\npublic const gpu_has_f64 = ";
            text += boolean(device && caps.f64);
            text += "\npublic const gpu_has_simd_matrix = ";
            text += boolean(device && caps.matrix.side);
            const auto& matrix_caps = device ? caps : reference_device_capabilities();
            text += "\npublic const gpu_matrix_side = " + std::to_string(matrix_caps.matrix.side);
            text += "\npublic const gpu_matrix_lane_elements = " +
                    std::to_string(cfg::matrix_lane_elements(matrix_caps));
            text += "\npublic const gpu_matrix_exact = ";
            text += boolean(matrix_caps.matrix.arithmetic != MatrixArithmetic::Bound);
            auto pair = [&](MatrixElement input, MatrixElement accumulator) {
                return std::string(
                    boolean(cfg::matrix_supports(matrix_caps.matrix, input, accumulator)));
            };
            text +=
                "\npublic const gpu_matrix_f16 = " + pair(MatrixElement::F16, MatrixElement::F32);
            text += "\npublic const gpu_matrix_f16_accumulator = " +
                    pair(MatrixElement::F16, MatrixElement::F16);
            text +=
                "\npublic const gpu_matrix_bf16 = " + pair(MatrixElement::BF16, MatrixElement::F32);
            text += "\npublic const gpu_matrix_bf16_accumulator = " +
                    pair(MatrixElement::BF16, MatrixElement::BF16);
            text +=
                "\npublic const gpu_matrix_f32 = " + pair(MatrixElement::F32, MatrixElement::F32);
            text +=
                "\npublic const gpu_simd_width = " + std::to_string(device ? caps.simd_width : 0);
            text += "\npublic const gpu_max_group_threads = " +
                    std::to_string(device ? caps.max_group_threads : 0);
            text += "\npublic const gpu_max_group_memory = " +
                    std::to_string(device ? caps.max_group_memory : 0) + "\n";
            result.files.push_back({"<Yugo/target.yugo>", std::move(text)});
        } else if (!c.options.load_module) {
            result.error = "no module loader was provided";
        } else {
            try {
                result = c.options.load_module(key);
            } catch (const std::bad_alloc&) {
                throw;
            } catch (const std::exception& error) {
                result.error = error.what();
            }
        }
        if (result.error.empty() && result.files.empty()) {
            result.error = "module has no source files";
        }
        if (!result.error.empty()) {
            c.diagnostics.error("E0240", origin, "cannot import '" + name + "': " + result.error);
        } else {
            auto& module = c.source_modules[target.value];
            module.load_resource = std::move(result.load_resource);
            auto& loaded_origin = module.origin;
            loaded_origin = std::move(result.origin);
            loaded_origin.absent.insert(loaded_origin.absent.end(), probes.absent.begin(),
                                        probes.absent.end());
            loaded_origin.passed.insert(loaded_origin.passed.end(), probes.passed.begin(),
                                        probes.passed.end());
            pending.push_back({target, std::move(result.files), origin});
        }
        return target;
    };
    if (c.options.test) {
        request_module("test", {}, c.options.root_scope, true);
    }
    for (size_t index = 0; index < pending.size() && !c.diagnostics.full(); ++index) {
        auto work = std::move(pending[index]);
        std::erase_if(work.files, [&](const SourceInput& input) {
            return !source_matches_target(input.name, c.module.target);
        });
        if (work.files.empty()) {
            c.diagnostics.error("E0240", work.origin,
                                "module '" + c.source_modules[work.module.value].name +
                                    "' has no sources for " + c.module.target.triple);
            continue;
        }
        // Layout operations need literals at the call site; forwarding through source
        // wrappers would replace them with runtime strings.
        static constexpr cfg::RawOp layout_operations[] = {
            cfg::RawOp::OffsetOf, cfg::RawOp::ContainerOf, cfg::RawOp::ContainerOfConst,
            cfg::RawOp::Address,  cfg::RawOp::FromAddress, cfg::RawOp::IsAligned};
        bool raw_layout = c.source_modules[work.module.value].name == "raw";
        if (raw_layout) {
            work.files.insert(
                work.files.begin(),
                {"<Yugo/raw.layout.yugo>",
                 "public safe func offset_of<T: ?Movable>(_ field: StaticString) -> Int\n"
                 "public unsafe func container_of<T: ?Movable, U: ?Movable>(_ pointer: *mut U, "
                 "_ field: StaticString) -> *mut T\n"
                 "public unsafe func container_of_const<T: ?Movable, U: ?Movable>(_ pointer: *U, "
                 "_ field: StaticString) -> *T\n"
                 "public safe func address<T: ?Movable>(_ pointer: *T) -> UInt\n"
                 "public unsafe func from_address<T: ?Movable>(_ address: UInt) -> *mut T\n"
                 "public safe func is_aligned<T: ?Movable>(_ pointer: *T, _ alignment: UInt) "
                 "-> Bool\n"});
        }
        // In a test build the program's own module gains one generated file after its sources:
        // an agreement test for each `@reference` pair they declare.
        const auto first_declaration = c.ast.declarations.size();
        bool agreement = !c.options.test || work.module.value != 1;
        auto generated = [&] {
            if (std::exchange(agreement, true) || c.diagnostics.has_errors()) {
                return false;
            }
            auto tests = detail::agreement_tests(c, first_declaration);
            if (tests.empty()) {
                return false;
            }
            work.files.push_back({detail::agreement_file, std::move(tests)});
            return true;
        };
        for (size_t file_index = 0; file_index < work.files.size() || generated(); ++file_index) {
            auto& input = work.files[file_index];
            if (c.sources.size() >= 16384) {
                c.diagnostics.error("E0900", {}, "source file count exceeds the limit of 16384");
                return;
            }
            if (filenames.contains(input.name)) {
                c.diagnostics.error("E0240", {},
                                    "source file belongs to more than one input: " + input.name);
                continue;
            }
            const bool bundled = work.module.value != 1 &&
                                 bundled_source(c.source_modules[work.module.value].name, input);
            auto file = c.sources.add(std::move(input.name), std::move(input.text));
            filenames.emplace(c.sources.file(file).name, file);
            c.file_scopes.push_back({work.module, {}, bundled});
            c.source_modules[work.module.value].files.push_back(file);
            auto before = c.diagnostics.error_count();
            auto lexed = c.diagnostics.all().size();
            auto start = c.ast.declarations.size();
            auto tokens = lex(file, c.sources, c.atoms, c.diagnostics);
            if (c.diagnostics.error_count() == before && !c.diagnostics.full()) {
                parse(tokens, c.sources, c.atoms, c.ast, c.diagnostics);
            } else if (!c.diagnostics.full()) {
                // Parse anyway so declarations away from a lexical error survive; syntax
                // errors on a line with a lexical error only repeat it.
                std::set<uint32_t> lines;
                for (size_t i = lexed; i < c.diagnostics.all().size(); ++i) {
                    lines.insert(c.sources.position(c.diagnostics.all()[i].span).line);
                }
                Diagnostics parsed(1000);
                parse(tokens, c.sources, c.atoms, c.ast, parsed);
                for (const auto& diagnostic : parsed.all()) {
                    if (!lines.contains(c.sources.position(diagnostic.span).line)) {
                        c.diagnostics.emit(diagnostic);
                    }
                }
            }
            if (c.source_modules[work.module.value].builtin &&
                c.diagnostics.error_count() == before) {
                register_primitives(c, std::span(c.ast.declarations).subspan(start));
            }
            if (raw_layout && &input == &work.files.front() &&
                c.diagnostics.error_count() == before &&
                c.ast.declarations.size() == start + std::size(layout_operations)) {
                for (size_t i = 0; i < std::size(layout_operations); ++i) {
                    auto declaration = c.ast.declarations[start + i];
                    c.primitives[declaration.value] = sem::Primitive::Raw;
                    c.raw_primitives[declaration.value] = layout_operations[i];
                }
            }
            for (size_t declaration = start; declaration < c.ast.declarations.size();
                 ++declaration) {
                auto id = c.ast.declarations[declaration];
                const auto syntax = c.ast[id];
                if (syntax.kind == NodeKind::ModuleSafety) {
                    auto& module = c.source_modules[work.module.value];
                    auto safety = syntax.modifiers & Unsafe ? Safety::Unsafe : Safety::Safe;
                    if (declaration != start || syntax.attributes.count ||
                        (syntax.modifiers != Safe && syntax.modifiers != Unsafe)) {
                        c.diagnostics.error("E0280", syntax.span,
                                            "use one safe or unsafe module directive before "
                                            "imports and declarations");
                    } else if (module.declared_safety && *module.declared_safety != safety) {
                        c.diagnostics.emit({Severity::Error,
                                            "E0280",
                                            "conflicting module safety defaults",
                                            syntax.span,
                                            {{module.safety_span, "previous module default"}},
                                            {},
                                            {}});
                    } else {
                        module.declared_safety = safety;
                        module.default_safety = safety;
                        module.safety_span = syntax.span;
                    }
                    continue;
                }
                if (syntax.kind != NodeKind::Import) {
                    continue;
                }
                std::string name(c.atoms.get(syntax.name));
                if (auto problem = module_path_problem(name); !problem.empty()) {
                    c.diagnostics.error("E0240", syntax.span, problem);
                    continue;
                }
                auto dot = name.find('.');
                if (dot != std::string::npos) {
                    auto first = name.substr(0, dot);
                    if ((!standard_module_name(name) && standard_module_name(first)) ||
                        first == "builtin" || first == "target") {
                        c.diagnostics.emit(
                            {Severity::Error,
                             "E0240",
                             "'" + first + "' is a " +
                                 (standard_module_name(first) ? "standard library"
                                                              : "compiler-provided") +
                                 " module, which has no nested modules",
                             syntax.span,
                             {},
                             {"a nested module's path starts with a module of this program "
                              "or package"},
                             {}});
                        continue;
                    }
                }
                auto target =
                    request_module(name, syntax.span, c.source_modules[work.module.value].scope,
                                   test_source_name(c.sources.file(file).name));
                if (!target) {
                    return;
                }
                // Without `as`, the qualifier is the path's last component.
                Atom qualifier =
                    syntax.label ? syntax.label
                    : dot == std::string::npos
                        ? syntax.name
                        : c.atoms.intern(std::string_view(name).substr(name.rfind('.') + 1));
                auto& imports = c.file_scopes[file.value].imports;
                auto previous =
                    std::find_if(imports.begin(), imports.end(), [&](const SourceImport& import) {
                        return import.qualifier == qualifier;
                    });
                if (previous != imports.end()) {
                    if (previous->target != target) {
                        std::vector<std::string> notes;
                        if (!syntax.label && dot != std::string::npos) {
                            notes.push_back("a path's last component is its qualifier; name "
                                            "one of the modules with 'as'");
                        }
                        c.diagnostics.emit({Severity::Error,
                                            "E0240",
                                            "import qualifier names two modules",
                                            syntax.span,
                                            {{c.ast[previous->syntax].span, "previous import"}},
                                            std::move(notes),
                                            {}});
                    }
                    continue;
                }
                SourceImport import{target, id, qualifier};
                imports.push_back(import);
                c.source_modules[work.module.value].imports.push_back(import);
            }
        }
    }
    if (!c.diagnostics.full()) {
        check_cycles(c);
    }
}
}
