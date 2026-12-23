#include "windows_link.h"
#include "yugo/build/graph.h"
#include "yugo/target.h"
#include <algorithm>
#include <cctype>
#include <set>

namespace yugo::build {
namespace {
std::vector<std::string> list(const json::Value& value, const char* key) {
    std::vector<std::string> result;
    if (auto items = value.find(key); items && items->is_array()) {
        for (const auto& item : items->items()) {
            if (item.is_string()) {
                result.push_back(item.string());
            }
        }
    }
    return result;
}
std::string field(const json::Value& v, const char* key, std::string fallback = {}) {
    return std::string(v.string_field(key).value_or(fallback));
}
void append(std::vector<std::string>& into, const std::vector<std::string>& values) {
    into.insert(into.end(), values.begin(), values.end());
}
// SDKSettings.json identifies an Apple SDK without hashing every header on each
// build; other sysroots require a directory digest.
std::string sysroot_identity(const std::string& sysroot) {
    auto settings = std::filesystem::path(sysroot) / "SDKSettings.json";
    std::error_code ec;
    return std::filesystem::is_regular_file(settings, ec) ? settings.string() : sysroot;
}
bool windows_target(const std::string& triple) {
    if (triple.find("windows") == triple.npos) {
        return false;
    }
    TargetInfo target;
    target.triple = triple;
    return resolve_target(target).empty() && target.os == OperatingSystem::Windows;
}
bool macos_target(const std::string& target) {
    if (target.empty()) {
#ifdef __APPLE__
        return true;
#else
        return false;
#endif
    }
    return target.find("macos") != target.npos || target.find("apple") != target.npos;
}
std::string source_language(const std::string& source) {
    if (source.find("{artifact:") != source.npos) {
        return {};
    }
    auto extension = std::filesystem::path(source).extension().string();
    if (extension == ".c") {
        return "c";
    }
    if (extension == ".m") {
        return "objective-c";
    }
    if (extension == ".mm") {
        return "objective-c++";
    }
    if (extension == ".cc" || extension == ".cpp" || extension == ".cxx" || extension == ".C") {
        return "c++";
    }
    if (extension == ".s") {
        return "assembler";
    }
    if (extension == ".S") {
        return "assembler-with-cpp";
    }
    return {};
}
} // namespace
bool lower(Graph& graph, const Context& context, Diagnostics& diagnostics) {
    auto errors = diagnostics.error_count();
    graph.pools.try_emplace("compiler", 2);
    for (size_t i = 0, count = graph.actions.size(); i < count; ++i) {
        const auto& product = graph.actions[i];
        if ((product.kind != "yugo-executable" && product.kind != "native-executable" &&
             product.kind != "shared-library") ||
            !product.properties.find("entitlements")) {
            continue;
        }
        Action link = product;
        link.name = product.name + "/unsigned";
        link.generated = true;
        link.default_target = false;
        auto properties = json::Value::object();
        for (const auto& [key, value] : product.properties.members()) {
            if (key != "entitlements" && key != "description") {
                properties.set(key, value);
            }
        }
        properties.set("name", link.name);
        link.properties = std::move(properties);
        auto signer = json::Value::object();
        signer.set("kind", "sign");
        signer.set("name", product.name);
        auto source = json::Value::array();
        source.push("{artifact:" + link.name + "}");
        signer.set("sources", source);
        for (const auto* key : {"entitlements", "description", "target"}) {
            if (const auto* value = product.properties.find(key)) {
                signer.set(key, *value);
            }
        }
        auto& sign = graph.actions[i];
        sign.kind = "sign";
        sign.properties = std::move(signer);
        sign.arguments.clear();
        sign.inputs.clear();
        graph.actions.push_back(std::move(link));
    }
    for (size_t i = 0, count = graph.actions.size(); i < count; ++i) {
        if (graph.actions[i].kind != "native-library") {
            continue;
        }
        auto sources = list(graph.actions[i].properties, "sources");
        if (sources.empty() || graph.actions[i].outputs.size() != 1) {
            diagnostics.error("E0561", graph.actions[i].span,
                              "native-library needs sources and one output, its archive");
            continue;
        }
        auto objects = json::Value::array();
        for (size_t n = 0; n < sources.size(); ++n) {
            Action object = graph.actions[i];
            object.name = graph.actions[i].name + "/" + std::to_string(n);
            object.kind = "native-object";
            object.default_target = false;
            object.generated = true;
            auto extension =
                windows_target(field(object.properties, "target", context.target)) ? ".obj" : ".o";
            object.outputs = {std::filesystem::path(sources[n]).stem().string() + extension};
            object.properties.set("kind", "native-object");
            auto single = json::Value::array();
            single.push(sources[n]);
            object.properties.set("sources", single);
            objects.push("{artifact:" + object.name + "}");
            graph.actions.push_back(std::move(object));
        }
        auto& library = graph.actions[i];
        library.kind = "archive";
        library.properties.set("kind", "archive");
        library.properties.set("sources", objects);
    }
    for (size_t i = 0, count = graph.actions.size(); i < count; ++i) {
        const auto& link = graph.actions[i];
        if (link.kind != "native-executable" && link.kind != "shared-library") {
            continue;
        }
        auto sources = list(link.properties, "sources");
        bool direct = field(link.properties, "link-driver") == "linker" ||
                      windows_target(field(link.properties, "target", context.target));
        if (sources.size() < 2 && !(direct && !sources.empty())) {
            continue;
        }
        auto explicit_language = field(link.properties, "language");
        auto linked = list(link.properties, "links");
        std::vector<std::string> objects;
        bool cpp = false;
        for (size_t n = 0; n < sources.size(); ++n) {
            auto language =
                explicit_language.empty() ? source_language(sources[n]) : explicit_language;
            if (language.empty()) {
                objects.push_back(sources[n]);
                continue;
            }
            cpp = cpp || language == "c++" || language == "objective-c++";
            Action object = graph.actions[i];
            object.name = graph.actions[i].name + "/" + std::to_string(n);
            object.kind = "native-object";
            object.default_target = false;
            object.generated = true;
            auto extension =
                windows_target(field(object.properties, "target", context.target)) ? ".obj" : ".o";
            object.outputs = {std::filesystem::path(sources[n]).stem().string() + extension};
            auto properties = json::Value::object();
            for (const auto& [key, value] : graph.actions[i].properties.members()) {
                static const std::set<std::string_view> link_only{
                    "links",   "frameworks",   "libraries",   "rpaths",
                    "exports", "install-name", "link-driver", "linker-script",
                    "entry",   "tool",         "link-flags",  "windows-gui"};
                if (!link_only.contains(key)) {
                    properties.set(key, value);
                }
            }
            properties.set("kind", "native-object");
            properties.set("language", language);
            auto single = json::Value::array();
            single.push(sources[n]);
            properties.set("sources", single);
            object.properties = std::move(properties);
            objects.push_back("{artifact:" + object.name + "}");
            graph.actions.push_back(std::move(object));
        }
        auto& program = graph.actions[i];
        auto links = json::Value::array();
        for (const auto& object : objects) {
            links.push(object);
        }
        for (const auto& item : linked) {
            links.push(item);
        }
        program.properties.set("links", links);
        program.properties.set("sources", json::Value::array());
        if (cpp && explicit_language.empty()) {
            program.properties.set("language", "c++");
        }
    }
    // Public native interfaces propagate only through explicit `uses` edges.
    std::map<std::string, size_t> targets;
    for (size_t i = 0; i < graph.actions.size(); ++i) {
        targets.emplace(graph.actions[i].name, i);
    }
    auto originals = graph.actions;
    for (auto& action : graph.actions) {
        auto pending = list(action.properties, "uses");
        std::set<std::string> visited;
        // Yugo compilations take no C compile flags or include directories: only link
        // inputs propagate to them. Only products that link take link inputs: an object
        // or bindings compile would pass them to a compiler that does not link, and an
        // archive hands them on through its own `uses` instead of nesting them.
        bool yugo = action.kind == "yugo-executable" || action.kind == "yugo-object" ||
                    action.kind == "metallib";
        bool links = action.kind != "yugo-object" && action.kind != "metallib" &&
                     action.kind != "native-object" && action.kind != "archive" &&
                     action.kind != "bindgen";
        auto append_property = [&](const char* key, const std::vector<std::string>& values) {
            auto array =
                action.properties.find(key) ? *action.properties.find(key) : json::Value::array();
            for (const auto& value : values) {
                array.push(value);
            }
            action.properties.set(key, array);
        };
        for (size_t i = 0; i < pending.size(); ++i) {
            auto name = pending[i];
            if (!visited.insert(name).second) {
                continue;
            }
            auto found = targets.find(name);
            if (found == targets.end()) {
                diagnostics.error("E0561", action.span, "unknown native interface '" + name + "'");
                continue;
            }
            const auto& dependency = originals[found->second];
            action.dependencies.push_back(name);
            auto reference = "{artifact:" + name + "}";
            if (dependency.kind == "pkg-config") {
                if (!yugo) {
                    append_property("flags", {"@{artifact:" + name + ":0}"});
                }
                if (links) {
                    append_property("links", {"@{artifact:" + name + ":1}"});
                }
                action.inputs.push_back("{artifact:" + name + ":2}");
            } else if (!dependency.outputs.empty() && links) {
                if (dependency.kind == "shared-library" &&
                    windows_target(field(dependency.properties, "target", context.target))) {
                    reference = "{artifact:" + name + ":1}";
                }
                append_property("links", {reference});
            }
            auto runtime = field(dependency.properties, "runtime");
            if (!runtime.empty() && links) {
                append_property("links", {runtime});
            }
            if (yugo) {
                if (links) {
                    for (auto key : {"libraries", "frameworks"}) {
                        append_property(key, list(dependency.properties,
                                                  (std::string("interface-") + key).c_str()));
                    }
                }
            } else {
                for (auto key : {"includes", "libraries", "frameworks", "flags"}) {
                    append_property(key, list(dependency.properties,
                                              (std::string("interface-") + key).c_str()));
                }
            }
            append(pending, list(dependency.properties, "uses"));
        }
    }
    for (auto& a : graph.actions) {
        const auto& p = a.properties;
        if (p.bool_field("console").value_or(false)) {
            a.pool = "console";
            graph.pools.try_emplace("console", 1);
        }
        if (a.kind == "command" || a.kind == "group") {
            continue;
        }
        auto target = field(p, "target", context.target);
        bool windows = windows_target(target);
        bool ia32 = target.starts_with("x86-") || target.starts_with("i686-") ||
                    target.starts_with("i386-");
        bool gui = p.bool_field("windows-gui").value_or(false);
        if (gui &&
            (ia32 || !windows || (a.kind != "yugo-executable" && a.kind != "native-executable"))) {
            diagnostics.error("E0561", a.span, ".windows_gui() requires a Windows executable");
            continue;
        }
        auto sources = list(p, "sources");
        auto flags = list(p, "flags");
        if (windows && !ia32 && context.windows_ucrt &&
            (a.kind == "native-object" || a.kind == "bindgen")) {
            flags.insert(flags.begin(), {"-D_MT=1", "-D_DLL=1"});
        }
        auto links = list(p, "links");
        auto modules = list(p, "modules");
        auto output = a.outputs.empty() ? std::string{} : "{out}/" + a.outputs.front();
        append(a.inputs, sources);
        for (const auto& link : links) {
            a.inputs.push_back(link.starts_with('@') ? link.substr(1) : link);
        }
        if (a.kind != "cmake" && output.empty()) {
            diagnostics.error("E0561", a.span, "typed target '" + a.name + "' needs an output");
            continue;
        }
        auto optimization =
            field(p, "optimization",
                  context.optimization.empty() ? context.profile == "release" ? "2" : "0"
                                               : context.optimization);
        if (optimization != "0" && optimization != "1" && optimization != "2" &&
            optimization != "3") {
            diagnostics.error("E0561", a.span, "optimization must be 0, 1, 2 or 3");
        }
        if (a.kind == "yugo-executable" || a.kind == "yugo-object" || a.kind == "metallib") {
            a.pool = a.pool.empty() ? "compiler" : a.pool;
            a.arguments = {field(p, "compiler", context.compiler), "--profile=" + context.profile,
                           "-O" + optimization};
            auto manifest = field(p, "package-manifest");
            if (!manifest.empty()) {
                a.arguments.insert(a.arguments.begin() + 1, {"__build-compile", manifest});
                // Beside the first output: an action name can hold '/' (NAME/unsigned, a
                // dependency's targets), which would put the file inside that output.
                auto authority = a.outputs.front() + ".authority.json";
                a.outputs.push_back(authority);
                a.arguments.insert(a.arguments.end(), {"--build-authority", "{out}/" + authority});
                if (auto source_package = field(p, "build-source-package");
                    !source_package.empty()) {
                    a.arguments.insert(a.arguments.end(),
                                       {"--build-source-package", source_package});
                }
                if (p.bool_field("build-script").value_or(false)) {
                    a.arguments.push_back("--build-script");
                }
            }
            if (!target.empty()) {
                a.arguments.push_back("--target=" + target);
            }
            if (gui) {
                a.arguments.push_back("--windows-gui");
            }
            if (a.kind == "yugo-object") {
                a.arguments.push_back("-c");
            } else if (a.kind == "metallib") {
                a.arguments.push_back("--emit-metallib");
                for (const auto* extension : {".json", ".h"}) {
                    auto sidecar = std::filesystem::path(a.outputs.front())
                                       .replace_extension(extension)
                                       .string();
                    if (std::find(a.outputs.begin(), a.outputs.end(), sidecar) == a.outputs.end()) {
                        a.outputs.push_back(sidecar);
                    }
                }
            }
            auto runtime = field(p, "runtime", context.runtime);
            if (!runtime.empty()) {
                a.arguments.insert(a.arguments.end(), {"--runtime", runtime});
                a.inputs.push_back(runtime);
            }
            if (auto deployment = field(p, "deployment-target");
                !deployment.empty() && macos_target(target)) {
                a.environment.emplace_back("MACOSX_DEPLOYMENT_TARGET", deployment);
            }
            if (auto name = field(p, "module"); !name.empty()) {
                a.arguments.insert(a.arguments.end(), {"--module-name", name});
            }
            bool recorded = a.arguments.front() == context.compiler ||
                            context.recording_compilers.contains(a.arguments.front());
            for (const auto& module : modules) {
                a.arguments.insert(a.arguments.end(), {"-I", module});
                if (!recorded) {
                    auto alias = parse_module_alias(module);
                    a.inputs.push_back(alias ? alias->directory.string() : module);
                }
            }
            for (const auto& object : links) {
                a.arguments.insert(a.arguments.end(), {"--link-object", object});
            }
            for (const auto& framework : list(p, "frameworks")) {
                a.arguments.insert(a.arguments.end(),
                                   {"--link-object", "-framework", "--link-object", framework});
            }
            for (const auto& library : list(p, "libraries")) {
                a.arguments.insert(a.arguments.end(),
                                   {"--link-object", windows ? library + ".lib" : "-l" + library});
            }
            append(a.arguments, context.compiler_flags);
            append(a.arguments, flags);
            if (recorded) {
                a.dependency_record = "inputs.json";
                a.arguments.push_back("--dependency-record={out}/inputs.json");
            } else {
                a.depfile = "inputs.d";
                a.arguments.insert(a.arguments.end(), {"-MD", "-MF", "{out}/inputs.d"});
            }
            a.arguments.insert(a.arguments.end(), {"-o", output});
            append(a.arguments, sources);
        } else if (a.kind == "native-object" || a.kind == "native-executable" ||
                   a.kind == "shared-library") {
            for (const auto& source : sources) {
                a.inputs.push_back("@parent:" + source);
            }
            std::string named;
            for (const auto& source : sources) {
                if (named = source_language(source); !named.empty()) {
                    break;
                }
            }
            auto language = field(p, "language", named.empty() ? "c" : named);
            if (language == "assembly") {
                language = "assembler";
            }
            if (language == "assembly-with-cpp") {
                language = "assembler-with-cpp";
            }
            if (language != "c" && language != "c++" && language != "objective-c" &&
                language != "objective-c++" && language != "assembler" &&
                language != "assembler-with-cpp") {
                diagnostics.error("E0561", a.span,
                                  "unknown native source language '" + language + "'");
            }
            bool cpp = language == "c++" || language == "objective-c++";
            if (auto driver = field(p, "link-driver");
                !driver.empty() && driver != "linker" && driver != "compiler") {
                diagnostics.error("E0561", a.span,
                                  "link-driver must be \"compiler\" (the C driver, the default) "
                                  "or \"linker\" (the linker itself, such as ld.lld)");
            }
            if (windows && a.kind != "native-object") {
                std::string imports;
                if (a.kind == "shared-library") {
                    auto sibling =
                        std::filesystem::path(a.outputs.front()).replace_extension(".lib");
                    if (a.outputs.size() == 1) {
                        a.outputs.push_back(sibling.string());
                    }
                    if (a.outputs.size() != 2 ||
                        std::filesystem::path(a.outputs.front()).extension() != ".dll" ||
                        std::filesystem::path(a.outputs[1]).extension() != ".lib") {
                        diagnostics.error(
                            "E0561", a.span,
                            "a Windows shared library needs a .dll and a .lib output");
                        continue;
                    }
                    imports = "{out}/" + a.outputs[1];
                }
                if (!field(p, "install-name").empty() || !field(p, "linker-script").empty() ||
                    !list(p, "rpaths").empty() || !list(p, "frameworks").empty()) {
                    diagnostics.error("E0561", a.span,
                                      "Windows links do not support install names, linker scripts, "
                                      "frameworks or rpaths");
                }
                a.arguments = windows_link(field(p, "tool", context.windows_linker), output,
                                           imports, gui, field(p, "entry"), ia32);
                if (auto exports = field(p, "exports"); !exports.empty()) {
                    a.arguments.push_back("/def:" + exports);
                    a.inputs.push_back(exports);
                }
                append(a.arguments, list(p, "link-flags"));
                append(a.arguments, links);
                for (const auto& library : list(p, "libraries")) {
                    a.arguments.push_back(library + ".lib");
                }
                auto runtime = field(p, "runtime",
                                     ia32 ? context.windows_x86_runtime : context.windows_runtime);
                if (!runtime.empty()) {
                    a.arguments.push_back(runtime);
                    a.inputs.push_back(runtime);
                }
                continue;
            }
            if (a.kind != "native-object" && field(p, "link-driver") == "linker") {
                a.arguments = {field(p, "tool", "ld.lld")};
                if (auto entry = field(p, "entry"); !entry.empty()) {
                    a.arguments.insert(a.arguments.end(), {"-e", entry});
                }
                if (auto script = field(p, "linker-script"); !script.empty()) {
                    a.arguments.insert(a.arguments.end(), {"-T", script});
                    a.inputs.push_back(script);
                }
                append(a.arguments, list(p, "link-flags"));
                append(a.arguments, links);
                for (const auto& library : list(p, "libraries")) {
                    a.arguments.push_back("-l" + library);
                }
                a.arguments.insert(a.arguments.end(), {"-o", output});
                continue;
            }
            a.arguments = {field(p, "compiler",
                                 windows && !context.clang.empty() ? context.clang
                                 : cpp                             ? context.cxx
                                                                   : context.cc)};
            auto deployment = field(p, "deployment-target");
            if (!target.empty()) {
                TargetInfo t;
                t.triple = target;
                if (auto problem = resolve_target(t); !problem.empty()) {
                    diagnostics.error("E0561", a.span, problem);
                    continue;
                }
                if (!target_is_host(t)) {
                    // The native host driver may be GCC, whose driver has no
                    // --target flag. Cross actions select a Clang-compatible tool.
                    a.arguments.push_back("--target=" + t.triple);
                }
                if (ia32 && a.kind == "native-object") {
                    a.arguments.push_back("-march=i686");
                    if (context.x86_scalar) {
                        a.arguments.insert(a.arguments.end(),
                                           {"-mno-mmx", "-mno-sse", "-mno-sse2"});
                    } else {
                        a.arguments.push_back("-msse2");
                    }
                }
                // Keep Intel C and Objective-C++ helpers on the same minimum
                // as Yugo objects, even when the host SDK defaults to a newer OS.
                if (t.os == OperatingSystem::MacOS && ia32) {
                    deployment = t.macos_deployment_target;
                }
                if (t.os == OperatingSystem::MacOS && t.architecture == Architecture::X86_64 &&
                    deployment.empty() && context.macos_deployment_target.empty()) {
                    deployment = default_macos_deployment_target();
                }
            }
            // The macOS SDK found for the invocation is only a default for macOS actions; a
            // cross action (a freestanding Linux object) names its own sysroot, if any.
            auto sysroot = field(p, "sysroot", macos_target(target) ? context.sysroot : "");
            if (!sysroot.empty()) {
                a.arguments.insert(a.arguments.end(), {"-isysroot", sysroot});
                a.inputs.push_back(sysroot_identity(sysroot));
            }
            if (!deployment.empty() && macos_target(target)) {
                a.arguments.push_back("-mmacosx-version-min=" + deployment);
            }
            a.arguments.push_back("-O" + optimization);
            if (context.profile == "debug" && !p.bool_field("debug-info").has_value()) {
                a.arguments.push_back("-g");
            } else if (p.bool_field("debug-info").value_or(false)) {
                a.arguments.push_back("-g");
            }
            if (a.kind == "native-object") {
                if (sources.size() != 1) {
                    diagnostics.error(
                        "E0561", a.span,
                        "native-object needs exactly one source; register one object per source");
                }
                a.arguments.insert(a.arguments.end(), {"-x", language, "-c"});
                if (windows) {
                    a.arguments.insert(a.arguments.end(),
                                       {"-ffreestanding", "-fno-stack-protector"});
                } else {
                    a.arguments.push_back("-fPIC");
                }
                a.depfile = "inputs.d";
                a.arguments.insert(a.arguments.end(), {"-MD", "-MF", "{out}/inputs.d"});
            } else if (a.kind == "shared-library") {
                bool mac = macos_target(target);
                a.arguments.push_back(mac ? "-dynamiclib" : "-shared");
                if (auto exports = field(p, "exports"); !exports.empty()) {
                    a.arguments.push_back(
                        std::string(mac ? "-Wl,-exported_symbols_list," : "-Wl,--version-script=") +
                        exports);
                    a.inputs.push_back(exports);
                }
                if (auto install_name = field(p, "install-name"); !install_name.empty()) {
                    a.arguments.push_back(mac ? "-Wl,-install_name," + install_name
                                              : "-Wl,-soname," + install_name);
                }
            }
            if (a.kind != "native-object" && sources.size() == 1) {
                a.depfile = "inputs.d";
                a.arguments.insert(a.arguments.end(), {"-MD", "-MF", "{out}/inputs.d"});
            } else if (a.kind != "native-object" && sources.size() > 1) {
                diagnostics.error(
                    "E0561", a.span,
                    "compile multiple native sources as individual native-object targets");
            }
            for (const auto& include : list(p, "includes")) {
                a.arguments.insert(a.arguments.end(), {"-I", include});
                a.inputs.push_back(include);
            }
            for (const auto& define : list(p, "defines")) {
                a.arguments.push_back("-D" + define);
            }
            if (auto standard = field(p, "standard"); !standard.empty()) {
                a.arguments.push_back("-std=" + standard);
            }
            append(a.arguments, flags);
            append(a.arguments, sources);
            append(a.arguments, links);
            for (const auto& framework : list(p, "frameworks")) {
                a.arguments.insert(a.arguments.end(), {"-framework", framework});
            }
            for (const auto& library : list(p, "libraries")) {
                a.arguments.push_back("-l" + library);
            }
            for (const auto& path : list(p, "rpaths")) {
                a.arguments.push_back("-Wl,-rpath," + path);
            }
            if (a.kind != "native-object") {
                append(a.arguments, list(p, "link-flags"));
            }
            a.arguments.insert(a.arguments.end(), {"-o", output});
        } else if (a.kind == "archive") {
            a.arguments = {field(p, "tool", windows ? context.windows_ar : context.ar), "rcs",
                           output};
            append(a.arguments, sources);
            append(a.arguments, links);
        } else if (a.kind == "copy") {
            a.arguments = {"@copy"};
            append(a.arguments, sources);
            if (sources.size() != a.outputs.size()) {
                diagnostics.error("E0561", a.span, "copy needs one source per output");
            }
        } else if (a.kind == "write") {
            a.arguments = {"@write", field(p, "text")};
        } else if (a.kind == "template") {
            if (sources.size() != 1 || a.outputs.size() != 1) {
                diagnostics.error("E0561", a.span, "template needs one source and one output");
            }
            a.arguments = {"@template", sources.empty() ? std::string() : sources.front()};
            for (const auto& file : list(p, "value-files")) {
                a.arguments.insert(a.arguments.end(), {"--file", file});
                if (file.find("{artifact:") == file.npos) {
                    a.inputs.push_back(file);
                }
            }
            if (const auto* values = p.find("values"); values && values->is_object()) {
                for (const auto& [name, value] : values->members()) {
                    a.arguments.insert(a.arguments.end(), {"--value", name, value.string()});
                }
            }
        } else if (a.kind == "sign") {
            auto entitlements = field(p, "entitlements");
            if (sources.size() != 1 || entitlements.empty()) {
                diagnostics.error("E0561", a.span,
                                  "sign needs one source and an entitlements file");
            }
            a.inputs.push_back(entitlements);
            a.arguments = {"@sign", field(p, "tool", "codesign"), field(p, "identity", "-"),
                           entitlements};
            append(a.arguments, sources);
            a.pool = "sign";
            graph.pools.try_emplace("sign", 1);
        } else if (a.kind == "cmake" || a.kind == "autotools") {
            if (sources.size() != 1) {
                diagnostics.error("E0561", a.span,
                                  a.kind + " needs exactly one pinned source directory");
            }
            if (!p.find("timeout-ms")) {
                a.timeout_ms = 3600000;
            }
            if (const auto* jobs = p.find("jobs")) {
                auto n = jobs->integer();
                if (!n || *n < 1 || *n > 256) {
                    diagnostics.error("E0561", a.span, "jobs must be an integer in 1..256");
                } else {
                    a.jobs = unsigned(*n);
                }
            }
            if (a.kind == "cmake") {
                a.arguments = {"@cmake", field(p, "tool", "cmake")};
                append(a.arguments, sources);
                append(a.arguments, flags);
            } else {
                // @autotools MAKE SOURCE [--touch PATH]... -- CONFIGURE-ARGUMENTS...
                a.arguments = {"@autotools", field(p, "tool", "make")};
                append(a.arguments, sources);
                for (const auto& path : list(p, "touch")) {
                    a.arguments.insert(a.arguments.end(), {"--touch", path});
                }
                a.arguments.push_back("--");
                append(a.arguments, flags);
            }
        } else if (a.kind == "pkg-config") {
            auto variables = list(p, "variables");
            if (a.outputs.size() != (variables.empty() ? 3u : 4u) || field(p, "package").empty()) {
                diagnostics.error("E0561", a.span,
                                  "pkg-config needs package and three outputs: cflags, link "
                                  "flags, identity (and a fourth for its variables)");
            }
            a.arguments = {"@pkg-config", field(p, "tool", "pkg-config"), field(p, "package"),
                           field(p, "minimum-version")};
            for (const auto& path : list(p, "search-paths")) {
                a.arguments.insert(a.arguments.end(), {"--path", path});
            }
            for (const auto& name : variables) {
                a.arguments.insert(a.arguments.end(), {"--variable", name});
            }
            a.dependency_record = "inputs.json";
        } else if (a.kind == "export-library") {
            auto name = field(p, "package");
            auto library = field(p, "library");
            auto include = field(p, "include-directory", "include");
            auto safe = [](const std::string& value) {
                return !value.empty() && value.find("..") == value.npos &&
                       !std::filesystem::path(value).is_absolute() &&
                       std::all_of(value.begin(), value.end(), [](unsigned char c) {
                           return std::isalnum(c) || c == '/' || c == '_' || c == '-' || c == '.';
                       });
            };
            if (a.outputs.size() != 2 || !safe(name) || name.find('/') != name.npos ||
                !safe(library) || !safe(include)) {
                diagnostics.error("E0561", a.span,
                                  "export-library needs a package, relative "
                                  "library/include-directory and two outputs");
                continue;
            }
            std::string cmake = "get_filename_component(_yugo_prefix "
                                "\"${CMAKE_CURRENT_LIST_DIR}/../../..\" ABSOLUTE)\n";
            cmake += "if(NOT TARGET " + name + "::" + name + ")\n  add_library(" + name +
                     "::" + name + " UNKNOWN IMPORTED)\n";
            cmake += "  set_target_properties(" + name + "::" + name +
                     " PROPERTIES IMPORTED_LOCATION \"${_yugo_prefix}/" + library +
                     "\" INTERFACE_INCLUDE_DIRECTORIES \"${_yugo_prefix}/" + include +
                     "\")\nendif()\n";
            std::string pc =
                "prefix=${pcfiledir}/../..\nlibdir=${prefix}/lib\nincludedir=${prefix}/" + include +
                "\nName: " + name +
                "\nDescription: Yugo native library\nVersion: " + field(p, "version", "0.1.0") +
                "\nLibs: ${prefix}/" + library + "\nCflags: -I${includedir}\n";
            auto libraries = list(p, "interface-libraries");
            auto frameworks = list(p, "interface-frameworks");
            std::string interface, private_links;
            for (const auto& link : libraries) {
                if (!safe(link) || link.find('/') != link.npos) {
                    diagnostics.error("E0561", a.span,
                                      "export interface libraries must be library names");
                    continue;
                }
                interface += link + ";";
                private_links += " -l" + link;
            }
            for (const auto& framework : frameworks) {
                if (!safe(framework) || framework.find('/') != framework.npos) {
                    diagnostics.error("E0561", a.span, "invalid exported framework");
                    continue;
                }
                interface += "-framework " + framework + ";";
                private_links += " -framework " + framework;
            }
            if (!interface.empty()) {
                cmake += "set_property(TARGET " + name + "::" + name +
                         " PROPERTY INTERFACE_LINK_LIBRARIES \"" + interface + "\")\n";
            }
            if (!private_links.empty()) {
                pc += "Libs.private:" + private_links + "\n";
            }
            a.arguments = {"@write", cmake, pc};
        } else if (a.kind == "bindgen") {
            a.arguments = {"@bindgen",    field(p, "tool", context.bindgen),
                           "--out-dir",   "{out}/.bundle",
                           "--directory", a.directory};
            a.dependency_record = "inputs.json";
            if (a.outputs.size() != 3) {
                diagnostics.error("E0561", a.span,
                                  "bindgen needs three outputs: Yugo source, C helpers, metadata");
            }
            if (!target.empty()) {
                // Bindings see the API availability of the code that calls them: a macOS
                // triple without a version gets the deployment target Yugo code builds for.
                TargetInfo info;
                info.triple = target;
                auto triple = target;
                auto deployment = field(p, "deployment-target", context.macos_deployment_target);
                if (resolve_target(info).empty() && info.os == OperatingSystem::MacOS) {
                    info.macos_deployment_target = deployment;
                    triple = target_llvm_triple(info);
                } else if (triple.ends_with("-apple-macos")) {
                    triple += deployment.empty() ? default_macos_deployment_target() : deployment;
                }
                a.arguments.insert(a.arguments.end(), {"--target", triple});
            }
            if (auto standard = field(p, "standard"); !standard.empty()) {
                a.arguments.insert(a.arguments.end(), {"--std", standard});
            }
            if (auto clang = field(p, "clang", context.clang); !clang.empty()) {
                a.arguments.insert(a.arguments.end(), {"--clang", clang});
            }
            for (const auto& header : sources) {
                a.arguments.insert(a.arguments.end(), {"--header", header});
            }
            for (const auto& allow : list(p, "allow")) {
                a.arguments.insert(a.arguments.end(), {"--allow", allow});
            }
            for (const auto& file : list(p, "allow-files")) {
                a.arguments.insert(a.arguments.end(), {"--allow-file", file});
                a.inputs.push_back(file);
            }
            if (auto sysroot = field(p, "sysroot", macos_target(target) ? context.sysroot : "");
                !sysroot.empty()) {
                a.arguments.insert(a.arguments.end(), {"--c-arg", "-isysroot", "--c-arg", sysroot});
                a.inputs.push_back(sysroot_identity(sysroot));
            }
            for (const auto& include : list(p, "includes")) {
                a.arguments.insert(a.arguments.end(), {"--c-arg", "-I" + include});
                a.inputs.push_back(include);
            }
            for (const auto& define : list(p, "defines")) {
                a.arguments.insert(a.arguments.end(), {"--c-arg", "-D" + define});
            }
            for (const auto& flag : flags) {
                a.arguments.insert(a.arguments.end(), {"--c-arg", flag});
            }
        } else {
            diagnostics.error("E0561", a.span, "unknown build operation '" + a.kind + "'");
        }
    }
    return diagnostics.error_count() == errors;
}
} // namespace yugo::build
