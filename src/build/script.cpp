#include "../commands.h"
#include "yugo/build/graph.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <csignal>
#include <fstream>
#include <stdexcept>
#include <unistd.h>

#ifndef YUGO_BUILD_API
#define YUGO_BUILD_API "tools/build"
#endif
namespace yugo {
namespace {
// Homebrew Clang with --no-default-config does not find the SDK like Apple cc.
// Resolve SDKROOT or xcrun explicitly for binding imports.
std::string apple_sdk() {
    if (auto root = process_environment("SDKROOT"); root && !root->empty()) {
        return *root;
    }
    auto found = run_process({"/usr/bin/xcrun", "--sdk", "macosx", "--show-sdk-path"}, 30);
    if (!found.ok()) {
        return {};
    }
    auto path = found.out.substr(0, found.out.find('\n'));
    std::error_code ec;
    return std::filesystem::is_directory(path, ec) ? path : std::string();
}
struct Parameter {
    std::vector<std::string> values;
    SourceSpan span;
    bool array = false;
};

using PendingToolchains = std::map<std::string, project::ToolchainSnapshot>;

// A script can consult availability or read a concrete path without putting a
// token in its graph. Conversely, a literal token needs no Builder lookup.
// Check both before accepting the plan, including plans from approved packages.
bool verify_requested_toolchains(const json::Value& plan, std::string_view graph,
                                 PendingToolchains& pending, build::DigestCache& digests,
                                 Diagnostics& diagnostics) {
    if (pending.empty()) {
        return true;
    }
    auto reads = plan.find("parameter-reads");
    std::set<std::string> keys;
    if (reads && reads->is_array()) {
        for (const auto& key : reads->items()) {
            if (key.is_string()) {
                keys.insert(key.string());
            }
        }
    }
    // An older --build-host-compiler may lack lookup reporting. In that case
    // retain eager verification rather than accepting an unchecked lookup.
    auto requested = [&](const std::string& key) {
        return !reads || !reads->is_array() || keys.contains(key) ||
               graph.find("{" + key + "}") != std::string::npos;
    };
    for (auto it = pending.begin(); it != pending.end();) {
        const auto& [name, snapshot] = *it;
        if (!requested("toolchain:" + name) && !requested("toolchain-digest:" + name)) {
            ++it;
            continue;
        }
        std::string problem;
        if (!build::verify_snapshot(snapshot.path, snapshot.sha256, problem, &digests)) {
            diagnostics.error("E0565", snapshot.span, problem);
            return false;
        }
        it = pending.erase(it);
    }
    return true;
}

bool mentions(const build::Action& action, std::string_view token) {
    auto in = [&](const std::vector<std::string>& words) {
        return std::any_of(words.begin(), words.end(),
                           [&](const std::string& word) { return word.find(token) != word.npos; });
    };
    return in(action.arguments) || in(action.inputs) || in(action.outputs) ||
           action.directory.find(token) != std::string::npos ||
           std::any_of(
               action.environment.begin(), action.environment.end(),
               [&](const auto& item) { return item.second.find(token) != item.second.npos; }) ||
           action.properties.dump().find(token) != std::string::npos;
}
// What is wrong with a script's `func plan` declaration, if anything: planner-main calls
// `plan(&b)`, so without this check the error would point into that file.
std::optional<std::string> plan_problem(std::string_view text, const std::string& script) {
    for (size_t at = text.find("func plan("); at != std::string_view::npos;
         at = text.find("func plan(", at + 1)) {
        auto start = text.rfind('\n', at);
        start = start == std::string_view::npos ? 0 : start + 1;
        auto before = text.substr(start, at - start);
        if (!before.empty() && before != "public " && before != "internal " &&
            before != "private ") {
            continue;
        }
        auto line = std::to_string(1 + std::count(text.begin(), text.begin() + long(at), '\n'));
        if (before == "private ") {
            return script + ":" + line + ": plan is private; yugoc's main cannot call it";
        }
        auto open = at + 10;
        auto close = text.find(')', open);
        std::string words;
        for (auto c : text.substr(open, close == std::string_view::npos ? 0 : close - open)) {
            if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
                if (!words.empty() && words.back() != ' ') {
                    words += ' ';
                }
            } else {
                words += c;
            }
        }
        while (!words.empty() && words.back() == ' ') {
            words.pop_back();
        }
        auto colon = words.find(':');
        bool shaped = words.starts_with("_ ") && colon != std::string::npos && colon > 2 &&
                      words.substr(colon) == ": inout build.Builder" && words.find(' ', 2) >= colon;
        auto rest = close == std::string_view::npos ? std::string_view() : text.substr(close + 1);
        auto next = rest.find_first_not_of(" \t");
        bool returns = next != std::string_view::npos && rest.substr(next).starts_with("->");
        if (!shaped || returns) {
            return script + ":" + line + ": plan is declared as `func plan(" + words + ")" +
                   (returns ? " -> ...`" : "`") +
                   "; yugoc's main calls `plan(&b)` on a "
                   "`func plan(_ b: inout build.Builder)` that returns nothing";
        }
        return std::nullopt;
    }
    return script + " does not define plan; a build script defines `func plan(_ b: inout "
                    "build.Builder)` at top level, and yugoc supplies main";
}
bool defines_main(std::string_view text) {
    for (size_t at = text.find("func main("); at != std::string_view::npos;
         at = text.find("func main(", at + 1)) {
        auto line = text.rfind('\n', at);
        auto before = text.substr(line == std::string_view::npos ? 0 : line + 1,
                                  at - (line == std::string_view::npos ? 0 : line + 1));
        if (before.empty() || before == "public ") {
            return true;
        }
    }
    return false;
}
void print_rows(std::ostream& out, const std::vector<std::pair<std::string, std::string>>& rows) {
    size_t width = 0;
    for (const auto& [name, description] : rows) {
        if (!description.empty()) {
            width = std::max(width, name.size());
        }
    }
    for (const auto& [name, description] : rows) {
        out << name;
        if (!description.empty()) {
            out << std::string(width - name.size() + 2, ' ') << description;
        }
        out << '\n';
    }
}
volatile std::sig_atomic_t interrupted = 0;
void interrupt_build(int) {
    interrupted = 1;
}
struct Signals {
    using Handler = void (*)(int);
    Handler interrupt, terminate;
    Signals()
        : interrupt(std::signal(SIGINT, interrupt_build)),
          terminate(std::signal(SIGTERM, interrupt_build)) {
        interrupted = 0;
    }
    ~Signals() {
        std::signal(SIGINT, interrupt);
        std::signal(SIGTERM, terminate);
    }
};
std::string compiler_path(const std::string& executable) {
    if (executable.find('/') != executable.npos) {
        return std::filesystem::absolute(executable).lexically_normal().string();
    }
    auto path = process_environment("PATH").value_or("/usr/bin:/bin");
    size_t start = 0;
    while (start <= path.size()) {
        auto end = path.find(':', start);
        auto directory = path.substr(start, end == path.npos ? path.size() - start : end - start);
        auto candidate = std::filesystem::path(directory) / executable;
        if (std::filesystem::is_regular_file(candidate) && access(candidate.c_str(), X_OK) == 0) {
            return std::filesystem::absolute(candidate).lexically_normal().string();
        }
        if (end == path.npos) {
            break;
        }
        start = end + 1;
    }
    throw std::runtime_error("cannot find compiler '" + executable + "' on PATH");
}
std::filesystem::path api_path(const std::filesystem::path& compiler) {
    auto installed = compiler.parent_path().parent_path() / YUGO_INSTALL_LIBDIR "/yugo-build";
    return std::filesystem::is_regular_file(installed / "build/build.yugo")
               ? installed
               : std::filesystem::path(YUGO_BUILD_API);
}
void pass_overrides(const Project& project, std::vector<std::string>& arguments,
                    std::string_view suite = {}) {
    if (project.worker_overrides.empty() || arguments.size() < 3 ||
        arguments[1] != "__build-compile") {
        return;
    }
    // Unit-test workers name {root}/yugo.toml. Approved scripts have already
    // expanded {root} to the dependency directory, but share the parent's lock.
    if (arguments[2] == "{root}/yugo.toml") {
        arguments[2] = project.manifest.path.string();
    } else if (arguments[2] != project.manifest.path) {
        auto slash = suite.find('/');
        if (slash == suite.npos) {
            return;
        }
        const auto& packages = project.graph.packages;
        const auto& edges = packages.front().build_dependencies;
        auto match = std::find_if(edges.begin(), edges.end(), [&](const auto& edge) {
            return edge.first == suite.substr(0, slash) &&
                   packages[edge.second].root / "yugo.toml" == arguments[2];
        });
        if (match == edges.end()) {
            return;
        }
        arguments[2] = project.manifest.path.string();
        arguments.insert(arguments.begin() + 3, {"--build-source-package", match->first});
    }
    arguments.insert(arguments.begin() + 3, {"--build-overrides", project.worker_overrides});
}
bool recursive_packages(const Project& project) {
    return std::any_of(project.graph.packages.begin(), project.graph.packages.end(),
                       [](const auto& package) { return package.sources.recursive(); });
}

bool compatible_layout(const Project& project, const std::string& path, const ProcessResult& help,
                       Diagnostics& diagnostics) {
    if (!recursive_packages(project) ||
        (help.ok() && help.out.find("[sources] layout = \"recursive\"") != std::string::npos)) {
        return true;
    }
    diagnostics.error("E0565", project.manifest.build.script_span,
                      "compiler " + path + " needs support for recursive source layouts");
    return false;
}

std::optional<json::Value>
evaluate_script(const Project& project, const project::PackageNode* dependency,
                const std::string& alias, const Command& command,
                const build::Context& target_context,
                const std::map<std::string, Parameter>& parameters, Diagnostics& diagnostics,
                std::ostream& out, std::ostream& err, const std::string& executable,
                build::DigestCache& digests, PendingToolchains& pending) {
    auto root = dependency ? dependency->root : project.manifest.root;
    auto script = dependency ? dependency->build_script : project.manifest.build.script;
    // Scripts written for the first build API defined main themselves.
    {
        std::string unread;
        auto text = read_file(root / *script, unread, 16 << 20);
        if (text && defines_main(*text)) {
            diagnostics.emit({Severity::Error,
                              "E0560",
                              (root / *script).string() +
                                  " defines main; a build script defines plan(_ b: inout "
                                  "build.Builder) instead, and yugoc supplies main",
                              project.manifest.build.script_span,
                              {},
                              {"rename `func main() -> Int` to `func plan(_ b: inout "
                               "build.Builder)`, drop `var b = build.builder()` and `return "
                               "b.finish()`"},
                              {}});
            return {};
        }
        if (auto problem = text ? plan_problem(*text, *script) : std::nullopt) {
            diagnostics.emit({Severity::Error,
                              "E0560",
                              *problem,
                              project.manifest.build.script_span,
                              {},
                              {},
                              {}});
            return {};
        }
    }
    auto compiler = compiler_path(
        command.build_host_compiler.empty() ? executable : command.build_host_compiler);
    if (!command.build_host_compiler.empty() && recursive_packages(project) &&
        !compatible_layout(project, compiler, run_process({compiler, "--help"}, 10), diagnostics)) {
        return {};
    }
    build::Context context;
    context.root = root;
    context.compiler = compiler;
    context.directory = project.manifest.root / "build/.yugo/planners";
    auto runtime = default_runtime(TargetInfo{}, compiler);
    auto api = api_path(compiler);
    build::Graph bootstrap;
    build::Action action;
    action.name = alias.empty() ? "root" : alias;
    // Do not add the project root to module search: listing it would walk build/.
    action.arguments = {
        compiler, "__build-compile", project.manifest.path.string(), "--build-script", "-O0", "-g0",
        "-I",     api.string()};
    pass_overrides(project, action.arguments);
    const auto& script_modules =
        dependency ? dependency->build_script_modules : project.manifest.build.script_modules;
    for (const auto& entry : script_modules) {
        auto alias = parse_module_alias(entry);
        action.arguments.push_back("-I");
        action.arguments.push_back(alias ? alias->name + "=" + (root / alias->directory).string()
                                         : (root / entry).string());
    }
    action.arguments.insert(action.arguments.end(),
                            {"-o", "{out}/planner", (root / *script).string(),
                             (api / "planner-main/main.yugo").string()});
    // This compiler writes a dependency record; a separate host compiler may predate them.
    bool recorded = command.build_host_compiler.empty();
    auto position = action.arguments.end() - 4;
    if (recorded) {
        action.arguments.insert(position, "--dependency-record={out}/inputs.json");
    } else {
        action.arguments.insert(position, {"-MD", "-MF", "{out}/inputs.d"});
    }
    if (command.options.json) {
        action.arguments.push_back("--diagnostics=json");
    }
    if (dependency) {
        action.arguments.insert(action.arguments.end(), {"--build-source-package", alias});
    }
    action.inputs = {(root / *script).string(), api.string(), standard_library(compiler).string()};
    action.inputs.push_back(project.manifest.path.string());
    for (size_t i = 1; i < project.graph.packages.size(); ++i) {
        action.inputs.push_back((project.graph.packages[i].root / "yugo.toml").string());
    }
    if (!runtime.empty()) {
        action.inputs.push_back(runtime.string());
    }
    for (const auto& [name, index] : project.graph.packages.front().build_dependencies) {
        const auto& package = project.graph.packages[index];
        for (const auto& module : package.sources.modules) {
            for (const auto& file : module.files) {
                action.inputs.push_back(file.string());
            }
        }
    }
    action.outputs = {"planner"};
    if (recorded) {
        action.dependency_record = "inputs.json";
    } else {
        action.depfile = "inputs.d";
    }
    action.directory = root.string();
    action.properties.set("script", (root / *script).string());
    bootstrap.actions.push_back(std::move(action));
    if (!build::validate(bootstrap, diagnostics)) {
        return {};
    }
    build::ExecutionOptions execution;
    execution.explain = command.build_explain;
    execution.cancelled = [] { return interrupted != 0; };
    execution.digests = &digests;
    auto compiled = build::execute(bootstrap, context, execution, diagnostics,
                                   command.build_plan || command.build_list ? err : out, err);
    if (!compiled.success) {
        return {};
    }
    std::error_code ec;
    std::filesystem::create_directories(context.directory, ec);
    TempDirectory invocation(context.directory, "plan-");
    auto output = invocation.path() / "graph.json";
    std::vector<std::string> arguments{compiled.artifacts.begin()->second.front().string(),
                                       "plan-output=" + output.string(), "root=" + root.string(),
                                       "target=" + target_context.target,
                                       "profile=" + target_context.profile};
    // A list option's values arrive as repeated arguments; a scalar option reads the last.
    for (const auto& [key, parameter] : parameters) {
        for (const auto& value : parameter.values) {
            arguments.push_back(key + "=" + value);
        }
    }
    for (const auto& [key, value] : target_context.paths) {
        arguments.push_back(key + "=" + value);
    }
    if (!pending.empty()) {
        arguments.emplace_back("plan-track-reads=1");
    }
    ProcessOptions process;
    process.directory = root;
    process.timeout_milliseconds = 30000;
    process.output_limit = 16 << 20;
    process.resident_memory_bytes = uint64_t{512} << 20;
    process.input = "";
    process.cancelled = execution.cancelled;
    auto result = run_process(arguments, process);
    (command.build_plan || command.build_list ? err : out) << result.out;
    err << result.err;
    if (!result.ok()) {
        diagnostics.error("E0560", project.manifest.build.script_span,
                          "build script failed: " +
                              (result.timed_out       ? "deadline exceeded"
                               : result.error.empty() ? "exit " + std::to_string(result.exit_code)
                                                      : result.error));
        return {};
    }
    std::string error;
    auto text = read_file(output, error, 16 << 20);
    auto parsed = text ? json::parse(*text, {16 << 20, 32}) : json::ParseResult{};
    if (!text || !parsed.value) {
        diagnostics.error("E0560", project.manifest.build.script_span,
                          "build script did not publish a valid graph: " +
                              (text ? parsed.error : error));
        return {};
    }
    if (!verify_requested_toolchains(*parsed.value, *text, pending, digests, diagnostics)) {
        return {};
    }
    if (!dependency) {
        auto names = [&](std::string_view key) {
            std::set<std::string> result;
            if (auto options = parsed.value->find(key); options && options->is_array()) {
                for (const auto& option : options->items()) {
                    if (option.is_string()) {
                        result.insert(option.string());
                    }
                }
            }
            return result;
        };
        auto declared = names("options"), lists = names("list-options");
        for (const auto& [name, parameter] : parameters) {
            auto span = parameter.span.file ? parameter.span : project.manifest.build.script_span;
            if (!declared.contains(name)) {
                diagnostics.error("E0560", span, "unknown build option '" + name + "'");
                return {};
            }
            if (parameter.array && !lists.contains(name)) {
                diagnostics.error("E0560", span,
                                  "build option '" + name +
                                      "' takes one value, not an array (the script declares it "
                                      "with string_option, bool_option or choice_option)");
                return {};
            }
        }
    }
    return std::move(parsed.value);
}
json::Value namespace_value(const json::Value& value, std::string_view prefix,
                            const std::filesystem::path& root) {
    if (value.is_string()) {
        auto text = value.string();
        size_t at = 0;
        while ((at = text.find("{artifact:", at)) != text.npos) {
            text.insert(at + 10, prefix);
            at += 10 + prefix.size();
        }
        at = 0;
        while ((at = text.find("{published:", at)) != text.npos) {
            text.insert(at + 11, prefix);
            at += 11 + prefix.size();
        }
        at = 0;
        while ((at = text.find("{out}/", at)) != text.npos) {
            text.insert(at + 6, prefix);
            at += 6 + prefix.size();
        }
        at = 0;
        while ((at = text.find("{root}", at)) != text.npos) {
            text.replace(at, 6, root.string());
            at += root.string().size();
        }
        return text;
    }
    if (value.is_array()) {
        auto array = json::Value::array();
        for (const auto& item : value.items()) {
            array.push(namespace_value(item, prefix, root));
        }
        return array;
    }
    if (value.is_object()) {
        auto object = json::Value::object();
        for (const auto& [key, item] : value.members()) {
            object.set(key, namespace_value(item, prefix, root));
        }
        return object;
    }
    return value;
}
bool apply_observed(Project& project, const Command& command, const build::ExecutionResult& result,
                    Diagnostics& diagnostics, std::ostream& err) {
    Compilation observed;
    for (const auto& [name, outputs] : result.artifacts) {
        for (const auto& output : outputs) {
            if (!output.string().ends_with(".authority.json")) {
                continue;
            }
            std::string error;
            auto text = read_file(output, error, 16 << 20);
            auto parsed = text ? json::parse(*text, {16 << 20, 32}).value : std::nullopt;
            if (!parsed || !parsed->is_array()) {
                diagnostics.error("E0562", {},
                                  "invalid cached authority record: " + output.string());
                return false;
            }
            for (const auto& entry : parsed->items()) {
                auto id = entry.string_field("id");
                auto effects = entry.integer_field("effects");
                auto unsafe = entry.bool_field("unsafe");
                if (!id || !effects || !unsafe || *effects < 0 || *effects > UINT32_MAX) {
                    diagnostics.error("E0562", {}, "invalid cached authority entry");
                    return false;
                }
                for (size_t i = 1; i < project.graph.packages.size(); ++i) {
                    if (project.graph.packages[i].lock_id == *id) {
                        auto& into = observed.observed_authority[uint32_t(i + 2)];
                        into.effects |= uint32_t(*effects);
                        into.unsafe = into.unsafe || *unsafe;
                    }
                }
            }
        }
    }
    std::string error, written;
    FileLock lock;
    Sources sources;
    if (project.local.replacements.empty()) {
        if (!lock.acquire(project.manifest.root / "build/.yugo/package.lock", 30000, error)) {
            diagnostics.error("E0562", {}, error);
            return false;
        }
        if (!read_lock(project, sources, diagnostics, project.lock, written)) {
            return false;
        }
    }
    bool ok = record_authority(project, command.locked, observed);
    observed.diagnostics.publish_warnings();
    render(observed.diagnostics, observed.sources, command.options.json, err);
    return ok;
}
} // namespace
int scripted_command(Project& project, const Command& command, Sources& sources,
                     Diagnostics& diagnostics, std::ostream& out, std::ostream& err,
                     const std::string& executable, BuildProgress* progress) {
    Signals signals;
    try {
        if ((command.name == "install" && command.install_prefix.empty()) ||
            (command.name == "package" && command.package_output.empty())) {
            diagnostics.error("E0564", {},
                              "install needs --prefix DIR; package needs --output FILE.tar");
            return fail(diagnostics, sources, command.options.json, err);
        }
        auto compiler = compiler_path(executable);
        build::Context context;
        context.root = project.manifest.root;
        context.compiler = compiler;
        context.target = project.manifest.build.target.value_or(host_target_triple());
        context.profile = project.manifest.build.profile.value_or("debug");
        context.runtime = command.options.runtime;
        context.macos_deployment_target =
            process_environment("MACOSX_DEPLOYMENT_TARGET").value_or("");
        for (const auto& [name, path] : project.source_paths) {
            context.paths["source:" + name] = path.string();
        }
        if (!save_build_overrides(project, diagnostics)) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        const auto& local = project.local;
        for (const auto& [name, snapshot] : local.toolchains) {
            if (!project.manifest.toolchains.contains(name)) {
                diagnostics.emit({Severity::Error,
                                  "E0565",
                                  "yugo.local.toml sets toolchain '" + name +
                                      "', which yugo.toml does not declare",
                                  snapshot.span,
                                  {},
                                  {"declare [toolchain." + name +
                                   "] in yugo.toml, with optional = true when not every "
                                   "machine has it"},
                                  {}});
                return fail(diagnostics, sources, command.options.json, err);
            }
        }
        build::DigestCache digests(context.root / "build/.yugo/digests.json");
        struct SaveDigests {
            build::DigestCache& cache;
            ~SaveDigests() {
                std::string ignored; // An unsaved cache only costs the next build time.
                cache.save(ignored);
            }
        } save_digests{digests};
        std::set<std::string> absent_toolchains;
        PendingToolchains pending;
        for (const auto& [name, declared] : project.manifest.toolchains) {
            auto snapshot = declared;
            if (auto moved = local.toolchains.find(name); moved != local.toolchains.end()) {
                snapshot.path = moved->second.path;
                snapshot.sha256 = moved->second.sha256;
                snapshot.span = moved->second.span;
            }
            auto path = std::filesystem::absolute(context.root / snapshot.path).lexically_normal();
            std::error_code ec;
            if (snapshot.optional &&
                (snapshot.path.empty() || !std::filesystem::exists(path / "snapshot.json", ec))) {
                absent_toolchains.insert(name);
                continue;
            }
            std::string problem;
            if (snapshot.optional) {
                snapshot.path = path.string();
                pending.emplace(name, snapshot);
            } else if (!build::verify_snapshot(path, snapshot.sha256, problem, &digests)) {
                diagnostics.error("E0565", snapshot.span, problem);
                return fail(diagnostics, sources, command.options.json, err);
            }
            context.paths["toolchain:" + name] = path.string();
            // A local path can omit the pin. In that case the planner can
            // still ask for the manifest digest, without walking any files.
            context.paths["toolchain-digest:" + name] =
                snapshot.sha256.empty()
                    ? digests.file_digest(path / "snapshot.json", problem).value_or("")
                    : snapshot.sha256;
        }

        context.cc = command.options.cc;
        {
            std::error_code ec;
            auto clang =
                command.options.clang.empty() ? project::default_clang() : command.options.clang;
            auto resolved = std::filesystem::canonical(clang, ec);
            context.clang = ec ? clang : resolved.string();
        }
        if (!command.options.bindgen.empty()) {
            context.bindgen = command.options.bindgen;
        } else {
            auto sibling = std::filesystem::path(compiler).parent_path() / "yugo-bindgen";
            if (std::filesystem::is_regular_file(sibling)) {
                context.bindgen = sibling.string();
            }
        }
        std::map<std::string, Parameter> parameters;
        auto layer = [&](const std::vector<project::BuildOptionValue>& options) {
            for (const auto& option : options) {
                parameters[option.name] = {option.values, option.span, option.array};
            }
        };
        if (!command.build_preset.empty()) {
            auto preset = project.manifest.build.presets.find(command.build_preset);
            if (preset == project.manifest.build.presets.end()) {
                diagnostics.error("E0560", {},
                                  "unknown build preset '" + command.build_preset + "'");
                return fail(diagnostics, sources, command.options.json, err);
            }
            if (!preset->second.target.empty()) {
                context.target = preset->second.target;
            }
            if (!preset->second.profile.empty()) {
                context.profile = preset->second.profile;
            }
            layer(preset->second.options);
        }
        layer(local.options);
        if (command.release) {
            context.profile = "release";
        }
        // Compiler flags remain authoritative over preset/manifest defaults.
        for (size_t i = 0; i < command.flags.size(); ++i) {
            const auto& flag = command.flags[i];
            if (flag.starts_with("--target")) {
                context.target = command.options.compile.target.triple;
            }
            if (flag.starts_with("--profile")) {
                context.profile =
                    command.options.compile.profile == Profile::Release ? "release" : "debug";
            }
        }
        context.compiler_flags = command.flags;
        const auto& profile =
            context.profile == "release" ? project.manifest.release : project.manifest.debug;
        if (profile.optimization) {
            context.optimization = std::to_string(*profile.optimization);
        }
        auto reserved = [](const std::string& name) {
            return name == "root" || name == "target" || name == "profile" || name == "runtime" ||
                   name.starts_with("source:") || name.starts_with("toolchain:") ||
                   name.starts_with("toolchain-digest:") || name == "plan-output" ||
                   name == "plan-track-reads";
        };
        for (const auto& [name, parameter] : parameters) {
            if (reserved(name)) {
                diagnostics.error("E0560", parameter.span, "reserved build option '" + name + "'");
                return fail(diagnostics, sources, command.options.json, err);
            }
        }
        std::set<std::string> from_command;
        for (const auto& [name, value] : command.build_options) {
            if (reserved(name)) {
                diagnostics.error("E0560", {}, "reserved build option '" + name + "'");
                return fail(diagnostics, sources, command.options.json, err);
            }
            auto& parameter = parameters[name];
            if (from_command.insert(name).second) {
                parameter = {};
            }
            parameter.values.push_back(value);
        }
        // The runtime artifact must match the object compiler's startup/TLS contract.
        // Linux defaults to libc-free, but an archive consumed by C needs hosted code.
        TargetInfo target = command.options.compile.target;
        target.triple = context.target;
        if (!target.link_libc) {
            target.link_libc = project.manifest.build.link_libc;
        }
        // Preserve the requested setting before resolve_target applies the host default.
        const auto link_libc = target.link_libc;
        if (auto problem = resolve_target(target); !problem.empty()) {
            diagnostics.error("E0300", {}, problem);
            return fail(diagnostics, sources, command.options.json, err);
        }
        if (auto problem = resolve_cpu_features(target); !problem.empty()) {
            diagnostics.error("E0300", {}, problem);
            return fail(diagnostics, sources, command.options.json, err);
        }
        context.target = target.triple;
        TargetInfo windows;
        windows.triple = "x86_64-windows";
        windows.runtime = target.runtime;
        windows.link_libc = link_libc;
        resolve_target(windows);
        resolve_cpu_features(windows);
        context.windows_ucrt = windows.uses_libc();
        context.windows_runtime =
            context.runtime.empty() ? default_runtime(windows, compiler).string() : context.runtime;
        context.x86_scalar = target.architecture == Architecture::X86 && !target.simd;
        TargetInfo win32;
        win32.triple = "x86-windows";
        win32.runtime = target.runtime;
        win32.link_libc = link_libc;
        win32.cpu_feature_request = context.x86_scalar ? "-sse2" : "";
        resolve_target(win32);
        resolve_cpu_features(win32);
        context.windows_x86_runtime =
            context.runtime.empty() ? default_runtime(win32, compiler).string() : context.runtime;
        context.windows_linker = default_coff_linker();
#ifdef YUGO_WINDOWS_AR
        if (std::error_code ec; std::filesystem::is_regular_file(YUGO_WINDOWS_AR, ec)) {
            context.windows_ar = YUGO_WINDOWS_AR;
        }
#endif
        if (!command.options.linker.empty()) {
            context.windows_linker = command.options.linker;
        }
        context.paths["runtime"] =
            (context.runtime.empty() ? default_runtime(target, compiler)
                                     : std::filesystem::path(context.runtime))
                .string();
        std::string error;
        // Directory isolation follows the selected toolchain location; action keys
        // separately hash compiler bytes. Avoid hashing the executable once merely
        // to choose a directory and again in every execution session.
        if (context.profile != "debug" && context.profile != "release") {
            diagnostics.error("E0560", {}, "build profile must be debug or release");
            return fail(diagnostics, sources, command.options.json, err);
        }
        auto configuration =
            context.target + "/" + context.profile + "/" + sha256_hex(compiler).substr(0, 16);
        context.directory = context.root / "build/.yugo" / configuration;
        if (auto publish = local.publish ? local.publish : project.manifest.build.publish) {
            context.publish_template = *publish;
        }
        context.publish_directory = build::publish_directory_for(context, context.target);
        auto document = evaluate_script(project, nullptr, "", command, context, parameters,
                                        diagnostics, out, err, compiler, digests, pending);
        if (!document) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        auto plan_errors = [&](const json::Value& plan, const std::string& alias) {
            if (const auto* errors = plan.find("errors"); errors && errors->is_array()) {
                for (const auto& message : errors->items()) {
                    if (message.is_string()) {
                        diagnostics.error("E0560", project.manifest.build.script_span,
                                          (alias.empty() ? "" : alias + ": ") + message.string());
                    }
                }
            }
        };
        plan_errors(*document, "");
        if (diagnostics.has_errors()) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        auto actions =
            document->find("actions") ? *document->find("actions") : json::Value::array();
        auto suites = document->find("tests") ? *document->find("tests") : json::Value::array();
        auto installs =
            document->find("install") ? *document->find("install") : json::Value::array();
        for (const auto& alias : project.manifest.build.approved_scripts) {
            auto edge = std::find_if(project.graph.packages.front().build_dependencies.begin(),
                                     project.graph.packages.front().build_dependencies.end(),
                                     [&](const auto& item) { return item.first == alias; });
            if (edge == project.graph.packages.front().build_dependencies.end()) {
                continue;
            }
            const auto& dependency = project.graph.packages[edge->second];
            auto dep = evaluate_script(project, &dependency, alias, command, context, {},
                                       diagnostics, out, err, compiler, digests, pending);
            if (!dep) {
                return fail(diagnostics, sources, command.options.json, err);
            }
            plan_errors(*dep, alias);
            if (diagnostics.has_errors()) {
                return fail(diagnostics, sources, command.options.json, err);
            }
            if (auto dep_pools = dep->find("pools"); dep_pools && dep_pools->is_object()) {
                auto pools =
                    document->find("pools") ? *document->find("pools") : json::Value::object();
                for (const auto& [name, capacity] : dep_pools->members()) {
                    pools.set(alias + "/" + name, capacity);
                }
                document->set("pools", pools);
            }
            for (const auto& [key, values] : dep->members()) {
                if ((key != "actions" && key != "tests") || !values.is_array()) {
                    continue;
                }
                for (const auto& original : values.items()) {
                    auto item = namespace_value(original, alias + "/", dependency.root);
                    item.set("name",
                             alias + "/" + std::string(original.string_field("name").value_or("")));
                    item.set("directory", dependency.root.string());
                    if (auto deps = original.find("dependencies"); deps && deps->is_array()) {
                        auto named = json::Value::array();
                        for (const auto& name : deps->items()) {
                            if (name.is_string()) {
                                named.push(alias + "/" + name.string());
                            }
                        }
                        item.set("dependencies", named);
                    }
                    if (key == "actions") {
                        item.set("default", false);
                        item.set("build-source-package", alias);
                        if (auto pool = item.string_field("pool"); pool && !pool->empty()) {
                            item.set("pool", alias + "/" + std::string(*pool));
                        }
                        if (auto outputs = original.find("outputs");
                            outputs && outputs->is_array()) {
                            auto paths = json::Value::array();
                            for (const auto& path : outputs->items()) {
                                if (path.is_string()) {
                                    paths.push(alias + "/" + path.string());
                                }
                            }
                            item.set("outputs", paths);
                        }
                        actions.push(std::move(item));
                    } else {
                        suites.push(std::move(item));
                    }
                }
            }
        }
        // Only verified toolchains participate in expansion and install identities.
        for (const auto& [name, snapshot] : pending) {
            context.paths.erase("toolchain:" + name);
            context.paths.erase("toolchain-digest:" + name);
        }
        document->set("actions", actions);
        document->set("tests", suites);
        document->set("install", installs);
        auto file =
            sources.add((context.root / "build.yugo.graph.json").string(), document->dump());
        auto graph = build::parse_graph(sources, file, diagnostics);
        if (!graph) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        bool has_ffi = std::any_of(project.graph.packages.begin(), project.graph.packages.end(),
                                   [](const auto& node) { return !node.ffi.empty(); });
        if (has_ffi && target.is_wasm()) {
            diagnostics.error("E0842", {}, "wasm32 does not support [ffi] native libraries");
            return fail(diagnostics, sources, command.options.json, err);
        }
        if (has_ffi) {
            build::Action ffi;
            ffi.name = "yugo-internal-ffi";
            ffi.default_target = false;
            ffi.generated = true;
            ffi.cache = false;
            ffi.outputs = {"yugo-ffi-receipt.json"};
            ffi.arguments = {compiler,
                             "__build-compile",
                             project.manifest.path.string(),
                             "--build-ffi-receipt",
                             "{out}/yugo-ffi-receipt.json",
                             "--target=" + context.target,
                             "--profile=" + context.profile};
            ffi.arguments.insert(ffi.arguments.end(), context.compiler_flags.begin(),
                                 context.compiler_flags.end());
            graph->actions.push_back(std::move(ffi));
        }
        for (const auto& name : absent_toolchains) {
            auto token = "{toolchain:" + name + "}";
            auto absent = [&](std::string_view what, const std::string& user, SourceSpan span) {
                diagnostics.emit({Severity::Error,
                                  "E0565",
                                  std::string(what) + " '" + user + "' uses toolchain '" + name +
                                      "', which is optional and not configured on this machine",
                                  span,
                                  {},
                                  {"set [toolchain." + name +
                                   "] path in yugo.local.toml, or leave it out when "
                                   "b.toolchain(\"" +
                                   name + "\").available is false"},
                                  {}});
            };
            for (const auto& action : graph->actions) {
                if (mentions(action, token)) {
                    absent("action", action.name, action.span);
                }
            }
            for (const auto& suite : graph->tests) {
                auto words = suite.arguments;
                words.insert(words.end(), suite.runner.begin(), suite.runner.end());
                if (suite.enabled && std::any_of(words.begin(), words.end(), [&](const auto& w) {
                        return w.find(token) != w.npos;
                    })) {
                    absent("suite", suite.name, {});
                }
            }
        }
        if (diagnostics.has_errors()) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        // Probe pinned compilers once: older snapshots lack dependency records, and those
        // that treat __build-compile as a filename require flag-style compilation.
        std::set<std::string> probed, flag_style;
        for (const auto& action : graph->actions) {
            auto compiler = action.properties.string_field("compiler");
            if (!compiler || *compiler == context.compiler ||
                (action.kind != "yugo-executable" && action.kind != "yugo-object" &&
                 action.kind != "metallib") ||
                !probed.insert(std::string(*compiler)).second) {
                continue;
            }
            auto path = build::expand(std::string(*compiler), context, {});
            auto help = run_process({path, "--help"}, 10);
            if (!compatible_layout(project, path, help, diagnostics)) {
                return fail(diagnostics, sources, command.options.json, err);
            }
            if (!project.worker_overrides.empty() &&
                (!help.ok() || help.out.find("--replace NAME=PATH") == std::string::npos)) {
                diagnostics.error("E0565", project.manifest.build.script_span,
                                  "pinned compiler " + path +
                                      " needs support for local dependency replacements");
                return fail(diagnostics, sources, command.options.json, err);
            }
            if (project.lock && !project.lock->patches.empty() &&
                (!help.ok() || help.out.find("patch init ") == std::string::npos)) {
                diagnostics.error("E0565", project.manifest.build.script_span,
                                  "pinned compiler " + path +
                                      " needs support for dependency patches and yugo.lock v2");
                return fail(diagnostics, sources, command.options.json, err);
            }
            if (help.ok() && help.out.find("--dependency-record=") != std::string::npos) {
                context.recording_compilers.insert(std::string(*compiler));
                continue;
            }
            auto worker = run_process({path, "__build-compile"}, 10);
            if (worker.err.find("E0560") == std::string::npos) {
                flag_style.insert(std::string(*compiler));
            }
        }
        if (recursive_packages(project)) {
            for (const auto& suite : graph->tests) {
                const auto& args = suite.arguments;
                if (!suite.enabled || args.size() < 2 || args[1] != "__build-compile" ||
                    args.front() == "{yugoc}" || args.front() == context.compiler ||
                    !probed.insert(args.front()).second) {
                    continue;
                }
                auto path = build::expand(args.front(), context, {});
                if (!compatible_layout(project, path, run_process({path, "--help"}, 10),
                                       diagnostics)) {
                    return fail(diagnostics, sources, command.options.json, err);
                }
            }
        }
        for (auto& action : graph->actions) {
            for (const auto& [name, path] : context.paths) {
                if (name.starts_with("toolchain:") && mentions(action, "{" + name + "}")) {
                    action.inputs.push_back(path);
                }
            }
            if (action.kind.starts_with("yugo-") || action.kind == "metallib") {
                auto own_compiler = action.properties.string_field("compiler");
                bool pinned = own_compiler && *own_compiler != context.compiler;
                if (pinned && flag_style.contains(std::string(*own_compiler))) {
                    continue;
                }
                action.properties.set("package-manifest", project.manifest.path.string());
                if (has_ffi) {
                    action.inputs.push_back("{artifact:yugo-internal-ffi}");
                }
                // The resolved graph's identities and content, not a mutable lock's
                // observed-authority fields, are compilation inputs. A pinned compiler reads
                // its own standard library (inside its snapshot, already an input).
                if (!pinned) {
                    action.inputs.push_back(standard_library(compiler).string());
                }
                auto action_target = target;
                if (auto own = action.properties.string_field("target");
                    own && !own->empty() && *own != context.target) {
                    action_target.triple = std::string(*own);
                    action_target.link_libc = link_libc;
                    if (!resolve_target(action_target).empty()) {
                        action_target = target;
                    }
                }
                auto runtime = context.runtime.empty() ? default_runtime(action_target, compiler)
                                                       : std::filesystem::path(context.runtime);
                // A pinned compiler links its own runtime (inside its snapshot).
                if (action_target.is_wasm() && !pinned && action.kind == "yugo-executable") {
                    action.inputs.push_back(wasm_linker(command.options.linker));
                }
                if (!runtime.empty() && !action.properties.find("runtime") && !pinned &&
                    (!action_target.is_wasm() || action.kind == "yugo-executable")) {
                    action.inputs.push_back(runtime.string());
                }
                for (size_t i = 1; i < project.graph.packages.size(); ++i) {
                    const auto& node = project.graph.packages[i];
                    action.inputs.push_back((node.root / "yugo.toml").string());
                    for (const auto& module : node.sources.modules) {
                        for (const auto& path : module.files) {
                            action.inputs.push_back(path.string());
                        }
                    }
                }
                action.inputs.push_back(project.manifest.path.string());
            }
        }
        if (target.os == OperatingSystem::MacOS && context.sysroot.empty() &&
            std::any_of(graph->actions.begin(), graph->actions.end(), [](const auto& action) {
                return (action.kind == "native-object" || action.kind == "native-executable" ||
                        action.kind == "shared-library" || action.kind == "bindgen") &&
                       !action.properties.string_field("sysroot");
            })) {
            context.sysroot = apple_sdk();
        }
        if (!build::lower(*graph, context, diagnostics)) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        if (!project.worker_overrides.empty()) {
            for (auto& action : graph->actions) {
                pass_overrides(project, action.arguments);
            }
            for (auto& suite : graph->tests) {
                pass_overrides(project, suite.arguments, suite.name);
            }
        }
        if (!build::validate(*graph, diagnostics)) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        for (const auto& entry : graph->publish) {
            if (auto name = build::published_name(entry); !name.empty()) {
                context.paths["published:" + name] =
                    build::published_path(*graph, context, entry).string();
            }
        }
        for (const auto& action : graph->actions) {
            if (mentions(action, "{published:")) {
                diagnostics.error("E0561", action.span,
                                  "action '" + action.name +
                                      "' names a published path, which exists only after the "
                                      "build; use the product itself ({artifact:...})");
            }
        }
        auto unpublished = [&](const std::string& word, const std::string& suite) {
            for (auto at = word.find("{published:"); at != std::string::npos;
                 at = word.find("{published:", at + 1)) {
                auto name = word.substr(at + 11, word.find('}', at) - at - 11);
                if (!context.paths.contains("published:" + name)) {
                    diagnostics.error("E0561", {},
                                      "suite '" + suite + "' names the published path of '" + name +
                                          "', which the script does not publish");
                }
            }
        };
        for (const auto& suite : graph->tests) {
            for (const auto* words : {&suite.arguments, &suite.runner}) {
                for (const auto& word : *words) {
                    unpublished(word, suite.name);
                }
            }
            unpublished(suite.directory, suite.name);
            for (const auto& [key, value] : suite.environment) {
                unpublished(value, suite.name);
            }
        }
        if (diagnostics.has_errors()) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        if (command.build_plan) {
            out << build::describe(*graph).dump() << '\n';
            return 0;
        }
        std::vector<size_t> selected_suites;
        if (command.name == "test" && !graph->discovered.empty()) {
            build::ExecutionOptions listing;
            listing.digests = &digests;
            listing.jobs = command.build_jobs;
            listing.explain = command.build_explain;
            listing.default_targets = false;
            listing.cancelled = [] { return interrupted != 0; };
            for (const auto& entry : graph->discovered) {
                listing.targets.push_back(entry.lister);
            }
            auto listed = build::execute(*graph, context, listing, diagnostics,
                                         command.build_list ? err : out, err);
            if (!listed.success) {
                return fail(diagnostics, sources, command.options.json, err);
            }
            for (const auto& entry : graph->discovered) {
                std::string error;
                auto path = listed.artifacts.at(entry.lister).at(entry.output);
                auto text = read_file(path, error, 16 << 20);
                if (!text) {
                    diagnostics.error("E0563", {}, "cannot read discovered suites: " + error);
                    return fail(diagnostics, sources, command.options.json, err);
                }
                if (!build::add_discovered_suites(*graph, entry, *text, diagnostics)) {
                    return fail(diagnostics, sources, command.options.json, err);
                }
            }
        }
        if (command.name == "test") {
            auto selected = build::select_suites(
                *graph, {command.build_suites, command.build_excludes}, diagnostics);
            if (!selected) {
                return fail(diagnostics, sources, command.options.json, err);
            }
            selected_suites = std::move(*selected);
        }
        if (command.build_list) {
            if (command.name == "test") {
                std::vector<std::pair<std::string, std::string>> rows;
                for (auto index : selected_suites) {
                    rows.emplace_back(graph->tests[index].name, graph->tests[index].description);
                }
                print_rows(out, rows);
                render(diagnostics, sources, command.options.json, err);
            } else {
                std::vector<std::pair<std::string, std::string>> rows;
                for (const auto& action : graph->actions) {
                    if (action.generated) {
                        continue;
                    }
                    auto label = action.name + (action.default_target ? "" : " (manual)");
                    rows.emplace_back(
                        label,
                        std::string(action.properties.string_field("description").value_or("")));
                }
                print_rows(out, rows);
            }
            return 0;
        }
        build::ExecutionOptions options;
        options.digests = &digests;
        options.jobs = command.build_jobs;
        options.explain = command.build_explain;
        for (const auto& requested : command.build_targets) {
            if (requested.find('*') == std::string::npos) {
                options.targets.push_back(requested);
                continue;
            }
            auto before = options.targets.size();
            for (const auto& action : graph->actions) {
                if (!action.generated && glob_match(action.name, requested)) {
                    options.targets.push_back(action.name);
                }
            }
            if (options.targets.size() == before) {
                diagnostics.error("E0561", {}, "no build target matches '" + requested + "'");
                return fail(diagnostics, sources, command.options.json, err);
            }
        }
        auto requested_targets = options.targets;
        options.default_targets =
            command.name != "test" && command.name != "install" && command.name != "package";
        auto select_references = [&](const std::string& value) {
            size_t at = 0;
            while ((at = value.find("{artifact:", at)) != value.npos) {
                auto end = value.find('}', at);
                auto name = value.substr(at + 10, end - at - 10);
                if (name.ends_with(":dir")) {
                    name.resize(name.size() - 4);
                }
                if (auto colon = name.rfind(':'); colon != name.npos) {
                    name.resize(colon);
                }
                options.targets.push_back(name);
                at = end + 1;
            }
            for (at = value.find("{published:"); at != value.npos;
                 at = value.find("{published:", at)) {
                auto end = value.find('}', at);
                options.targets.push_back(value.substr(at + 11, end - at - 11));
                at = end + 1;
            }
        };
        if (command.name == "install" || command.name == "package") {
            if (graph->install.empty()) {
                diagnostics.error("E0564", {}, "the build script declares no install entries");
                return fail(diagnostics, sources, command.options.json, err);
            }
            for (const auto& entry : graph->install) {
                select_references(entry.source);
            }
        }
        options.cancelled = [] { return interrupted != 0; };
        if (command.name == "test") {
            for (auto index : selected_suites) {
                const auto& suite = graph->tests[index];
                if (!suite.enabled) {
                    continue;
                }
                options.targets.insert(options.targets.end(), suite.dependencies.begin(),
                                       suite.dependencies.end());
                for (const auto* values : {&suite.arguments, &suite.runner}) {
                    for (const auto& argument : *values) {
                        select_references(argument);
                    }
                }
                select_references(suite.directory);
                for (const auto& [key, value] : suite.environment) {
                    select_references(value);
                }
            }
        }
        auto built =
            build::execute_with_progress(*graph, context, options, diagnostics, out, err, progress);
        if (!built.success || !apply_observed(project, command, built, diagnostics, err) ||
            !build::publish(*graph, context, built, diagnostics)) {
            return fail(diagnostics, sources, command.options.json, err);
        }
        std::error_code ec;
        std::filesystem::create_directories(context.directory, ec);
        write_file_atomic(context.directory / "last-build.json", built.events.dump(), error);
        if (command.name == "test") {
            bool ok =
                build::run_tests(*graph, context, built, options, selected_suites,
                                 context.directory / "reports/tests.json", diagnostics, out, err);
            render(diagnostics, sources, command.options.json, err);
            return ok ? 0 : 101;
        }
        if (command.name == "install" || command.name == "package") {
            if ((command.name == "install" && command.install_prefix.empty()) ||
                (command.name == "package" && command.package_output.empty())) {
                diagnostics.error("E0564", {},
                                  "install needs --prefix DIR; package needs --output FILE.tar");
                return fail(diagnostics, sources, command.options.json, err);
            }
            std::optional<TempDirectory> package_stage;
            if (command.name == "package") {
                package_stage.emplace(context.directory, "package-");
            }
            auto prefix = command.name == "install" ? std::filesystem::path(command.install_prefix)
                                                    : package_stage->path() / "root";
            if (!build::install(*graph, context, built, prefix, diagnostics)) {
                return fail(diagnostics, sources, command.options.json, err);
            }
            if (command.name == "package") {
                auto output = std::filesystem::absolute(command.package_output);
                std::filesystem::create_directories(output.parent_path(), ec);
                if (!build::archive_package(prefix, output, error)) {
                    diagnostics.error("E0564", {}, error);
                    return fail(diagnostics, sources, command.options.json, err);
                }
            }
        }
        if (command.name == "run") {
            std::vector<std::string> candidates;
            for (const auto& action : graph->actions) {
                if ((action.kind == "yugo-executable" || action.kind == "native-executable" ||
                     action.kind == "sign") &&
                    built.artifacts.contains(action.name) &&
                    (requested_targets.empty()
                         ? action.default_target
                         : std::find(requested_targets.begin(), requested_targets.end(),
                                     action.name) != requested_targets.end())) {
                    auto triple = action.properties.string_field("target").value_or(context.target);
                    if (triple == "wasm32" || triple == "wasm32-unknown-unknown") {
                        diagnostics.error("E0842", action.span,
                                          "instantiate a wasm32 module in a "
                                          "WebAssembly host instead of running it");
                        return fail(diagnostics, sources, command.options.json, err);
                    }
                    candidates.push_back(action.name);
                }
            }
            if (candidates.size() != 1) {
                std::string listed;
                for (const auto& name : candidates) {
                    listed += (listed.empty() ? " (" : ", ") + name;
                }
                diagnostics.error("E0561", {},
                                  "run needs exactly one executable" +
                                      (listed.empty() ? std::string() : listed + ")") +
                                      "; name it: yugoc run NAME -- ARGUMENTS");
                return fail(diagnostics, sources, command.options.json, err);
            }
            auto image = built.artifacts.at(candidates.front()).front().string();
            auto arguments = project.manifest.run.runner;
            bool replaced = false;
            for (auto& argument : arguments) {
                size_t at = 0;
                while ((at = argument.find("{image}", at)) != argument.npos) {
                    argument.replace(at, 7, image);
                    at += image.size();
                    replaced = true;
                }
            }
            if (!replaced) {
                arguments.push_back(image);
            }
            arguments.insert(arguments.end(), command.options.program_arguments.begin(),
                             command.options.program_arguments.end());
            auto run = run_attached(arguments, {}, context.root);
            if (!run.error.empty()) {
                diagnostics.error("E0562", {}, run.error);
                return fail(diagnostics, sources, command.options.json, err);
            }
            return run.exit_code;
        }
        if (progress) {
            progress->finish();
        }
        out << "Build complete: " << built.executed << " executed, " << built.reused << " reused\n";
        return 0;
    } catch (const std::exception& error) {
        if (progress) {
            progress->clear();
        }
        diagnostics.error("E0560", project.manifest.build.script_span, error.what());
        return fail(diagnostics, sources, command.options.json, err);
    }
}
} // namespace yugo
