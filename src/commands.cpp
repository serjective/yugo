#include "commands.h"
#include "project/patches.h"
#include "yugo/build/graph.h"
#include "yugo/json.h"
#include "yugo/project.h"
#include "yugo/toml.h"

#include <algorithm>
#include <iostream>
#include <map>
#include <set>

namespace yugo {
int fail(const Diagnostics& diagnostics, const Sources& sources, bool json, std::ostream& err) {
    render(diagnostics, sources, json, err);
    return 1;
}
namespace {
constexpr std::string_view command_words[] = {
    "init",   "new",   "build",    "run",     "test",    "check",
    "verify", "clean", "metadata", "fetch",   "update",  "add",
    "vendor", "proof", "patch",    "install", "package", "__build-compile"};

bool accepts_replacements(std::string_view name) {
    return name == "build" || name == "run" || name == "test" || name == "check" ||
           name == "verify" || name == "proof" || name == "fetch" || name == "metadata" ||
           name == "install" || name == "package";
}

bool parse_command(std::span<const std::string> arguments, Command& command,
                   Diagnostics& diagnostics) {
    command.name = arguments[0];
    auto action = command.options.action;
    for (size_t i = 1; i < arguments.size(); ++i) {
        const auto& arg = arguments[i];
        auto value = [&](std::string_view option) -> std::optional<std::string> {
            if (arg == option) {
                if (i + 1 < arguments.size()) {
                    return arguments[++i];
                }
                diagnostics.error("E0001", {}, "missing value after '" + arg + "'");
                return std::string{};
            }
            if (arg.starts_with(std::string(option) + "=")) {
                return arg.substr(option.size() + 1);
            }
            return std::nullopt;
        };
        if (arg == "--") {
            command.options.program_arguments.assign(arguments.begin() + long(i) + 1,
                                                     arguments.end());
            break;
        }
        if (auto v = value("--manifest-path")) {
            command.manifest_path = *v;
        } else if (auto v = value("--replace")) {
            auto equal = v->find('=');
            auto name = v->substr(0, equal);
            if (equal == v->npos || !project::valid_package_name(name) || equal + 1 == v->size() ||
                v->find('\0') != v->npos) {
                diagnostics.error("E0001", {}, "--replace needs NAME=PATH, e.g. tarih=../tarih");
            } else if (!command.replacements
                            .emplace(name, project::LocalReplacement{v->substr(equal + 1), {}})
                            .second) {
                diagnostics.error("E0001", {}, "duplicate --replace for '" + name + "'");
            }
        } else if (arg == "--no-local-replacements") {
            command.no_local_replacements = true;
        } else if (auto v = value("--build-target")) {
            command.build_targets.push_back(*v);
        } else if (auto v = value("--suite")) {
            command.build_suites.push_back(*v);
        } else if (auto v = value("--exclude")) {
            command.build_excludes.push_back(*v);
        } else if (auto v = value("--preset")) {
            command.build_preset = *v;
        } else if (auto v = value("--build-host-compiler")) {
            command.build_host_compiler = *v;
        } else if (auto v = value("--option")) {
            auto equal = v->find('=');
            if (equal == std::string::npos || equal == 0) {
                diagnostics.error("E0001", {}, "--option needs NAME=VALUE");
            } else {
                command.build_options.emplace_back(v->substr(0, equal), v->substr(equal + 1));
            }
        } else if (auto v = value("--jobs")) {
            size_t n = 0;
            if (!number(*v, n) || n < 1 || n > 256) {
                diagnostics.error("E0001", {}, "--jobs must be in 1..256");
            } else {
                command.build_jobs = unsigned(n);
                command.options.tests.jobs = unsigned(n);
            }
        } else if (auto v = command.name == "install" ? value("--prefix") : std::nullopt) {
            command.install_prefix = *v;
        } else if (auto v = command.name == "patch" ? value("--module") : std::nullopt) {
            command.patch_module = *v;
        } else if (auto v = command.name == "patch" ? value("--function") : std::nullopt) {
            command.patch_function = *v;
        } else if (auto v = command.name == "patch" ? value("--operation") : std::nullopt) {
            command.patch_operation = *v;
            if (*v != "body" && *v != "replace" && *v != "remove") {
                diagnostics.error("E0001", {}, "use --operation body, replace or remove");
            }
        } else if (auto v = command.name == "patch" ? value("--output") : std::nullopt) {
            command.patch_output = *v;
        } else if (auto v = command.name == "package" ? value("--output") : std::nullopt) {
            command.package_output = *v;
        } else if (auto v = command.name == "build" ? value("--progress") : std::nullopt) {
            if (*v == "auto") {
                command.progress = ProgressMode::Auto;
            } else if (*v == "plain") {
                command.progress = ProgressMode::Plain;
            } else if (*v == "off") {
                command.progress = ProgressMode::Off;
            } else {
                diagnostics.error("E0001", {}, "--progress must be auto, plain or off");
            }
        } else if (arg == "--plan") {
            command.build_plan = true;
        } else if (arg == "--explain") {
            command.build_explain = true;
        } else if (arg == "--list") {
            command.build_list = true;
        } else if (auto v = command.name == "build" ? value("--format") : std::nullopt) {
            command.format = *v;
            if (*v != "json") {
                diagnostics.error("E0001", {}, "build --format must be json");
            }
        } else if (auto v = command.name == "proof" ? value("--backend") : std::nullopt) {
            command.proof_backend = *v;
            if (*v != "all" && !proof::parse_backend(*v)) {
                diagnostics.error("E0001", {}, "--backend must be lean, hol4 or all");
            }
        } else if (auto v = command.name == "proof" ? value("--root") : std::nullopt) {
            command.proof_roots.push_back(*v);
        } else if (auto v = command.name == "proof" ? value("--claim") : std::nullopt) {
            command.proof_claims.push_back(*v);
        } else if (auto v = command.name == "proof" ? value("--format") : std::nullopt) {
            command.proof_text = *v == "text";
            if (*v != "text" && *v != "json") {
                diagnostics.error("E0001", {}, "proof --format must be text or json");
            }
        } else if (command.name == "proof" && arg == "--fresh") {
            command.proof_fresh = true;
        } else if (arg == "--locked" || arg == "--offline" || arg == "--frozen") {
            command.locked = command.locked || arg != "--offline";
            command.offline = command.offline || arg != "--locked";
        } else if (arg == "--release") {
            command.release = true;
            command.options.compile.profile = Profile::Release;
        } else if (arg == "--lib" && (command.name == "init" || command.name == "new")) {
            command.library = true;
        } else if (auto v = command.name == "init" ? value("--name") : std::nullopt) {
            command.package_name = *v;
        } else if (command.name == "update" && (arg == "--dry-run" || arg == "--pre")) {
            (arg == "--pre" ? command.prerelease : command.dry_run) = true;
        } else if (command.name == "vendor" && arg == "--verify") {
            command.verify = true;
        } else if (command.name == "add" && arg == "--dev") {
            command.dev = true;
        } else if (auto v = command.name == "add" ? value("--git") : std::nullopt) {
            command.git = *v;
        } else if (auto v = command.name == "add" ? value("--path") : std::nullopt) {
            command.path = *v;
        } else if (auto v = command.name == "add" ? value("--url") : std::nullopt) {
            command.url = *v;
        } else if (auto v = command.name == "add" ? value("--sha256") : std::nullopt) {
            command.sha256 = *v;
        } else if (auto v = command.name == "add" ? value("--version") : std::nullopt) {
            command.version = *v;
        } else if (auto v = command.name == "metadata" ? value("--format") : std::nullopt) {
            if (*v != "toml" && *v != "json") {
                diagnostics.error("E0001", {}, "--format must be toml or json");
            }
            command.format = *v;
        } else if (auto start = i; parse_flag(arguments, i, command.options, diagnostics)) {
            command.flags.insert(command.flags.end(), arguments.begin() + long(start),
                                 arguments.begin() + long(i) + 1);
        } else if (arg.starts_with('-')) {
            diagnostics.error("E0001", {},
                              "unknown option '" + arg + "' for yugoc " + command.name);
        } else {
            command.positional.push_back(arg);
        }
    }
    const auto& options = command.options;
    if ((!command.replacements.empty() || command.no_local_replacements) &&
        !accepts_replacements(command.name)) {
        diagnostics.error("E0001", {}, "local replacements do not apply to yugoc " + command.name);
    }
    bool interpret = options.action == Action::Interpret;
    if (options.windows_gui && command.name != "build" && command.name != "run") {
        diagnostics.error("E0001", {}, "--windows-gui applies to yugoc build or run");
    }
    if (options.emit_dll || (options.action != action &&
                             !(interpret && (command.name == "run" || command.name == "test")) &&
                             !(command.name == "verify" && options.action == Action::Verify))) {
        diagnostics.error("E0001", {},
                          "output selection flags (--check, --emit-*, -S, -c, --run, --verify...) "
                          "do not apply to yugoc " +
                              command.name + "; use flag-style yugoc for them");
    }
    if (!options.output.empty() || !options.module_roots.empty() ||
        !options.module_aliases.empty() || !options.package_roots.empty() || options.test ||
        options.compile.module_name != "Main") {
        diagnostics.error(
            "E0001", {},
            "-o, -I, --package-root, --module-name and --test do not apply to yugoc " +
                command.name + ": the project layout decides them");
    }
    if (command.name == "patch") {
        const auto& args = command.positional;
        bool init = args.size() == 2 && args.front() == "init" && !command.patch_function.empty() &&
                    command.patch_output.ends_with(".yugopatch");
        bool inspect = args.size() == 1 &&
                       (args[0] == "check" || args[0] == "diff" || args[0] == "list") &&
                       command.patch_module.empty() && command.patch_function.empty() &&
                       command.patch_output.empty() && command.patch_operation.empty();
        if (!init && !inspect) {
            diagnostics.error("E0001", {},
                              "use yugoc patch check, list, diff or init NAME [--module MODULE] "
                              "--function [Type.]name [--operation body|replace|remove] "
                              "--output FILE.yugopatch");
        }
    }
    bool takes_positional =
        command.name == "patch" || command.name == "test" || command.name == "init" ||
        command.name == "new" || command.name == "update" || command.name == "add" ||
        command.name == "proof" || command.name == "build" || command.name == "run";
    if (command.name == "proof" &&
        (command.positional.size() != 1 ||
         (command.positional[0] != "init" && command.positional[0] != "export" &&
          command.positional[0] != "check"))) {
        diagnostics.error("E0001", {}, "use yugoc proof init, export or check");
    }
    if (!command.proof_claims.empty() && command.positional != std::vector<std::string>{"check"}) {
        diagnostics.error("E0001", {}, "--claim applies only to proof check");
    }
    if (!takes_positional && !command.positional.empty()) {
        diagnostics.error("E0001", {},
                          "unexpected argument '" + command.positional.front() + "' for yugoc " +
                              command.name +
                              (command.name == "run" ? "; pass program arguments after --" : ""));
    }
    if (!options.program_arguments.empty() && command.name != "run" && command.name != "test") {
        diagnostics.error("E0001", {}, "yugoc " + command.name + " takes no program arguments");
    }
    return !diagnostics.has_errors();
}

std::string derived_name(std::string base) {
    for (auto& c : base) {
        auto byte = static_cast<unsigned char>(c);
        if (!(std::isalnum(byte) || c == '_') || byte >= 0x80) {
            c = '_';
        }
    }
    if (!base.empty() && std::isdigit(static_cast<unsigned char>(base[0]))) {
        base.insert(base.begin(), '_');
    }
    return base;
}
bool has_sources(const std::filesystem::path& src) {
    std::error_code ec;
    for (std::filesystem::directory_iterator it(src, ec), end; !ec && it != end; it.increment(ec)) {
        if (it->path().extension() == ".yugo") {
            return true;
        }
    }
    return false;
}
int create_package(Command& command, const std::filesystem::path& directory, std::string name,
                   std::ostream& out, std::ostream& err) {
    Diagnostics diagnostics;
    Sources sources;
    bool json = command.options.json;
    if (!project::valid_package_name(name) || project::reserved_package_name(name)) {
        diagnostics.emit({Severity::Error,
                          "E0522",
                          "'" + name + "' cannot be a package name",
                          {},
                          {},
                          {project::valid_package_name(name)
                               ? "it is reserved for the compiler and the standard library"
                               : "a package name is an ASCII identifier (letters, digits and "
                                 "'_') of at most 64 bytes",
                           "choose one with --name NAME"},
                          {}});
        return fail(diagnostics, sources, json, err);
    }
    std::error_code ec;
    if (std::filesystem::exists(directory / "yugo.toml", ec)) {
        diagnostics.error("E0522", {}, (directory / "yugo.toml").string() + " already exists");
        return fail(diagnostics, sources, json, err);
    }
    std::filesystem::create_directories(directory / "src", ec);
    if (ec) {
        diagnostics.error("E0002", {},
                          "cannot create " + (directory / "src").string() + ": " + ec.message());
        return fail(diagnostics, sources, json, err);
    }
    toml::Writer manifest;
    manifest.header({"package"});
    manifest.string("name", name);
    manifest.string("version", "0.1.0");
    manifest.string("kind", command.library ? "library" : "executable");
    auto compiler = *project::Version::parse(project::compiler_version);
    manifest.string("yugo", std::to_string(compiler.major) + "." + std::to_string(compiler.minor));
    manifest.header({"dependencies"});
    std::vector<std::pair<std::filesystem::path, std::string>> files{
        {directory / "yugo.toml", manifest.text()}};
    if (!has_sources(directory / "src")) {
        if (command.library) {
            files.push_back({directory / "src" / (name + ".yugo"),
                             "/// Adds two numbers.\npublic func add(_ first: Int, _ second: Int) "
                             "-> Int {\n    return first + second\n}\n"});
            files.push_back({directory / "src" / (name + ".test.yugo"),
                             "import test\n\n@test\nfunc addsNumbers() {\n    "
                             "test.expect_equal(add(60, 7), 67)\n}\n"});
        } else {
            files.push_back({directory / "src" / "main.yugo",
                             "func main() {\n    print(\"Hello from " + name + "\")\n}\n"});
        }
    }
    if (!std::filesystem::exists(directory / ".gitignore", ec)) {
        files.push_back({directory / ".gitignore", "/build/\n/yugo.local.toml\n"});
    }
    for (const auto& [path, text] : files) {
        std::string error;
        if (!write_file_atomic(path, text, error)) {
            diagnostics.error("E0002", {}, error);
            return fail(diagnostics, sources, json, err);
        }
    }
    out << "Created " << (command.library ? "library" : "executable") << " package '" << name
        << "' in " << directory.string() << "\n";
    return 0;
}
int init_command(Command& command, std::ostream& out, std::ostream& err) {
    Diagnostics diagnostics;
    Sources sources;
    if (command.positional.size() > 1) {
        diagnostics.error("E0001", {}, "yugoc init takes at most one directory");
        return fail(diagnostics, sources, command.options.json, err);
    }
    std::error_code ec;
    auto directory = std::filesystem::absolute(command.positional.empty()
                                                   ? std::filesystem::path(".")
                                                   : std::filesystem::path(command.positional[0]),
                                               ec);
    directory = directory.lexically_normal();
    if (!directory.has_filename()) {
        directory = directory.parent_path();
    }
    auto name = command.package_name.empty() ? derived_name(directory.filename().string())
                                             : command.package_name;
    return create_package(command, directory, name, out, err);
}
int new_command(Command& command, std::ostream& out, std::ostream& err) {
    Diagnostics diagnostics;
    Sources sources;
    if (command.positional.size() != 1) {
        diagnostics.error("E0001", {}, "yugoc new takes the package name: yugoc new NAME");
        return fail(diagnostics, sources, command.options.json, err);
    }
    std::filesystem::path directory = command.positional[0];
    std::error_code ec;
    if (std::filesystem::exists(directory, ec)) {
        diagnostics.error("E0522", {}, "'" + directory.string() + "' already exists");
        return fail(diagnostics, sources, command.options.json, err);
    }
    return create_package(command, std::filesystem::absolute(directory, ec),
                          directory.filename().string(), out, err);
}

void apply_settings(const project::Manifest& manifest, Options& options) {
    const auto& build = manifest.build;
    if (build.profile) {
        options.compile.profile = *build.profile == "release" ? Profile::Release : Profile::Debug;
    }
    if (build.target) {
        options.compile.target.triple = *build.target;
    }
    if (build.gpu_target) {
        set_gpu_targets(options.compile, *build.gpu_target);
    }
    if (build.link_libc) {
        options.compile.target.link_libc = *build.link_libc;
    }
    for (const auto& feature : build.cpu_features) {
        auto& request = options.compile.target.cpu_feature_request;
        request += (request.empty() ? "" : ",") + feature;
    }
    if (build.borrow_check) {
        options.compile.borrow_check = *build.borrow_check;
    }
    if (build.asm_references) {
        options.compile.asm_references = *build.asm_references;
    }
    if (build.default_safety) {
        options.compile.default_safety =
            *build.default_safety == "unsafe" ? Safety::Unsafe : Safety::Safe;
    }
    if (build.warnings_as_errors) {
        options.compile.warnings.as_errors = *build.warnings_as_errors;
    }
    options.compile.warnings.disabled = build.disabled_warnings;
    options.compile.warnings.requested = build.enabled_warnings;
    for (const auto& object : build.link_objects) {
        options.objects.push_back((manifest.root / object).string());
    }
    if (build.runtime_profile) {
        options.compile.runtime_profile_file = (manifest.root / *build.runtime_profile).string();
        options.compile.target.runtime_profile.mode = RuntimeMode::External;
    }
    if (build.linker_script && options.linker_script.empty()) {
        options.linker_script = (manifest.root / *build.linker_script).string();
    }
    if (build.strict_align && *build.strict_align) {
        options.strict_align = true;
    }
    options.runner = manifest.run.runner;
}
void apply_profile(const project::Manifest& manifest, Options& options) {
    const auto& profile =
        options.compile.profile == Profile::Release ? manifest.release : manifest.debug;
    if (profile.optimization && !options.optimization) {
        options.optimization = profile.optimization;
    }
    if (profile.overflow_checks && !options.compile.overflow_checks) {
        options.compile.overflow_checks = profile.overflow_checks;
    }
    if (profile.debug_info && !options.debug_info) {
        options.debug_info = *profile.debug_info == "none"    ? DebugInfoLevel::None
                             : *profile.debug_info == "lines" ? DebugInfoLevel::Lines
                                                              : DebugInfoLevel::Full;
    }
    const auto& test = manifest.test;
    TestRunOptions defaults;
    if (test.timeout && options.tests.timeout_seconds == defaults.timeout_seconds) {
        options.tests.timeout_seconds = *test.timeout;
    }
    if (test.steps && options.tests.steps == defaults.steps) {
        options.tests.steps = *test.steps;
    }
    if (test.jobs && !options.tests.jobs) {
        options.tests.jobs = *test.jobs;
    }
    if (test.leaks && !options.leaks) {
        options.leaks = test.leaks;
    }
    if (test.entitlements && options.tests.entitlements.empty()) {
        options.tests.entitlements =
            (manifest.root / *test.entitlements).lexically_normal().string();
    }
}

// Explicit scalar flags win even when equal to defaults; explicit lists replace
// manifest lists.
void apply_verify(const project::Manifest& manifest, const std::vector<std::string>& flags,
                  Options& options) {
    auto given = [&](std::string_view name) {
        return std::any_of(flags.begin(), flags.end(), [&](const std::string& flag) {
            return flag == name || (flag.starts_with(name) && flag.size() > name.size() &&
                                    flag[name.size()] == '=');
        });
    };
    const auto& settings = manifest.verify;
    auto& verification = options.verification;
    auto local = [&](const std::string& path) { return (manifest.root / path).lexically_normal(); };
    if (settings.proof_backend && !given("--verify-proof-backend")) {
        verification.proof.backend = *proof::parse_backend(*settings.proof_backend);
    }
    if (settings.encoding && !given("--verify-encoding")) {
        verification.encoding = *parse_verification_encoding(*settings.encoding);
    }
    if (settings.emit_proof && !verification.proof.emit_directory && !given("--verify-emit-lean")) {
        verification.proof.emit_directory = local(*settings.emit_proof);
    }
    if (settings.proof_cache && !verification.proof.library_cache &&
        !given("--verify-lean-cache")) {
        verification.proof.library_cache = local(*settings.proof_cache);
    }
    if (settings.proof_theorem_ms && !verification.proof.theorem_ms) {
        verification.proof.theorem_ms = *settings.proof_theorem_ms;
    }
    if (settings.proof_timeout_ms && !verification.proof.module_ms &&
        !given("--verify-lean-timeout-ms")) {
        verification.proof.module_ms = *settings.proof_timeout_ms;
    }
    verification.lean.certify = verification.lean.certify || settings.certify.value_or(false);
    verification.lean.trust_native =
        verification.lean.trust_native || settings.trust_native.value_or(false);
    if (settings.manifest && options.manifest_path.empty()) {
        options.manifest_path = local(*settings.manifest).string();
    }
    if (settings.emit_lean && verification.lean.emit_directory.empty()) {
        verification.lean.emit_directory = local(*settings.emit_lean);
    }
    if (settings.cache && verification.cache_directory.empty()) {
        verification.cache_directory = local(*settings.cache).string();
    }
    if (verification.only.empty()) {
        verification.only = settings.only;
    }
    if (verification.lean.translate.empty()) {
        verification.lean.translate = settings.translate;
    }
    if (verification.lean.refine.empty()) {
        verification.lean.refine = settings.refine;
    }
    if (verification.lean.agreements.empty()) {
        verification.lean.agreements = settings.agreements;
    }
    if (verification.lean.theorems.empty()) {
        for (const auto& path : settings.lean_theorems) {
            verification.lean.theorems.push_back(local(path));
        }
    }
    if (settings.timeout_ms && !given("--verify-timeout-ms")) {
        verification.limits.obligation_ms = *settings.timeout_ms;
    }
    if (settings.function_timeout_ms && !given("--verify-function-timeout-ms")) {
        verification.limits.function_ms = *settings.function_timeout_ms;
    }
    if (settings.invocation_timeout_ms && !given("--verify-invocation-timeout-ms")) {
        verification.limits.invocation_ms = *settings.invocation_timeout_ms;
    }
    if (settings.rlimit && !given("--verify-rlimit")) {
        verification.limits.solver_resources = *settings.rlimit;
    }
    if (settings.lean_timeout_ms && !given("--verify-lean-timeout-ms")) {
        verification.limits.lean_module_ms = *settings.lean_timeout_ms;
    }
    if (settings.jobs && !verification.lean.jobs) {
        verification.lean.jobs = *settings.jobs;
    }
    if (settings.runs && !given("--verify-runs")) {
        verification.runs.count = *settings.runs;
    }
    if (settings.run_seed && !given("--verify-run-seed")) {
        verification.runs.seed = *settings.run_seed;
    }
}

// build/ may contain pinned toolchains or another tool's files. Remove only
// Yugo-owned outputs and configured verification directories inside it.
int clean_command(const Project& project, Diagnostics& diagnostics, std::ostream& out) {
    const auto& manifest = project.manifest;
    auto build = (manifest.root / "build").lexically_normal();
    std::vector<std::filesystem::path> owned{build / ".yugo", build / "ffi", build / "proof"};
    if (!manifest.build.script) {
        owned.insert(owned.end(), {build / "debug", build / "release"});
    }
    const auto& verify = manifest.verify;
    for (const auto* setting :
         {&verify.cache, &verify.emit_lean, &verify.emit_proof, &verify.proof_cache}) {
        if (!*setting) {
            continue;
        }
        auto path = (manifest.root / **setting).lexically_normal();
        auto relative = path.lexically_relative(build);
        if (!relative.empty() && relative != "." && *relative.begin() != "..") {
            owned.push_back(path);
        }
    }
    std::error_code ec;
    std::string unread;
    if (auto text = read_file(build / ".yugo/published.json", unread)) {
        auto parsed = json::parse(*text, {1 << 20, 4}).value;
        for (const auto& item :
             parsed && parsed->is_array() ? parsed->items() : std::vector<json::Value>{}) {
            if (!item.is_string()) {
                continue;
            }
            std::filesystem::path link(item.string());
            auto inside = link.lexically_relative(build);
            if (inside.empty() || *inside.begin() == ".." ||
                !std::filesystem::is_symlink(link, ec)) {
                continue;
            }
            std::filesystem::remove(link, ec);
            for (auto parent = link.parent_path(); parent != build && parent.has_relative_path();
                 parent = parent.parent_path()) {
                if (!std::filesystem::is_empty(parent, ec) || ec ||
                    !std::filesystem::remove(parent, ec)) {
                    break;
                }
            }
        }
    }
    ec.clear();
    for (const auto& path : owned) {
        remove_tree(path, ec);
        if (ec) {
            diagnostics.error("E0002", {}, "cannot remove " + path.string() + ": " + ec.message());
            return 1;
        }
    }
    std::vector<std::string> kept;
    for (std::filesystem::directory_iterator it(build, ec), end; !ec && it != end;
         it.increment(ec)) {
        kept.push_back(it->path().filename().string());
    }
    if (kept.empty()) {
        std::filesystem::remove(build, ec);
        return 0;
    }
    std::sort(kept.begin(), kept.end());
    out << "kept in build/, not written by yugoc:";
    for (size_t i = 0; i < kept.size() && i < 8; ++i) {
        out << ' ' << kept[i];
    }
    if (kept.size() > 8) {
        out << " and " << kept.size() - 8 << " more";
    }
    out << '\n';
    return 0;
}
int metadata_command(const Project& project, const Command& command, std::ostream& out) {
    const auto& manifest = project.manifest;
    auto relative = [&](const std::filesystem::path& path) {
        return path.lexically_relative(manifest.root).generic_string();
    };
    auto source_of = [](const project::Dependency& dependency) {
        switch (dependency.kind) {
        case project::SourceKind::Git:
            return dependency.git;
        case project::SourceKind::Path:
            return dependency.path;
        case project::SourceKind::Archive:
            return dependency.url;
        }
        return std::string{};
    };
    auto kind_of = [](project::SourceKind kind) {
        return kind == project::SourceKind::Git    ? "git"
               : kind == project::SourceKind::Path ? "path"
                                                   : "archive";
    };
    if (command.format == "json") {
        auto document = json::Value::object();
        document.set("schemaVersion", 1);
        auto package = json::Value::object();
        package.set("name", manifest.name);
        package.set("version", manifest.version.text());
        package.set("kind",
                    manifest.kind == project::PackageKind::Library ? "library" : "executable");
        package.set("root", manifest.root.string());
        package.set("manifest", manifest.path.string());
        document.set("package", std::move(package));
        auto modules = json::Value::array();
        for (const auto& module : project.sources.modules) {
            auto entry = json::Value::object();
            entry.set("name", module.name.empty() ? manifest.name : module.name);
            entry.set("root", module.name.empty());
            auto files = json::Value::array(), tests = json::Value::array();
            for (const auto& file : module.files) {
                files.push(relative(file));
            }
            for (const auto& file : module.test_files) {
                tests.push(relative(file));
            }
            entry.set("files", std::move(files));
            entry.set("testFiles", std::move(tests));
            modules.push(std::move(entry));
        }
        document.set("modules", std::move(modules));
        auto integration = json::Value::array();
        for (const auto& file : project.sources.integration_tests) {
            integration.push(relative(file));
        }
        document.set("integrationTests", std::move(integration));
        auto dependencies = json::Value::array();
        for (const auto& dependency : manifest.dependencies) {
            auto entry = json::Value::object();
            entry.set("alias", dependency.alias);
            entry.set("kind", kind_of(dependency.kind));
            entry.set("source", source_of(dependency));
            entry.set("dev", dependency.dev);
            entry.set("build", dependency.build);
            if (dependency.version) {
                entry.set("version", dependency.version->text());
            }
            if (!dependency.rev.empty()) {
                entry.set("rev", dependency.rev);
            }
            dependencies.push(std::move(entry));
        }
        document.set("dependencies", std::move(dependencies));
        auto native_sources = json::Value::object();
        for (const auto& [name, path] : project.source_paths) {
            native_sources.set(name, path.string());
        }
        document.set("sourceDependencies", native_sources);
        if (manifest.build.script) {
            document.set("buildScript", *manifest.build.script);
        }
        auto packages = json::Value::array();
        for (const auto& node : project.graph.packages) {
            auto entry = json::Value::object();
            entry.set("name", node.name);
            entry.set("version", node.version.text());
            entry.set("key", node.key);
            entry.set("root", node.root.string());
            auto edges = json::Value::object();
            for (const auto& [alias, target] : node.dependencies) {
                edges.set(alias, project.graph.packages[target].key);
            }
            entry.set("dependencies", std::move(edges));
            packages.push(std::move(entry));
        }
        document.set("packages", std::move(packages));
        out << document.dump() << "\n";
        return 0;
    }
    toml::Writer writer;
    writer.integer("schema-version", 1);
    writer.header({"package"});
    writer.string("name", manifest.name);
    writer.string("version", manifest.version.text());
    writer.string("kind",
                  manifest.kind == project::PackageKind::Library ? "library" : "executable");
    writer.string("root", manifest.root.string());
    writer.string("manifest", manifest.path.string());
    for (const auto& module : project.sources.modules) {
        writer.array_header({"module"});
        writer.string("name", module.name.empty() ? manifest.name : module.name);
        writer.boolean("root", module.name.empty());
        std::vector<std::string> files, tests;
        for (const auto& file : module.files) {
            files.push_back(relative(file));
        }
        for (const auto& file : module.test_files) {
            tests.push_back(relative(file));
        }
        writer.strings("files", files);
        writer.strings("test-files", tests);
    }
    for (const auto& dependency : manifest.dependencies) {
        writer.array_header({"dependency"});
        writer.string("alias", dependency.alias);
        writer.string("kind", kind_of(dependency.kind));
        writer.string("source", source_of(dependency));
        writer.boolean("dev", dependency.dev);
        if (dependency.version) {
            writer.string("version", dependency.version->text());
        }
        if (!dependency.rev.empty()) {
            writer.string("rev", dependency.rev);
        }
    }
    for (const auto& node : project.graph.packages) {
        writer.array_header({"package"});
        writer.string("name", node.name);
        writer.string("version", node.version.text());
        writer.string("key", node.key);
        writer.string("root", node.root.string());
        std::vector<std::pair<std::string, std::string>> edges;
        for (const auto& [alias, target] : node.dependencies) {
            edges.emplace_back(alias, project.graph.packages[target].key);
        }
        writer.inline_strings("dependencies", edges);
    }
    if (!project.sources.integration_tests.empty()) {
        writer.header({"integration-tests"});
        std::vector<std::string> files;
        for (const auto& file : project.sources.integration_tests) {
            files.push_back(relative(file));
        }
        writer.strings("files", files);
    }
    out << writer.text();
    return 0;
}

int compile_package(project::PackageGraph graph, Options options,
                    project::ModuleResolver::Build build, std::ostream& out, std::ostream& err,
                    const std::string& executable, const Prelude& prelude) {
    if (options.build_cache.empty() && !graph.packages.empty()) {
        options.build_cache = graph.packages[0].root / "build" / ".yugo" / "cache";
    }
    Sources ffi_sources = prelude.sources;
    Diagnostics ffi_diagnostics;
    project::FfiOptions ffi;
    ffi.target = options.compile.target;
    ffi.generator = options.bindgen;
    ffi.clang = options.clang;
    ffi.compiler = executable;
    ffi.native = options.action == Action::Executable || options.action == Action::Run ||
                 options.action == Action::Object ||
                 (options.compile.test && options.tests.mode == TestMode::Native);
    ffi.optimization =
        options.optimization.value_or(options.compile.profile == Profile::Release ? 2 : 0);
    if (ffi.target.is_wasm() && std::ranges::any_of(graph.packages, [](const auto& package) {
            return !package.ffi.empty();
        })) {
        ffi_diagnostics.error("E0842", {},
                              "wasm32 does not support [ffi] native libraries; "
                              "declare host imports with @extern(\"C\")");
        return fail(ffi_diagnostics, ffi_sources, options.json, err);
    }
    auto artifacts = project::prepare_ffi(graph, ffi, ffi_sources, ffi_diagnostics);
    if (!artifacts) {
        return fail(ffi_diagnostics, ffi_sources, options.json, err);
    }
    options.objects.insert(options.objects.end(), artifacts->objects.begin(),
                           artifacts->objects.end());
    auto observed_prelude = prelude;
    observed_prelude.explain_diagnostics = [&](Compilation& c) {
        project::explain_patched_sources(graph, prelude.sources, c);
    };
    observed_prelude.observe = [&](Compilation& compilation) {
        for (size_t p = 1; p < graph.packages.size(); ++p) {
            if (!graph.packages[p].ffi.empty()) {
                compilation.observed_authority[uint32_t(p + 2)].unsafe = true;
            }
        }
        return !prelude.observe || prelude.observe(compilation);
    };
    project::ModuleResolver resolver(graph, build, [&executable](std::string_view name) {
        return discover_module(name, {}, executable);
    });
    auto root = resolver.root_files();
    if (!root.error.empty()) {
        Diagnostics diagnostics;
        Sources sources;
        diagnostics.error("E0002", {}, root.error);
        return fail(diagnostics, sources, options.json, err);
    }
    resolver.configure(options.compile);
    options.compile.root_origin = std::move(root.origin);
    auto status = execute(options, std::move(root.files), out, err, executable, &observed_prelude);
    if (status == 0 && prelude.progress) {
        prelude.progress->finish();
    }
    return status;
}

}

bool read_lock(const Project& project, Sources& sources, Diagnostics& diagnostics,
               std::optional<project::Lock>& lock, std::string& written) {
    auto path = project.manifest.root / "yugo.lock";
    std::error_code ec;
    if (!std::filesystem::exists(path, ec)) {
        return true;
    }
    std::string error;
    auto text = read_file(path, error, 16 << 20);
    if (!text) {
        diagnostics.error("E0002", {}, error);
        return false;
    }
    written = *text;
    auto file = sources.add(path.string(), std::move(*text));
    lock = project::parse_lock(sources, file, diagnostics);
    return lock.has_value();
}

std::unique_ptr<project::PackageIndex> package_index(const Project& project, const Command& command,
                                                     const std::optional<project::Lock>& lock,
                                                     bool vendored, Diagnostics& diagnostics) {
    auto vendor = project.manifest.root / "vendor";
    std::error_code ec;
    if (vendored && std::filesystem::exists(vendor / "yugo-vendor.toml", ec)) {
        std::string error;
        auto packages = project::read_vendor_manifest(vendor, error);
        if (!packages) {
            diagnostics.error("E0532", {}, error + "; run yugoc vendor");
            return nullptr;
        }
        if (!lock) {
            diagnostics.error("E0532", {}, "vendor/ needs yugo.lock; run yugoc vendor");
            return nullptr;
        }
        return project::vendor_index(vendor, *lock, std::move(*packages));
    }
    auto cache = user_cache_directory(process_environment);
    if (!cache) {
        return nullptr;
    }
    project::CacheOptions settings;
    settings.directory = *cache;
    settings.offline = command.offline;
    settings.git = process_environment("YUGO_GIT").value_or("git");
    settings.curl = process_environment("YUGO_CURL").value_or("curl");
    settings.gzip = process_environment("YUGO_GZIP").value_or("gzip");
    return project::cache_index(settings, diagnostics);
}

bool resolve(Project& project, const Command& command, Sources& sources, Diagnostics& diagnostics,
             const ResolveSettings& settings) {
    FileLock build_lock;
    if (project.manifest.build.script || !project.manifest.source_dependencies.empty() ||
        std::any_of(project.manifest.dependencies.begin(), project.manifest.dependencies.end(),
                    [](const auto& d) { return !d.patches.empty(); })) {
        std::error_code ec;
        auto directory = project.manifest.root / "build/.yugo";
        std::filesystem::create_directories(directory, ec);
        std::string error;
        if (ec || !build_lock.acquire(directory / "package.lock", 30000, error)) {
            diagnostics.error("E0562", {}, ec ? ec.message() : error);
            return false;
        }
    }
    auto lock_path = project.manifest.root / "yugo.lock";
    std::optional<project::Lock> existing;
    std::string written;
    if (!project.worker_overrides.empty()) {
        existing = std::move(project.lock);
    } else if (!read_lock(project, sources, diagnostics, existing, written)) {
        return false;
    }
    auto errors = diagnostics.error_count();
    auto index = package_index(project, command, existing, settings.vendored, diagnostics);
    if (diagnostics.error_count() != errors) {
        return false;
    }
    project::ResolveOptions options;
    options.locked = command.locked;
    options.ignore_lock = settings.ignore_lock;
    options.prerelease = settings.prerelease;
    options.index = index.get();
    auto resolution = project::resolve_packages(project.manifest, project.sources, existing,
                                                options, sources, diagnostics);
    diagnostics.publish_warnings();
    if (!resolution) {
        return false;
    }
    project.graph = std::move(resolution->graph);
    project.lock = std::move(resolution->lock);
    // Worker invocations only need the Yugo graph. The parent prepared native inputs.
    if (!command.name.empty() && !prepare_build_sources(project, command, sources, diagnostics)) {
        return false;
    }
    auto text = project.lock->text();
    if (command.locked && (!existing || existing->text() != text)) {
        std::set<std::string> before, after;
        if (existing) {
            for (const auto& package : existing->packages) {
                before.insert(package.id);
            }
        }
        for (const auto& package : project.lock->packages) {
            after.insert(package.id);
        }
        std::vector<std::string> notes;
        for (const auto& id : after) {
            if (!before.contains(id) && notes.size() < 8) {
                notes.push_back("would add " + id);
            }
        }
        for (const auto& id : before) {
            if (!after.contains(id) && notes.size() < 8) {
                notes.push_back("would remove " + id);
            }
        }
        if (!existing) {
            notes.insert(notes.begin(), "there is no yugo.lock yet");
        } else if (notes.empty()) {
            notes.push_back("the dependency requirements in yugo.toml changed");
        }
        notes.push_back("run the command without --locked to update yugo.lock");
        diagnostics.emit({Severity::Error,
                          "E0531",
                          "yugo.lock is out of date, and --locked forbids changing it",
                          {},
                          {},
                          std::move(notes),
                          {}});
        return false;
    }
    if (command.dry_run || command.name == "patch" || !project.local.replacements.empty()) {
        return true;
    }
    if (settings.new_manifest) {
        std::string error;
        if (!write_file_atomic(project.manifest.path, *settings.new_manifest, error)) {
            diagnostics.error("E0002", {}, error);
            return false;
        }
    }
    if (!command.locked && text != written) {
        std::string error;
        if (!write_file_atomic(lock_path, text, error)) {
            diagnostics.error("E0002", {}, error);
            return false;
        }
    }
    return true;
}

bool record_authority(Project& project, bool locked, Compilation& c) {
    if (!project.lock) {
        return true;
    }
    const bool local = !project.local.replacements.empty();
    auto describe = [](const std::vector<std::string>& effects, bool unsafe) {
        std::string text = "effects = [";
        for (size_t i = 0; i < effects.size(); ++i) {
            text += (i ? ", \"" : "\"") + effects[i] + "\"";
        }
        return text + "], unsafe = " + (unsafe ? "true" : "false");
    };
    bool changed = false, failed = false;
    std::vector<std::pair<uint32_t, ObservedAuthority>> observed(c.observed_authority.begin(),
                                                                 c.observed_authority.end());
    std::sort(observed.begin(), observed.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    for (const auto& [scope, seen] : observed) {
        auto index = scope - 2;
        if (scope < 3 || index >= project.graph.packages.size()) {
            continue;
        }
        const auto& node = project.graph.packages[index];
        auto recorded = std::find_if(
            project.lock->packages.begin(), project.lock->packages.end(),
            [&](const project::LockedPackage& package) { return package.id == node.lock_id; });
        if (recorded == project.lock->packages.end()) {
            continue;
        }
        std::vector<std::string> effects;
        for (uint32_t bit = 0; bit < std::size(authority_effects); ++bit) {
            if (seen.effects & (1u << bit)) {
                effects.emplace_back(authority_effects[bit]);
            }
        }
        if (recorded->effects && *recorded->effects == effects && recorded->unsafe == seen.unsafe) {
            continue;
        }
        if (recorded->effects) {
            c.diagnostics.emit(
                {locked ? Severity::Error : Severity::Warning,
                 locked ? "E0533" : "W0504",
                 "'" + node.name + "' " + node.version.text() +
                     " now uses different authority than yugo.lock records",
                 {},
                 {},
                 {"recorded: " + describe(*recorded->effects, recorded->unsafe),
                  "observed: " + describe(effects, seen.unsafe),
                  locked  ? "run the command without --locked to record it"
                  : local ? "local replacements leave yugo.lock unchanged"
                          : "yugo.lock now records it; review the package before committing"},
                 {}});
            if (locked) {
                failed = true;
                continue;
            }
        } else if (locked) {
            continue; // Nothing recorded yet to compare with, and the lock must not change.
        }
        recorded->effects = std::move(effects);
        recorded->unsafe = seen.unsafe;
        changed = true;
    }
    if (changed && !local) {
        std::string error;
        if (!write_file_atomic(project.manifest.root / "yugo.lock", project.lock->text(), error)) {
            c.diagnostics.error("E0002", {}, error);
            return false;
        }
    }
    return !failed;
}

namespace {
int package_command(Command& command, std::ostream& out, std::ostream& err,
                    const std::string& executable, BuildProgress* progress) {
    Diagnostics diagnostics(command.options.compile.max_errors);
    Sources sources;
    bool json = command.options.json;
    std::error_code ec;
    std::filesystem::path manifest_path;
    if (!command.manifest_path.empty()) {
        manifest_path = std::filesystem::absolute(command.manifest_path, ec);
    } else {
        auto home = process_environment("HOME").value_or("");
        auto found = project::find_manifest(std::filesystem::current_path(ec), home);
        if (!found) {
            diagnostics.emit({Severity::Error,
                              "E0520",
                              "no yugo.toml in " + std::filesystem::current_path(ec).string() +
                                  " or any parent directory",
                              {},
                              {},
                              {"create a project with `yugoc init`, or compile files directly "
                               "with `yugoc FILE.yugo`"},
                              {}});
            return fail(diagnostics, sources, json, err);
        }
        manifest_path = *found;
    }
    auto manifest =
        project::read_manifest(manifest_path, project::ManifestRole::Root, sources, diagnostics);
    diagnostics.publish_warnings();
    if (!manifest) {
        return fail(diagnostics, sources, json, err);
    }
    Project project{std::move(*manifest), {}, {}};
    if (accepts_replacements(command.name)) {
        auto local = project::read_local_settings(project.manifest.root, sources, diagnostics,
                                                  !command.no_local_replacements);
        if (!local) {
            return fail(diagnostics, sources, json, err);
        }
        for (const auto& [name, replacement] : command.replacements) {
            local->replacements.insert_or_assign(name, replacement);
        }
        if (command.locked && !local->replacements.empty()) {
            diagnostics.emit({Severity::Error,
                              "E0531",
                              "local dependency replacements conflict with --locked or --frozen",
                              local->replacements.begin()->second.span,
                              {},
                              {"omit --replace and use --no-local-replacements to build from "
                               "yugo.lock, or use --offline for local development"},
                              {}});
            return fail(diagnostics, sources, json, err);
        }
        if (!project::apply_local_replacements(project.manifest, local->replacements,
                                               diagnostics)) {
            return fail(diagnostics, sources, json, err);
        }
        project.local = std::move(*local);
    }
    std::string error;
    SourceSpan layout_problem;
    auto listed =
        project::list_sources(project.manifest.root, error, !project.manifest.build.script,
                              project.manifest.layout, &layout_problem);
    if (!listed && project.manifest.build.script && !project.manifest.layout.recursive) {
        listed = project::PackageSources{{project::ModuleFiles{}}, {}};
    }
    if (!listed) {
        diagnostics.error("E0521", layout_problem, error);
        return fail(diagnostics, sources, json, err);
    }
    project.sources = std::move(*listed);
    if (command.name == "update") {
        return update_command(project, command, sources, diagnostics, out, err);
    }
    if (command.name == "add") {
        return add_command(project, command, sources, diagnostics, out, err);
    }
    if (command.name == "vendor") {
        return vendor_command(project, command, sources, diagnostics, out, err);
    }
    if (command.name != "clean" && !resolve(project, command, sources, diagnostics)) {
        return fail(diagnostics, sources, json, err);
    }
    if (command.name == "patch") {
        return patch_command(project, command, sources, diagnostics, out, err);
    }
    if (command.name == "fetch") {
        return fetch_command(project, command, sources, diagnostics, out, err);
    }
    if (command.name == "metadata") {
        render(diagnostics, sources, json, err);
        return metadata_command(project, command, out);
    }
    if (command.name == "clean") {
        if (clean_command(project, diagnostics, out) != 0) {
            return fail(diagnostics, sources, json, err);
        }
        render(diagnostics, sources, json, err);
        return 0;
    }
    // The manifest's settings, then the command line again so that flags win.
    if (project.manifest.build.script &&
        (command.name == "build" || command.name == "run" || command.name == "test" ||
         command.name == "install" || command.name == "package")) {
        if (command.options.windows_gui) {
            diagnostics.error("E0001", {},
                              "use .windows_gui() on the executable in build.yugo "
                              "instead of --windows-gui on a scripted project");
            return fail(diagnostics, sources, json, err);
        }
        if (command.name == "run" && command.positional.size() > 1) {
            diagnostics.error("E0001", {},
                              "yugoc run takes one target, not '" + command.positional[1] +
                                  "'; pass program arguments after --");
            return fail(diagnostics, sources, json, err);
        }
        auto& selected = command.name == "test" ? command.build_suites : command.build_targets;
        selected.insert(selected.end(), command.positional.begin(), command.positional.end());
        return scripted_command(project, command, sources, diagnostics, out, err, executable,
                                progress);
    }
    if ((command.name == "build" || command.name == "run") && !command.positional.empty()) {
        diagnostics.error(
            "E0001", {},
            "unexpected argument '" + command.positional.front() + "' for yugoc " + command.name +
                (command.name == "run" ? "; pass program arguments after --"
                                       : "; target names need a [build] script in yugo.toml"));
        return fail(diagnostics, sources, json, err);
    }
    if (command.name == "install" || command.name == "package" || command.build_plan ||
        !command.build_targets.empty() || !command.build_preset.empty() ||
        !command.build_options.empty() || !command.build_suites.empty() ||
        !command.build_excludes.empty()) {
        diagnostics.error("E0560", {}, "this command needs a [build] script in yugo.toml");
        return fail(diagnostics, sources, json, err);
    }
    Options options;
    options.test_list = command.build_list;
    options.tests.jobs = command.options.tests.jobs;
    apply_settings(project.manifest, options);
    for (size_t i = 0; i < command.flags.size(); ++i) {
        parse_flag(command.flags, i, options, diagnostics);
    }
    if (command.release) {
        options.compile.profile = Profile::Release;
    }
    options.program_arguments = command.options.program_arguments;
    apply_profile(project.manifest, options);
    if (auto problem = resolve_target(options.compile.target); !problem.empty()) {
        diagnostics.error("E0300", {}, problem);
        return fail(diagnostics, sources, json, err);
    }
    if (!apply_deployment_target(options.compile.target, process_environment, diagnostics)) {
        return fail(diagnostics, sources, json, err);
    }
    bool image = options.compile.target.environment == Environment::BareMetal &&
                 !options.linker_script.empty();
    bool library_build =
        command.name == "build" && project.manifest.kind == project::PackageKind::Library;
    if (!options.compile.target.has_runtime() && command.name != "check" &&
        command.name != "verify" && command.name != "proof" && !library_build &&
        !(command.name == "build" && (image || options.compile.target.is_wasm())) &&
        !(command.name == "run" && image && !options.runner.empty())) {
        diagnostics.error(
            "E0842", {},
            options.compile.target.is_wasm()
                ? "Use yugoc build and instantiate the .wasm module in a WebAssembly host"
                : no_runtime_problem(options.compile.target,
                                     "link, run or test a program; use yugoc check, or give a "
                                     "bare-metal image a [build] linker-script (and a [run] runner "
                                     "to run it)"));
        return fail(diagnostics, sources, json, err);
    }
    Prelude prelude{diagnostics, sources};
    prelude.observe = [&](Compilation& c) { return record_authority(project, command.locked, c); };
    prelude.progress = progress;
    prelude.build_name = project.manifest.name;
    bool library = project.manifest.kind == project::PackageKind::Library;
    auto profile = options.compile.profile == Profile::Release ? "release" : "debug";
    auto output = project.manifest.root / "build" / profile / project.manifest.name;
    if (options.compile.target.os == OperatingSystem::Windows && !library) {
        output += ".exe";
    } else if (options.compile.target.is_wasm() && !library) {
        output += ".wasm";
    }
    if (command.name == "proof") {
        options.action = Action::Proof;
        options.proof_action = command.positional[0];
        options.proof_text = command.proof_text;
        auto& proof_options = options.proof_project;
        proof_options.root = std::filesystem::absolute(project.manifest.root);
        proof_options.output_directory = proof_options.root / "build" / "proof";
        proof_options.roots =
            command.proof_roots.empty() ? project.manifest.proof.roots : command.proof_roots;
        proof_options.tools = options.verification;
        proof_options.fresh = command.proof_fresh;
        proof_options.claims = command.proof_claims;
        auto backend = command.proof_backend.empty() ? "lean" : command.proof_backend;
        for (auto selected : {proof::Backend::Lean, proof::Backend::Hol4}) {
            if (backend != "all" && backend != proof::backend_name(selected)) {
                continue;
            }
            auto found = std::find_if(project.manifest.proof.projects.begin(),
                                      project.manifest.proof.projects.end(),
                                      [&](const auto& p) { return p.backend == selected; });
            ProofProject p =
                found == project.manifest.proof.projects.end()
                    ? ProofProject{selected,
                                   std::filesystem::path("proofs") / proof::backend_name(selected),
                                   {}}
                    : *found;
            p.directory = proof_options.root / p.directory;
            proof_options.projects.push_back(std::move(p));
        }
        options.validation_cache = false;
        options.compile.validation.reset();
        options.compile.body_scope = BodyScope::All;
        return compile_package(project.graph, options, project::ModuleResolver::Build::Normal, out,
                               err, executable, prelude);
    }
    if (command.name == "verify") {
        apply_verify(project.manifest, command.flags, options);
        options.action = Action::Verify;
        return compile_package(project.graph, options, project::ModuleResolver::Build::Normal, out,
                               err, executable, prelude);
    }
    if (command.name == "check" || (command.name == "build" && library)) {
        options.action = Action::Check;
        return compile_package(project.graph, options, project::ModuleResolver::Build::Normal, out,
                               err, executable, prelude);
    }
    if (command.name == "build" || command.name == "run") {
        if (library && command.name == "run") {
            diagnostics.emit({Severity::Error,
                              "E0521",
                              "'" + project.manifest.name + "' is a library; it has nothing to run",
                              project.manifest.name_span,
                              {},
                              {"set kind = \"executable\" and add a main function to run it, or "
                               "run its tests with `yugoc test`"},
                              {}});
            return fail(diagnostics, sources, json, err);
        }
        if (options.action == Action::Interpret) {
            options.system = options.system == "deny" ? "host" : options.system;
            return compile_package(project.graph, options, project::ModuleResolver::Build::Normal,
                                   out, err, executable, prelude);
        }
        if (command.name == "run" && options.runner.empty() &&
            !check_native_execution(options.compile.target, diagnostics, false)) {
            return fail(diagnostics, sources, json, err);
        }
        std::filesystem::create_directories(output.parent_path(), ec);
        if (ec) {
            diagnostics.error("E0002", {},
                              "cannot create " + output.parent_path().string() + ": " +
                                  ec.message());
            return fail(diagnostics, sources, json, err);
        }
        options.output = output.string();
        options.fingerprint = output.string() + ".fingerprint";
        options.action = command.name == "run" ? Action::Run : Action::Executable;
        options.attached = command.name == "run";
        return compile_package(project.graph, options, project::ModuleResolver::Build::Normal, out,
                               err, executable, prelude);
    }
    bool native = options.action != Action::Interpret;
    if (project.manifest.test.mode == std::optional<std::string>("interpret") &&
        command.options.action != Action::Interpret) {
        native = false;
    }
    if (native && !options.test_list &&
        !check_native_execution(options.compile.target, diagnostics, true)) {
        return fail(diagnostics, sources, json, err);
    }
    options.action = native ? Action::Executable : Action::Interpret;
    options.test = true;
    options.compile.test = true;
    options.tests.filters = command.positional;
    options.tests.fail_on_leaks = options.leaks == "fail";
    options.tests.mode = native ? TestMode::Native : TestMode::Interpreter;
    options.tests.program = project.manifest.name;
    int status = compile_package(project.graph, options, project::ModuleResolver::Build::UnitTests,
                                 out, err, executable, prelude);
    if (!project.sources.integration_tests.empty()) {
        Diagnostics none;
        Sources no_sources;
        Prelude empty{none, no_sources};
        options.tests.program = "tests";
        status = std::max(status, compile_package(project.graph, options,
                                                  project::ModuleResolver::Build::IntegrationTests,
                                                  out, err, executable, empty));
    }
    return status;
}
}

static int compile_build_target(std::span<const std::string> arguments, std::ostream& out,
                                std::ostream& err, const std::string& executable) {
    Diagnostics diagnostics;
    Sources sources;
    if (arguments.size() < 3) {
        diagnostics.error("E0560", {}, "build compiler worker needs a manifest and sources");
        return fail(diagnostics, sources, false, err);
    }
    auto manifest = project::read_manifest(arguments[1], project::ManifestRole::BuildWorker,
                                           sources, diagnostics);
    if (!manifest) {
        bool json =
            std::find(arguments.begin(), arguments.end(), "--diagnostics=json") != arguments.end();
        return fail(diagnostics, sources, json, err);
    }
    Options options;
    apply_settings(*manifest, options);
    bool script = false;
    std::optional<std::string_view> overrides;
    std::string authority_output, source_package, ffi_receipt;
    for (size_t i = 2; i < arguments.size(); ++i) {
        if (arguments[i] == "--build-script") {
            script = true;
        } else if (arguments[i] == "--build-overrides" && i + 1 < arguments.size()) {
            overrides = arguments[++i];
        } else if (arguments[i] == "--build-source-package" && i + 1 < arguments.size()) {
            source_package = arguments[++i];
        } else if (arguments[i] == "--build-ffi-receipt" && i + 1 < arguments.size()) {
            ffi_receipt = arguments[++i];
        } else if (arguments[i] == "--build-authority" && i + 1 < arguments.size()) {
            authority_output = arguments[++i];
        } else if (parse_flag(arguments, i, options, diagnostics)) {
        } else if (arguments[i].starts_with('-')) {
            diagnostics.error("E0001", {}, "unknown build compiler flag '" + arguments[i] + "'");
        } else {
            options.inputs.push_back(arguments[i]);
        }
    }
    if (script) {
        options.compile.target = TargetInfo{};
        options.objects.clear();
        options.runner.clear();
        options.linker_script.clear();
    }
    apply_profile(*manifest, options);
    if (auto error = resolve_target(options.compile.target); !error.empty()) {
        diagnostics.error("E0300", {}, error);
    }
    apply_deployment_target(options.compile.target, process_environment, diagnostics);
    if (diagnostics.has_errors()) {
        return fail(diagnostics, sources, options.json, err);
    }
    Project project{std::move(*manifest), {}, {}};
    if (overrides && !load_build_overrides(project, *overrides, sources, diagnostics)) {
        return fail(diagnostics, sources, options.json, err);
    }
    std::string error;
    // Targets name their entry files, so src/ may hold only module directories. A package
    // without src/ (build tooling only) has no modules; any other listing failure is an error,
    // not a package that silently lost its modules.
    SourceSpan layout_problem;
    auto listed = project::list_sources(project.manifest.root, error, false,
                                        project.manifest.layout, &layout_problem);
    std::error_code missing;
    if (!listed && (project.manifest.layout.recursive ||
                    std::filesystem::is_directory(project.manifest.root / "src", missing))) {
        diagnostics.error("E0521", layout_problem, error);
        return fail(diagnostics, sources, options.json, err);
    }
    project.sources =
        std::move(listed).value_or(project::PackageSources{{project::ModuleFiles{}}, {}});
    Command command;
    command.locked = command.offline = true;
    if (!resolve(project, command, sources, diagnostics)) {
        return fail(diagnostics, sources, options.json, err);
    }
    // Before a build dependency takes the root slot: the cache stays in this project.
    options.build_cache = project.manifest.root / "build" / ".yugo" / "cache";
    if (!source_package.empty()) {
        auto edge = std::find_if(project.graph.packages.front().build_dependencies.begin(),
                                 project.graph.packages.front().build_dependencies.end(),
                                 [&](const auto& item) { return item.first == source_package; });
        if (edge == project.graph.packages.front().build_dependencies.end()) {
            diagnostics.error("E0565", {}, "unknown build source package");
            return fail(diagnostics, sources, options.json, err);
        }
        project.graph.packages.front() = project.graph.packages[edge->second];
    }
    if (!ffi_receipt.empty()) {
        project::FfiOptions settings;
        settings.target = options.compile.target;
        settings.generator = options.bindgen;
        settings.clang = options.clang;
        settings.compiler = executable;
        settings.native = true;
        settings.optimization = options.optimization.value_or(0);
        auto artifacts = project::prepare_ffi(project.graph, settings, sources, diagnostics);
        if (!artifacts) {
            return fail(diagnostics, sources, options.json, err);
        }
        auto receipt = json::Value::object();
        std::vector<std::filesystem::path> paths = artifacts->metadata;
        for (const auto& object : artifacts->objects) {
            if (!object.starts_with('-') && std::filesystem::exists(object)) {
                paths.emplace_back(object);
            }
        }
        for (const auto& node : project.graph.packages) {
            for (const auto& module : node.sources.modules) {
                if (std::any_of(node.ffi.begin(), node.ffi.end(),
                                [&](const auto& unit) { return unit.name == module.name; })) {
                    paths.insert(paths.end(), module.files.begin(), module.files.end());
                }
            }
        }
        for (const auto& path : paths) {
            auto hash = build::content_hash(path, error);
            if (!hash) {
                diagnostics.error("E0562", {}, error);
                return fail(diagnostics, sources, options.json, err);
            }
            receipt.set(path.string(), *hash);
        }
        if (!write_file(ffi_receipt, receipt.dump(), error)) {
            diagnostics.error("E0562", {}, error);
            return fail(diagnostics, sources, options.json, err);
        }
        render(diagnostics, sources, options.json, err);
        return 0;
    }
    auto& root = project.graph.packages.front();
    // Only explicitly selected files belong to a scripted target. Diagnose a
    // glob crossing module boundaries before replacing the entry module.
    std::optional<size_t> selected_owner;
    if (!script && root.sources.recursive()) {
        std::error_code ec;
        auto base = std::filesystem::weakly_canonical(root.root / "src", ec);
        std::string first;
        for (const auto& input : options.inputs) {
            auto file = std::filesystem::weakly_canonical(input, ec);
            auto relative = file.lexically_relative(base);
            auto owner = ec ? std::nullopt : root.sources.owner(root.root / "src" / relative);
            if (!owner) {
                continue;
            }
            if (selected_owner && *selected_owner != *owner) {
                auto name = [&](size_t index) {
                    return index ? root.sources.modules[index].name : root.name;
                };
                diagnostics.emit(
                    {Severity::Error,
                     "E0560",
                     "target mixes source modules '" + name(*selected_owner) + "' and '" +
                         name(*owner) + "'",
                     project.manifest.layout.span,
                     {},
                     {first, input, "select files from one module and import the other"},
                     {}});
                return fail(diagnostics, sources, options.json, err);
            }
            if (!selected_owner) {
                first = input;
                selected_owner = owner;
            }
        }
    }
    // A program whose entry files are not the package's root module (an app beside a
    // library's src/*.yugo) is the module Main, as a flag-style program is, and imports the
    // root module by the package's name.
    if (!script && !root.sources.modules.front().files.empty()) {
        const auto& library = root.sources.modules.front();
        auto canonical = [](const std::filesystem::path& path) {
            std::error_code ec;
            auto resolved = std::filesystem::weakly_canonical(path, ec);
            return ec ? path : resolved;
        };
        bool separate =
            root.sources.recursive()
                ? selected_owner != 0
                : std::none_of(
                      options.inputs.begin(), options.inputs.end(), [&](const std::string& input) {
                          return std::any_of(library.files.begin(), library.files.end(),
                                             [&](const auto& file) {
                                                 return canonical(file) == canonical(input);
                                             });
                      });
        if (separate) {
            auto named = library;
            named.name = root.name;
            root.sources.modules.push_back(std::move(named));
            root.name = "Main";
        }
    }
    root.sources.modules.front().files.clear();
    root.sources.modules.front().test_files.clear();
    // Named one by one: the root module has no directory whose listing matters.
    root.sources.modules.front().directory.clear();
    root.sources.modules.front().members.clear();
    root.sources.modules.front().directories.clear();
    for (const auto& input : options.inputs) {
        root.sources.modules.front().files.emplace_back(input);
    }
    if (script) {
        if (source_package.empty()) {
            root.dependencies = root.build_dependencies;
        }
        root.dev_dependencies.clear();
        root.ffi.clear();
    }
    // Search roots are package-local; sharing them would expose private dependency modules.
    std::vector<std::pair<std::filesystem::path, std::string>> searched;
    for (const auto& directory : options.module_roots) {
        searched.emplace_back(directory, std::string());
    }
    for (const auto& alias : options.module_aliases) {
        if (alias.name == project.manifest.name ||
            std::any_of(
                root.sources.modules.begin(), root.sources.modules.end(), [&](const auto& known) {
                    return known.name == alias.name || known.name.starts_with(alias.name + ".");
                })) {
            diagnostics.error("E0560", {},
                              "-I " + alias.name + "=" + alias.directory.string() +
                                  " names a module package '" + project.manifest.name +
                                  "' already has");
        }
        searched.emplace_back(alias.directory, alias.name);
    }
    for (const auto& [directory, alias] : searched) {
        root.sources.locations.push_back({directory, true});
        auto location = static_cast<uint32_t>(root.sources.locations.size() - 1);
        struct Pending {
            std::filesystem::path path;
            std::string name;
            size_t depth = 1;
        };
        std::vector<Pending> pending{{directory, alias, alias.empty() ? size_t(0) : size_t(1)}};
        std::map<std::string, std::filesystem::path> file_modules;
        std::error_code ec;
        size_t count = 0;
        for (size_t next = 0; next < pending.size() && !ec; ++next) {
            auto current = pending[next];
            project::ModuleFiles module;
            module.name = current.name;
            module.directory = current.path;
            module.location = location;
            std::vector<std::filesystem::path> children;
            for (std::filesystem::directory_iterator it(current.path, ec), end; !ec && it != end;
                 it.increment(ec)) {
                if (++count > 16384) {
                    diagnostics.error("E0560", {}, "module search root exceeds 16384 entries");
                    ec = std::make_error_code(std::errc::file_too_large);
                    break;
                }
                auto path = it->path();
                if (it->is_directory(ec)) {
                    auto part = path.filename().string();
                    if (current.depth < 8 && project::valid_package_name(part) &&
                        (current.depth || !project::reserved_package_name(part))) {
                        children.push_back(path);
                    }
                } else if (path.extension() == ".yugo" && it->is_regular_file(ec)) {
                    if (current.depth) {
                        module.files.push_back(path);
                    } else if (auto stem = path.stem().string();
                               project::valid_package_name(stem) &&
                               !project::reserved_package_name(stem)) {
                        file_modules.emplace(stem, path);
                    }
                }
            }
            std::sort(children.begin(), children.end());
            for (const auto& child : children) {
                auto part = child.filename().string();
                pending.push_back(
                    {child, current.depth ? current.name + "." + part : part, current.depth + 1});
            }
            if (module.files.empty()) {
                if (current.depth) {
                    root.sources.groups.push_back({current.path.string(), {}});
                }
                continue;
            }
            if (current.depth == 1 && file_modules.erase(current.name)) {
                diagnostics.error("E0560", {},
                                  "both a file and directory define module '" + current.name +
                                      "' in " + directory.string());
                continue;
            }
            std::sort(module.files.begin(), module.files.end());
            for (const auto& file : module.files) {
                module.members.push_back(file.filename().string());
            }
            if (std::none_of(root.sources.modules.begin(), root.sources.modules.end(),
                             [&](const auto& known) { return known.name == module.name; })) {
                root.sources.modules.push_back(std::move(module));
            }
        }
        for (auto& [name, path] : file_modules) {
            if (std::none_of(root.sources.modules.begin(), root.sources.modules.end(),
                             [&](const auto& known) { return known.name == name; })) {
                project::ModuleFiles module;
                module.name = name;
                module.files.push_back(path);
                module.location = location;
                root.sources.modules.push_back(std::move(module));
            }
        }
        if (ec && ec != std::errc::file_too_large) {
            diagnostics.error("E0560", {}, "cannot list module root: " + ec.message());
        }
    }
    if (!options.compile.module_name.empty() && options.compile.module_name != "Main") {
        root.name = options.compile.module_name;
    }
    project::assign_keys(project.graph);
    if (diagnostics.has_errors()) {
        return fail(diagnostics, sources, options.json, err);
    }
    options.compile.test = options.test;
    if (options.test) {
        options.tests.mode =
            options.action == Action::Interpret ? TestMode::Interpreter : TestMode::Native;
        options.tests.fail_on_leaks = options.leaks == "fail";
        if (!options.output.empty()) {
            diagnostics.error("E0561", {},
                              "@test sources belong in a test suite, not an executable target");
        }
        if (options.tests.mode == TestMode::Native && !options.test_list) {
            check_native_execution(options.compile.target, diagnostics, true);
        }
        if (diagnostics.has_errors()) {
            return fail(diagnostics, sources, options.json, err);
        }
    }
    Prelude prelude{diagnostics, sources};
    prelude.observe = [&](Compilation& compilation) {
        auto authority = json::Value::array();
        for (const auto& [scope, observed] : compilation.observed_authority) {
            if (scope < 3 || scope - 2 >= project.graph.packages.size()) {
                continue;
            }
            auto entry = json::Value::object();
            entry.set("id", project.graph.packages[scope - 2].lock_id);
            entry.set("effects", observed.effects);
            entry.set("unsafe", observed.unsafe);
            authority.push(std::move(entry));
        }
        if (!authority_output.empty() && !write_file(authority_output, authority.dump(), error)) {
            compilation.diagnostics.error("E0562", {}, error);
            return false;
        }
        return true;
    };
    return compile_package(project.graph, options, project::ModuleResolver::Build::Normal, out, err,
                           executable, prelude);
}

bool project_command(std::string_view word) {
    return std::find(std::begin(command_words), std::end(command_words), word) !=
           std::end(command_words);
}

int run_project_command(std::span<const std::string> arguments, std::ostream& out,
                        std::ostream& err, const std::string& executable, bool cli) {
    if (!arguments.empty() && arguments[0] == "__build-compile") {
        return compile_build_target(arguments, out, err, executable);
    }
    auto separator = std::find(arguments.begin(), arguments.end(), "--");
    if (std::find(arguments.begin(), separator, "--help") != separator) {
        out << driver_help();
        return 0;
    }
    Command command;
    Diagnostics diagnostics;
    Sources sources;
    if (!parse_command(arguments, command, diagnostics)) {
        return fail(diagnostics, sources, command.options.json, err);
    }
    if (command.name == "init") {
        return init_command(command, out, err);
    }
    if (command.name == "new") {
        return new_command(command, out, err);
    }
    auto mode = command.progress;
    if (command.name != "build" || command.build_plan || command.build_list ||
        command.options.json || command.options.interface_json || command.format == "json") {
        mode = ProgressMode::Off;
    }
    BuildProgress progress(err, mode, cli, command.options.report_llvm_passes);
    return package_command(command, out, err, executable, progress.enabled() ? &progress : nullptr);
}
}
