#include "internal.h"
#include "yugo/target.h"

#include <algorithm>

namespace yugo::lsp {
WarningOptions warning_options(const Settings& settings, const std::vector<std::string>& disabled,
                               const std::vector<std::string>& enabled) {
    WarningOptions warnings;
    warnings.disabled = disabled;
    warnings.requested = enabled;
    for (const auto& code : settings.enabled_warnings) {
        std::erase(warnings.disabled, code);
        if (warning_opt_in(code)) {
            warnings.requested.push_back(code);
        }
    }
    return warnings;
}
void apply_settings(Settings& settings, const json::Value& value, const std::filesystem::path& root,
                    std::vector<std::string>& problems) {
    if (!value.is_object()) {
        return;
    }
    auto directories = [&](const char* key, std::string_view what,
                           std::vector<std::filesystem::path>& into) {
        const auto* paths = value.find(key);
        if (!paths) {
            return;
        }
        if (!paths->is_array()) {
            problems.push_back("yugo." + std::string(key) + " must be an array of directory names");
            return;
        }
        std::vector<std::filesystem::path> resolved;
        for (const auto& item : paths->items()) {
            if (!item.is_string() || item.string().empty()) {
                problems.push_back("yugo." + std::string(key) +
                                   " entries must be non-empty strings");
                continue;
            }
            auto alias = std::string_view(key) == "modulePaths" ? parse_module_alias(item.string())
                                                                : std::nullopt;
            std::filesystem::path path(alias ? alias->directory.string() : item.string());
            if (path.is_relative() && !root.empty()) {
                path = root / path;
            }
            std::error_code ec;
            if (!std::filesystem::is_directory(path, ec)) {
                problems.push_back(std::string(what) + " '" + path.string() +
                                   "' is not a directory");
            }
            resolved.push_back(
                alias ? std::filesystem::path(alias->name + "=" + path.lexically_normal().string())
                      : path.lexically_normal());
        }
        into = std::move(resolved);
    };
    directories("modulePaths", "module path", settings.module_paths);
    directories("packageRoots", "package root", settings.package_roots);
    if (const auto* limit = value.find("maxErrors")) {
        auto number = limit->integer();
        if (!number || *number < 1 || *number > 1000) {
            problems.push_back("yugo.maxErrors must be an integer from 1 to 1000");
        } else {
            settings.max_errors = static_cast<size_t>(*number);
        }
    }
    if (const auto* delay = value.find("diagnosticsDelay")) {
        auto number = delay->integer();
        if (!number || *number < 0 || *number > 10000) {
            problems.push_back("yugo.diagnosticsDelay must be milliseconds from 0 to 10000");
        } else {
            settings.diagnostics_delay = static_cast<unsigned>(*number);
        }
    }
    if (const auto* check = value.find("check")) {
        if (check->is_string() && check->string() == "full") {
            settings.depth = CheckDepth::Full;
        } else if (check->is_string() && check->string() == "types") {
            settings.depth = CheckDepth::Types;
        } else {
            problems.push_back("yugo.check must be \"full\" or \"types\"");
        }
    }
    if (const auto* names = value.find("enabledWarnings")) {
        std::vector<std::string> codes;
        bool valid = names->is_array();
        if (valid) {
            for (const auto& item : names->items()) {
                auto code = item.is_string() ? warning_code(item.string()) : std::string_view{};
                valid = valid && !code.empty();
                codes.emplace_back(code);
            }
        }
        if (valid) {
            settings.enabled_warnings = std::move(codes);
        } else {
            problems.push_back("yugo.enabledWarnings must be an array of warning names: " +
                               warning_name_list());
        }
    }
    if (const auto* lens = value.find("codeLens")) {
        if (!lens->is_bool()) {
            problems.push_back("yugo.codeLens must be true or false");
        } else {
            settings.code_lens = lens->boolean();
        }
    }
    if (const auto* base = value.find("docsBase")) {
        if (!base->is_string()) {
            problems.push_back("yugo.docsBase must be a string");
        } else {
            settings.docs_base = base->string();
        }
    }
}

std::string_view unit_kind_name(UnitKey::Kind kind) {
    switch (kind) {
    case UnitKey::Kind::Program:
        return "program";
    case UnitKey::Kind::Module:
        return "module";
    case UnitKey::Kind::Project:
        return "project";
    case UnitKey::Kind::ProjectTests:
        return "projectTests";
    case UnitKey::Kind::Manifest:
        return "manifest";
    case UnitKey::Kind::Dependency:
        return "dependency";
    case UnitKey::Kind::Ignored:
        return "ignored";
    }
    return "program";
}

UnitKey unit_of(const Document& document, const std::vector<std::filesystem::path>& roots,
                const ServerOptions& options) {
    if (document.path && options.projects.identify) {
        if (auto project = options.projects.identify(*document.path)) {
            switch (project->role) {
            case ProjectFile::Role::Source:
                return {UnitKey::Kind::Project, project->root.string()};
            case ProjectFile::Role::Tests:
                return {UnitKey::Kind::ProjectTests, project->root.string()};
            case ProjectFile::Role::Manifest:
                return {UnitKey::Kind::Manifest, document.name};
            case ProjectFile::Role::Dependency:
                return {UnitKey::Kind::Dependency, document.name};
            }
        }
    }
    if (document.path && document.path->extension() != ".yugo") {
        return {UnitKey::Kind::Ignored, document.name};
    }
    const auto& modules = options.modules;
    if (document.path && modules.module_of_file) {
        if (auto name = modules.module_of_file(*document.path, roots)) {
            return {UnitKey::Kind::Module, *name};
        }
    }
    return {UnitKey::Kind::Program, document.name};
}

namespace {
std::shared_ptr<Analysis> single(const BuildInput& input, const Document& document,
                                 std::optional<Diagnostic> notice,
                                 const ProjectLocator* check = nullptr) {
    auto analysis = std::make_shared<Analysis>();
    analysis->unit = input.unit;
    analysis->generation = input.generation;
    auto compilation = std::make_unique<Compilation>(input.settings.max_errors);
    auto& c = *compilation;
    if (check && check->check && document.path) {
        check->check(*document.path, document.text, c.sources, c.diagnostics);
    }
    auto file = c.sources.find(document.name);
    if (!file) {
        file = c.sources.add(document.name, document.text);
    }
    c.source_modules.push_back({"Main", {file}, {}});
    while (c.file_scopes.size() <= c.sources.size()) {
        c.file_scopes.push_back({SourceModuleId{1}, {}});
    }
    if (notice) {
        notice->span = {file, 0, 0};
        c.diagnostics.emit(std::move(*notice));
    }
    c.diagnostics.publish_warnings();
    analysis->snapshot = std::make_unique<ide::Snapshot>(std::move(compilation));
    analysis->roots = {file};
    analysis->versions[document.uri] = document.version;
    analysis->loaded = {document.name};
    return analysis;
}
std::shared_ptr<Analysis> inactive(const BuildInput& input, const Document& document,
                                   const TargetInfo& target) {
    auto analysis = std::make_shared<Analysis>();
    analysis->unit = input.unit;
    analysis->generation = input.generation;
    auto compilation = std::make_unique<Compilation>(input.settings.max_errors);
    auto& c = *compilation;
    auto file = c.sources.add(document.name, document.text);
    c.source_modules.push_back({"Main", {file}, {}});
    c.file_scopes.push_back({SourceModuleId{1}, {}});
    c.diagnostics.emit(
        {Severity::Note,
         "L0101",
         "this file is inactive: its name selects another target than " + target.triple,
         {file, 0, 0},
         {},
         {},
         {}});
    analysis->snapshot = std::make_unique<ide::Snapshot>(std::move(compilation));
    analysis->roots = {file};
    analysis->versions[document.uri] = document.version;
    analysis->loaded = {document.name};
    return analysis;
}
}

std::shared_ptr<Analysis> failed_unit(const BuildInput& input, std::string message) {
    auto analysis = std::make_shared<Analysis>();
    analysis->unit = input.unit;
    analysis->generation = input.generation;
    auto compilation = std::make_unique<Compilation>(input.settings.max_errors);
    auto& c = *compilation;
    c.source_modules.push_back({input.unit.name, {}, {}});
    for (const auto& [uri, document] : input.documents) {
        if (document.unit != input.unit) {
            continue;
        }
        auto file = c.sources.add(document.name, document.text);
        c.source_modules[1].files.push_back(file);
        c.file_scopes.push_back({SourceModuleId{1}, {}});
        analysis->roots.push_back(file);
        analysis->versions[uri] = document.version;
        analysis->loaded.insert(document.name);
    }
    c.diagnostics.error("L0007", {}, "internal error while analyzing this file: " + message);
    analysis->snapshot = std::make_unique<ide::Snapshot>(std::move(compilation));
    return analysis;
}

namespace {
std::shared_ptr<Analysis> build_project(const BuildInput& input, const ServerOptions& server,
                                        const std::atomic<bool>& cancel) {
    auto start = Clock::now();
    std::filesystem::path root = input.unit.name;
    bool tests = input.unit.kind == UnitKey::Kind::ProjectTests;
    std::map<std::string, const Document*> by_name;
    std::optional<std::string> manifest_text;
    for (const auto& [uri, document] : input.documents) {
        by_name[document.name] = &document;
        if (document.path && *document.path == root / "yugo.toml") {
            manifest_text = document.text;
        }
    }
    auto setup = server.projects.prepare(root, tests, manifest_text);
    if (!setup.error.empty()) {
        auto analysis = failed_unit(input, setup.error);
        auto compilation = std::make_unique<Compilation>(input.settings.max_errors);
        auto& c = *compilation;
        c.source_modules.push_back({input.unit.name, {}, {}});
        for (auto file : analysis->roots) {
            const auto& source = analysis->compilation().sources.file(file);
            auto added = c.sources.add(source.name, source.text);
            c.source_modules[1].files.push_back(added);
            c.file_scopes.push_back({SourceModuleId{1}, {}});
        }
        std::vector<std::string> notes;
        if (setup.code == "L0102") {
            notes.push_back("run `yugoc fetch` in " + root.string() + " to fetch them");
        }
        c.diagnostics.emit({Severity::Error, setup.code, setup.error, {}, {}, notes, {}});
        auto roots = c.source_modules[1].files;
        analysis->snapshot = std::make_unique<ide::Snapshot>(std::move(compilation));
        analysis->roots = roots;
        analysis->loaded.insert((root / "yugo.toml").string());
        analysis->loaded.insert((root / "yugo.local.toml").string());
        return analysis;
    }
    auto substitute = [&](ModuleLoadResult result, std::optional<std::filesystem::path> directory,
                          std::string_view key) {
        std::set<std::string> present;
        for (auto& file : result.files) {
            if (auto found = by_name.find(file.name); found != by_name.end()) {
                file.text = found->second->text;
            }
            present.insert(file.name);
        }
        for (const auto& [name, document] : by_name) {
            if (!directory || document->unit != input.unit || !document->path ||
                document->path->extension() != ".yugo" || present.contains(name)) {
                continue;
            }
            if (setup.source_owner ? setup.source_owner(*document->path) == key
                                   : document->path->parent_path() == *directory) {
                result.files.push_back({name, document->text});
            }
        }
        std::sort(result.files.begin(), result.files.end(),
                  [](const SourceInput& a, const SourceInput& b) { return a.name < b.name; });
        return result;
    };
    CompileOptions options;
    options.recovery = Recovery::Continue;
    options.body_scope = BodyScope::Reachable;
    options.max_errors = input.settings.max_errors;
    options.depth = input.settings.depth;
    options.warnings =
        warning_options(input.settings, setup.disabled_warnings, setup.enabled_warnings);
    options.cancel = &cancel;
    options.test = true;
    options.module_name = setup.module_name;
    options.runtime_profile_file = setup.runtime_profile_file;
    if (setup.target) {
        options.target = *setup.target;
    }
    options.root_scope = setup.root_scope;
    options.load_resource = setup.load_resource;
    options.resolve_module = setup.resolve;
    auto load = setup.load;
    options.load_module = [load, substitute, tests, root](std::string_view key) {
        bool internal = !tests && !standard_module_name(key) &&
                        key.find_first_of("@/~") == std::string_view::npos;
        return substitute(load(key),
                          internal ? std::optional(root / "src" / std::string(key)) : std::nullopt,
                          key);
    };
    auto inputs =
        substitute(std::move(setup.root), tests ? root / "tests" : root / "src", setup.module_name)
            .files;
    auto analysis = std::make_shared<Analysis>();
    analysis->unit = input.unit;
    analysis->generation = input.generation;
    analysis->keepalive = setup.state;
    analysis->project_modules = std::move(setup.project_modules);
    for (const auto& directory : setup.source_directories) {
        analysis->loaded.insert(directory.string());
    }
    analysis->source_origin = setup.source_origin;
    for (const auto& dependency : setup.dependencies) {
        analysis->loaded.insert(dependency.string());
    }
    auto compilation = compile(std::move(inputs), std::move(options));
    if (compilation->cancelled) {
        return nullptr;
    }
    analysis->snapshot = std::make_unique<ide::Snapshot>(std::move(compilation));
    const auto& c = analysis->compilation();
    for (const auto& path : resource_dependencies(c)) {
        analysis->loaded.insert(path);
    }
    for (size_t module = 1; module < c.source_modules.size(); ++module) {
        if (c.source_modules[module].root_package) {
            const auto& files = c.source_modules[module].files;
            analysis->roots.insert(analysis->roots.end(), files.begin(), files.end());
        }
    }
    for (auto file : analysis->roots) {
        if (auto found = by_name.find(c.sources.file(file).name); found != by_name.end()) {
            analysis->versions[found->second->uri] = found->second->version;
        }
    }
    for (uint32_t file = 1; file <= c.sources.size(); ++file) {
        analysis->loaded.insert(c.sources.file(FileId{file}).name);
    }
    analysis->loaded.insert((root / "yugo.toml").string());
    analysis->milliseconds =
        std::chrono::duration<double, std::milli>(Clock::now() - start).count();
    return analysis;
}
}

std::shared_ptr<Analysis> build_unit(const BuildInput& input, const ServerOptions& server,
                                     const std::atomic<bool>& cancel) {
    if (input.unit.project()) {
        return build_project(input, server, cancel);
    }
    if (input.unit.kind == UnitKey::Kind::Ignored) {
        for (const auto& [uri, document] : input.documents) {
            if (document.name == input.unit.name) {
                return single(input, document, std::nullopt);
            }
        }
        return nullptr;
    }
    if (input.unit.kind == UnitKey::Kind::Manifest ||
        input.unit.kind == UnitKey::Kind::Dependency) {
        for (const auto& [uri, document] : input.documents) {
            if (document.name != input.unit.name) {
                continue;
            }
            if (input.unit.kind == UnitKey::Kind::Manifest) {
                return single(input, document, std::nullopt, &server.projects);
            }
            return single(input, document,
                          Diagnostic{Severity::Note,
                                     "L0104",
                                     "this file belongs to a fetched package: it is read-only "
                                     "here and analyzed as part of the projects that use it",
                                     {},
                                     {},
                                     {},
                                     {}});
        }
        return nullptr;
    }
    const auto& modules = server.modules;
    auto start = Clock::now();
    std::map<std::string, const Document*> by_name;
    std::map<std::string, std::string> module_of;
    for (const auto& [uri, document] : input.documents) {
        by_name[document.name] = &document;
        if (document.path && modules.module_of_file) {
            if (auto name = modules.module_of_file(*document.path, input.roots)) {
                module_of[document.name] = *name;
            }
        }
    }
    auto load = [&](std::string_view name) {
        ModuleLoadResult result;
        if (modules.load) {
            result = modules.load(name, input.roots);
        } else {
            result.error = "no module locator was configured";
        }
        std::set<std::string> present;
        for (auto& file : result.files) {
            if (auto found = by_name.find(file.name); found != by_name.end()) {
                file.text = found->second->text;
            }
            present.insert(file.name);
        }
        bool empty = result.files.empty();
        for (const auto& [source, module] : module_of) {
            if (module == name && !present.contains(source)) {
                result.files.push_back({source, by_name.at(source)->text});
            }
        }
        if (empty && !result.files.empty()) {
            result.error.clear();
        }
        std::sort(result.files.begin(), result.files.end(),
                  [](const SourceInput& a, const SourceInput& b) { return a.name < b.name; });
        return result;
    };
    CompileOptions options;
    options.recovery = Recovery::Continue;
    options.body_scope = BodyScope::Reachable;
    options.max_errors = input.settings.max_errors;
    options.depth = input.settings.depth;
    options.warnings = warning_options(input.settings);
    options.load_module = load;
    auto package_roots = server.package_roots;
    package_roots.insert(package_roots.end(), input.settings.package_roots.begin(),
                         input.settings.package_roots.end());
    options.load_resource = filesystem_resources({}, std::move(package_roots));
    options.cancel = &cancel;
    std::vector<SourceInput> inputs;
    if (input.unit.kind == UnitKey::Kind::Program) {
        auto found = by_name.find(input.unit.name);
        if (found == by_name.end()) {
            return nullptr;
        }
        TargetInfo target;
        if (resolve_target(target).empty() && !source_matches_target(found->first, target)) {
            return inactive(input, *found->second, target);
        }
        inputs.push_back({found->first, found->second->text});
    } else {
        options.module_name = input.unit.name;
        auto files = load(input.unit.name);
        inputs = std::move(files.files);
    }
    auto analysis = std::make_shared<Analysis>();
    analysis->unit = input.unit;
    analysis->generation = input.generation;
    auto compilation = compile(std::move(inputs), std::move(options));
    if (compilation->cancelled) {
        return nullptr;
    }
    analysis->snapshot = std::make_unique<ide::Snapshot>(std::move(compilation));
    const auto& c = analysis->compilation();
    for (const auto& path : resource_dependencies(c)) {
        analysis->loaded.insert(path);
    }
    if (c.source_modules.size() > 1) {
        analysis->roots = c.source_modules[1].files;
    }
    for (auto file : analysis->roots) {
        if (auto found = by_name.find(c.sources.file(file).name); found != by_name.end()) {
            analysis->versions[found->second->uri] = found->second->version;
        }
    }
    for (uint32_t file = 1; file <= c.sources.size(); ++file) {
        analysis->loaded.insert(c.sources.file(FileId{file}).name);
    }
    analysis->milliseconds =
        std::chrono::duration<double, std::milli>(Clock::now() - start).count();
    return analysis;
}
}
