#include "../project/patches.h"
#include "yugo/json.h"
#include "yugo/lsp.h"
#include "yugo/project.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <map>
#include <mutex>

namespace yugo::lsp {
namespace {
using StandardLoader = std::function<ModuleLoadResult(std::string_view)>;
struct ProjectState {
    project::PackageGraph graph;
    std::unique_ptr<project::ModuleResolver> resolver;
    std::vector<std::filesystem::path> inputs;
    std::string input_stamp;
    std::map<std::filesystem::path, std::filesystem::file_time_type> source_times;
    std::map<std::filesystem::path, std::string> patched_checkouts;
    std::map<std::string, std::map<uint32_t, ForeignSourceLocation>> origins;
};
auto source_time(const std::filesystem::path& path) {
    std::error_code ec;
    return std::filesystem::last_write_time(path, ec);
}
bool sources_current(const ProjectState& state) {
    return std::all_of(state.source_times.begin(), state.source_times.end(),
                       [](const auto& entry) { return source_time(entry.first) == entry.second; });
}
std::string input_stamp(const std::vector<std::filesystem::path>& dependencies) {
    std::string result;
    for (const auto& path : dependencies) {
        std::string error;
        auto text = read_file(path, error, 128 * 1024 * 1024);
        result += text ? sha256_hex(*text) : "-";
        result += ';';
    }
    return result;
}
// The resolver exposes a derived tree. Invalidate it on edits, additions or
// removals in the original checkout, even if the manifest is unchanged.
bool checkouts_current(const ProjectState& state) {
    for (const auto& [root, base] : state.patched_checkouts) {
        std::string error;
        project::TreeFiles files;
        if (!project::inspect_checkout(root, false, {}, &files, error) ||
            project::hash_tree_files(files, error) != base) {
            return false;
        }
    }
    return true;
}

std::string stamp_of(const std::filesystem::path& root, const std::optional<std::string>& text) {
    std::string stamp = text ? yugo::sha256_hex(*text) : "";
    auto add = [&](const std::filesystem::path& path) {
        std::error_code ec;
        auto time = std::filesystem::last_write_time(path, ec);
        stamp += ec ? std::string("-")
                    : std::to_string(static_cast<long long>(time.time_since_epoch().count()));
        stamp += ';';
    };
    for (auto name :
         {"yugo.toml", "yugo.local.toml", "yugo.lock", "vendor/yugo-vendor.toml", "src", "tests"}) {
        add(root / name);
    }
    std::error_code ec;
    for (std::filesystem::directory_iterator it(root / "src", ec), end; !ec && it != end;
         it.increment(ec)) {
        if (it->is_directory(ec)) {
            add(it->path());
        }
    }
    for (auto name : {"YUGO_BINDGEN", "YUGO_CLANG", "CPATH", "C_INCLUDE_PATH", "SDKROOT",
                      "MACOSX_DEPLOYMENT_TARGET"}) {
        stamp += process_environment(name).value_or("") + ';';
    }
    return stamp;
}
ProjectSetup prepare_project(const std::filesystem::path& root, bool tests,
                             const std::optional<std::string>& text, const StandardLoader& standard,
                             const std::string& compiler) {
    ProjectSetup setup;
    auto problem = [&](std::string code, std::string message) {
        setup.code = std::move(code);
        setup.error = std::move(message);
        return setup;
    };
    Sources sources;
    Diagnostics diagnostics(20);
    auto manifest_path = root / "yugo.toml";
    std::string error;
    auto manifest_text = text ? text : read_file(manifest_path, error, 1 << 20);
    if (!manifest_text) {
        return problem("L0103", "cannot read yugo.toml: " + error);
    }
    auto file = sources.add(manifest_path.string(), *manifest_text);
    auto manifest = project::parse_manifest(sources, file, manifest_path,
                                            project::ManifestRole::Root, diagnostics);
    if (!manifest) {
        return problem("L0103", "yugo.toml has errors; open it to see them");
    }
    auto local = project::read_local_settings(root, sources, diagnostics);
    if (!local || !project::apply_local_replacements(*manifest, local->replacements, diagnostics)) {
        return problem("L0103", diagnostics.render_text(sources));
    }
    auto listed = project::list_sources(root, error, !manifest->build.script, manifest->layout);
    if (!listed) {
        return problem("L0103", error);
    }
    std::optional<project::Lock> lock;
    std::error_code ec;
    if (std::filesystem::exists(root / "yugo.lock", ec)) {
        auto lock_text = read_file(root / "yugo.lock", error, 16 << 20);
        auto lock_file = sources.add((root / "yugo.lock").string(), lock_text.value_or(""));
        lock = lock_text ? project::parse_lock(sources, lock_file, diagnostics) : std::nullopt;
        if (!lock) {
            return problem("L0103", "yugo.lock is malformed; open it to see why");
        }
    }
    std::unique_ptr<project::PackageIndex> index;
    auto vendor = root / "vendor";
    if (std::filesystem::exists(vendor / "yugo-vendor.toml", ec) && lock) {
        if (auto packages = project::read_vendor_manifest(vendor, error)) {
            index = project::vendor_index(vendor, *lock, std::move(*packages));
        }
    } else if (auto cache = user_cache_directory(process_environment)) {
        project::CacheOptions options;
        options.directory = *cache;
        options.offline = true;
        options.git = process_environment("YUGO_GIT").value_or("git");
        index = project::cache_index(options, diagnostics);
    }
    project::ResolveOptions options;
    options.index = index.get();
    auto errors = diagnostics.error_count();
    auto resolution =
        project::resolve_packages(*manifest, *listed, lock, options, sources, diagnostics);
    if (!resolution) {
        for (size_t i = 0; i < diagnostics.all().size(); ++i) {
            const auto& first = diagnostics.all()[i];
            if (first.severity != Severity::Error || i < errors) {
                continue;
            }
            if (first.code == "E0554" || first.code == "E0540" || first.code == "E0532") {
                return problem("L0102",
                               "this project's dependencies are not fetched: " + first.message);
            }
            return problem("L0103", first.code + ": " + first.message);
        }
        return problem("L0103", "the project's dependencies cannot be resolved");
    }
    auto state = std::make_shared<ProjectState>();
    state->graph = std::move(resolution->graph);
    project::FfiOptions ffi;
    ffi.compiler = compiler;
    ffi.target.triple = manifest->build.target.value_or(host_target_triple());
    ffi.target.link_libc = manifest->build.link_libc;
    if (auto error = resolve_target(ffi.target); !error.empty()) {
        return problem("L0103", error);
    }
    if (manifest->build.target ||
        std::any_of(state->graph.packages.begin(), state->graph.packages.end(),
                    [](const auto& package) { return !package.ffi.empty(); })) {
        setup.target = ffi.target;
    }
    auto artifacts = project::prepare_ffi(state->graph, ffi, sources, diagnostics);
    if (!artifacts) {
        return problem("L0103", diagnostics.render_text(sources));
    }
    for (const auto& metadata : artifacts->metadata) {
        auto contents = read_file(metadata, error, 32 * 1024 * 1024);
        auto parsed =
            contents ? json::parse(*contents, {32 * 1024 * 1024, 64}).value : std::nullopt;
        if (auto mappings = parsed ? parsed->find("sourceMap") : nullptr) {
            for (const auto& mapping : mappings->items()) {
                auto file = mapping.string_field("file");
                auto line = mapping.integer_field("line"), column = mapping.integer_field("column");
                auto generated = mapping.integer_field("generatedLine");
                if (file && line && column && generated && *line > 0 && *column > 0 &&
                    *generated > 0) {
                    state->origins[(metadata.parent_path() / "bindings.yugo").string()]
                                  [*generated] = {std::string(*file), uint32_t(*line),
                                                  uint32_t(*column)};
                }
            }
        }
        auto dependencies = parsed ? parsed->find("dependencies") : nullptr;
        if (dependencies) {
            for (const auto& dependency : dependencies->items()) {
                if (auto path = dependency.string_field("path")) {
                    state->inputs.emplace_back(*path);
                }
            }
        }
    }
    state->inputs.push_back(root / "yugo.local.toml");
    for (const auto& package : state->graph.packages) {
        state->inputs.push_back(package.root / "yugo.toml");
        if (!package.sources.recursive()) {
            continue;
        }
        for (const auto& module : package.sources.modules) {
            for (const auto& listing : module.directories) {
                setup.source_directories.emplace_back(listing.path);
                state->source_times.emplace(listing.path, source_time(listing.path));
            }
        }
    }
    for (const auto& dependency : manifest->dependencies) {
        for (const auto& patch : dependency.patches) {
            state->inputs.push_back(root / patch.path);
        }
    }
    if (manifest->build.runtime_profile) {
        setup.runtime_profile_file = (root / *manifest->build.runtime_profile).string();
        state->inputs.push_back(setup.runtime_profile_file);
    }
    setup.dependencies = state->inputs;
    for (const auto& package : state->graph.packages) {
        if (package.upstream.empty() || !package.identity.starts_with("path:")) {
            continue;
        }
        project::TreeFiles files;
        if (!project::inspect_checkout(package.upstream, false, {}, &files, error)) {
            return problem("L0103", error);
        }
        state->patched_checkouts.emplace(package.upstream,
                                         resolution->lock.patches.at(package.lock_id).base);
        for (const auto& file : files) {
            setup.dependencies.push_back(file.second);
        }
    }
    setup.disabled_warnings = manifest->build.disabled_warnings;
    setup.enabled_warnings = manifest->build.enabled_warnings;
    setup.source_origin = [state](std::string_view file,
                                  uint32_t line) -> std::optional<ForeignSourceLocation> {
        auto mappings = state->origins.find(std::string(file));
        if (mappings == state->origins.end()) {
            return {};
        }
        auto origin = mappings->second.upper_bound(line);
        if (origin == mappings->second.begin()) {
            return {};
        }
        return std::prev(origin)->second;
    };
    state->input_stamp = input_stamp(state->inputs);
    state->resolver = std::make_unique<project::ModuleResolver>(
        state->graph,
        tests ? project::ModuleResolver::Build::IntegrationTests
              : project::ModuleResolver::Build::UnitTests,
        standard);
    auto* resolver = state->resolver.get();
    setup.module_name = resolver->root_name();
    setup.root_scope = resolver->root_scope();
    CompileOptions resource_options;
    resolver->configure(resource_options);
    setup.load_resource = std::move(resource_options.load_resource);
    setup.resolve = [resolver](ScopeId scope, std::string_view name, bool test_file) {
        return resolver->resolve(scope, name, test_file);
    };
    setup.load = [resolver](std::string_view key) { return resolver->load(key); };
    const auto& package = state->graph.packages.front();
    if (package.sources.recursive()) {
        auto& imports = setup.project_modules.emplace();
        if (tests) {
            imports.names.push_back(package.name);
        } else {
            for (const auto& module : package.sources.modules) {
                if (!module.name.empty()) {
                    imports.names.push_back(module.name);
                }
            }
            setup.source_owner =
                [state](const std::filesystem::path& file) -> std::optional<std::string> {
                const auto& root = state->graph.packages.front();
                if (auto owner = root.sources.owner(file)) {
                    return *owner ? root.sources.modules[*owner].name : root.key;
                }
                return {};
            };
        }
        for (const auto& edge : package.dependencies) {
            imports.names.push_back(edge.first);
        }
        for (const auto& edge : package.dev_dependencies) {
            (tests ? imports.names : imports.test_only).push_back(edge.first);
        }
    }
    setup.root = resolver->root_files();
    // Cached root inputs carry text. Imported files are read afresh by load().
    if (package.sources.recursive()) {
        for (const auto& file : setup.root.files) {
            state->source_times.emplace(file.name, source_time(file.name));
        }
    }
    setup.state = state;
    return setup;
}
}

ProjectLocator project_locator(StandardLoader standard, std::string compiler) {
    struct Memo {
        std::mutex mutex;
        std::map<std::pair<std::string, bool>, std::pair<std::string, ProjectSetup>> setups;
    };
    auto memo = std::make_shared<Memo>();
    ProjectLocator locator;
    auto cache = user_cache_directory(process_environment);
    locator.identify = [cache](const std::filesystem::path& file) -> std::optional<ProjectFile> {
        using Role = ProjectFile::Role;
        auto name = file.filename();
        if (name == "yugo.toml" || name == "yugo.lock") {
            return ProjectFile{Role::Manifest, file.parent_path()};
        }
        if (cache) {
            auto relative = file.lexically_relative(*cache / "v1");
            if (!relative.empty() && *relative.begin() != "..") {
                return ProjectFile{Role::Dependency, *cache};
            }
        }
        auto home = process_environment("HOME").value_or("");
        auto manifest = project::find_manifest(file.parent_path(), home);
        if (!manifest) {
            return std::nullopt;
        }
        auto root = manifest->parent_path();
        std::error_code ec;
        if (root.filename() == "tree" && root.parent_path().parent_path().filename() == "patched" &&
            root.parent_path().parent_path().parent_path().filename() == ".yugo") {
            return ProjectFile{Role::Dependency, root};
        }
        if (root.parent_path().filename() == "vendor" &&
            std::filesystem::exists(root.parent_path() / "yugo-vendor.toml", ec)) {
            return ProjectFile{Role::Dependency, root};
        }
        auto relative = file.lexically_relative(root);
        auto first = relative.begin();
        if (first == relative.end()) {
            return std::nullopt;
        }
        if (*first == "src") {
            return ProjectFile{Role::Source, root};
        }
        if (*first == "tests" && std::distance(relative.begin(), relative.end()) == 2) {
            return ProjectFile{Role::Tests, root};
        }
        return std::nullopt;
    };
    locator.prepare = [memo, standard, compiler](const std::filesystem::path& root, bool tests,
                                                 const std::optional<std::string>& text) {
        auto stamp = stamp_of(root, text);
        std::lock_guard lock(memo->mutex);
        auto key = std::make_pair(root.string(), tests);
        auto found = memo->setups.find(key);
        if (found != memo->setups.end() && found->second.first == stamp) {
            auto state = std::static_pointer_cast<ProjectState>(found->second.second.state);
            if (state && state->input_stamp == input_stamp(state->inputs) &&
                sources_current(*state) && checkouts_current(*state)) {
                return found->second.second;
            }
        }
        auto setup = prepare_project(root, tests, text, standard, compiler);
        memo->setups[key] = {stamp, setup};
        return setup;
    };
    locator.check = [](const std::filesystem::path& path, const std::string& text, Sources& sources,
                       Diagnostics& diagnostics) {
        auto file = sources.add(path.string(), text);
        if (path.filename() == "yugo.lock") {
            project::parse_lock(sources, file, diagnostics);
        } else {
            project::parse_manifest(sources, file, path, project::ManifestRole::Root, diagnostics);
        }
    };
    return locator;
}
}
