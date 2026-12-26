#include "../resources_internal.h"
#include "yugo/executable.h"
#include "yugo/json.h"
#include "yugo/project.h"
#include "yugo/rewrite.h"

#include <algorithm>
#include <iostream>
#include <set>

namespace {
using namespace yugo;
namespace fs = std::filesystem;
constexpr std::string_view usage =
    "Usage: yugo-rewrite --rules FILE [--json] (SOURCE... | --package DIR [--dependency NAME])\n"
    "Preview syntax and type-aware rewrites without modifying sources. Dependency lookup is "
    "offline.\n";

FileId load(const fs::path& path, size_t limit, Sources& sources, Diagnostics& diagnostics) {
    std::string error;
    if (!fs::is_regular_file(path)) {
        diagnostics.error("E0002", {}, "expected a regular file at " + path.string());
        return {};
    }
    if (auto text = read_file(path, error, limit)) {
        return sources.add(path.string(), std::move(*text));
    }
    diagnostics.error("E0002", {}, "cannot read " + path.string() + ": " + error);
    return {};
}

// The preview accepts only bundled standard modules here. Project modules go
// through the frozen resolver. Keep the CLI independent of the codegen driver.
project::ModuleResolver::StandardLoader standard_loader(std::string_view invocation) {
    auto root = fs::path(current_executable(invocation)).parent_path().parent_path() /
                YUGO_INSTALL_LIBDIR "/yugo";
    if (!fs::is_directory(root / "core")) {
        root = YUGO_SOURCE_STDLIB;
    }
    return [root](std::string_view name) -> ModuleLoadResult {
        if (!standard_module_name(name)) {
            return {{}, "use --package to resolve project imports"};
        }
        std::string path(name);
        std::replace(path.begin(), path.end(), '.', '/');
        auto directory = fs::canonical(root / path);
        ModuleLoadResult result;
        result.origin.directory = directory.string();
        result.load_resource = detail::module_resources(directory);
        auto& members = result.origin.members;
        for (const auto& file : fs::directory_iterator(directory)) {
            if (file.path().extension() == ".yugo" && file.is_regular_file()) {
                members.push_back(file.path().filename().string());
            }
        }
        std::sort(members.begin(), members.end());
        for (const auto& member : members) {
            auto file = directory / member;
            auto text = read_file(file, result.error, 16u << 20);
            if (!text) {
                return result;
            }
            result.files.push_back({file.string(), std::move(*text), true});
        }
        return result;
    };
}

struct Package {
    fs::path root;
    project::PackageSources listed;
    project::PackageGraph graph;
    uint32_t selected = 0;
    std::unique_ptr<project::ModuleResolver> resolver;

    const project::PackageSources& inputs() const {
        return graph.packages.empty() ? listed : graph.packages[selected].sources;
    }

    // Resolve the same selected node as the build, including existing patches.
    // Never refresh a lock, fetch, prepare FFI or execute build scripts.
    bool resolve(std::string_view dependency, Sources& sources, Diagnostics& diagnostics) {
        std::string error;
        auto path = root / "yugo.toml";
        auto manifest =
            project::read_manifest(path, project::ManifestRole::Root, sources, diagnostics);
        if (!manifest) {
            return false;
        }
        if (dependency.empty() && manifest->dependencies.empty() &&
            manifest->source_dependencies.empty()) {
            auto& local = graph.packages.emplace_back();
            local.root = root;
            local.key = local.name = manifest->name;
            local.sources = std::move(listed);
            return true;
        }
        auto lock_id = load(root / "yugo.lock", 16 << 20, sources, diagnostics);
        if (!lock_id) {
            return false;
        }
        auto lock = project::parse_lock(sources, lock_id, diagnostics);
        if (!lock) {
            return false;
        }
        std::unique_ptr<project::PackageIndex> index;
        auto vendor = root / "vendor";
        if (fs::exists(vendor / "yugo-vendor.toml")) {
            auto packages = project::read_vendor_manifest(vendor, error);
            if (!packages) {
                diagnostics.error("E0532", {}, error);
                return false;
            }
            index = project::vendor_index(vendor, *lock, std::move(*packages));
        } else if (auto cache = user_cache_directory(process_environment)) {
            project::CacheOptions settings;
            settings.directory = *cache;
            settings.offline = true;
            settings.git = process_environment("YUGO_GIT").value_or("git");
            index = project::cache_index(settings, diagnostics);
        }
        project::ResolveOptions options;
        options.locked = true;
        options.index = index.get();
        auto resolution =
            project::resolve_packages(*manifest, listed, lock, options, sources, diagnostics);
        if (!resolution) {
            return false;
        }
        if (resolution->lock_changed) {
            diagnostics.error("E0531", {}, "dependency selection changed, run yugoc fetch first");
            return false;
        }
        graph = std::move(resolution->graph);
        if (dependency.empty()) {
            return true;
        }
        const auto& package = graph.packages.front();
        for (auto* edges :
             {&package.dependencies, &package.dev_dependencies, &package.build_dependencies}) {
            for (const auto& [name, index] : *edges) {
                if (name == dependency) {
                    selected = index;
                    return true;
                }
            }
        }
        diagnostics.error("E0585", {},
                          "no direct dependency named '" + std::string(dependency) + "'");
        return false;
    }

    bool configure(CompileOptions& options, std::vector<SourceInput>& files, Sources& sources,
                   Diagnostics& diagnostics) {
        if (graph.packages.empty() && !resolve({}, sources, diagnostics)) {
            return false;
        }
        resolver = std::make_unique<project::ModuleResolver>(
            graph, project::ModuleResolver::Build::Normal, options.load_module);
        resolver->configure(options);
        const auto& package = graph.packages[selected];
        // Keep main in the actual root module. An extra file imports the other
        // modules so even unreferenced ones are checked, without adding names to
        // user files. The resolver uses contiguous scopes starting at root_scope.
        options.root_scope.value += selected;
        options.module_name = package.name;
        std::string imports;
        std::unordered_map<std::string, ModuleLoadResult> modules;
        std::vector<SourceInput> root_files;
        size_t next = 0;
        for (const auto& module : package.sources.modules) {
            if (module.files.empty()) {
                continue;
            }
            auto* destination = &root_files;
            if (!module.name.empty()) {
                auto key = resolver->resolve(options.root_scope, module.name, false).key;
                // A module consisting entirely of other platforms' files is
                // absent on this host. Only an actual import should diagnose it.
                if (std::any_of(module.files.begin(), module.files.end(), [&](const auto& path) {
                        return source_matches_target(path.string(), options.target);
                    })) {
                    imports += "import " + module.name + " as _rewrite" +
                               std::to_string(modules.size()) + "\n";
                }
                destination = &modules[key].files;
            }
            // list_sources and the input loop both preserve module and file order.
            for (const auto& path : module.files) {
                if (next == files.size() || files[next].name != path.string()) {
                    diagnostics.error("E0588", {}, "inconsistent package source list");
                    return false;
                }
                destination->push_back(std::move(files[next++]));
            }
        }
        if (!imports.empty()) {
            root_files.push_back({"<rewrite imports>", std::move(imports)});
            options.load_module = [local = std::move(modules),
                                   fallback = options.load_module](std::string_view key) mutable {
                if (auto it = local.find(std::string(key)); it != local.end()) {
                    return std::move(it->second);
                }
                return fallback(key);
            };
        }
        files = std::move(root_files);
        return true;
    }
};

void display(const Sources& sources, const std::vector<rewrite::Match>& matches, bool as_json) {
    auto records = json::Value::array();
    for (const auto& match : matches) {
        auto span = match.expression;
        const auto& path = sources.file(span.file).name;
        auto position = sources.position(span);
        if (!as_json) {
            std::cout << path << ":" << position.line << ":" << position.column << "\n"
                      << "- " << sources.text(span) << "\n+ " << match.replacement << "\n";
            continue;
        }
        auto entry = json::Value::object();
        entry.set("file", path);
        entry.set("line", position.line);
        entry.set("column", position.column);
        entry.set("begin", span.begin);
        entry.set("end", span.end);
        entry.set("ruleLine", sources.position(match.rule).line);
        entry.set("original", sources.text(span));
        entry.set("replacement", match.replacement);
        auto captures = json::Value::array();
        for (const auto& capture : match.captures) {
            auto value = json::Value::object();
            value.set("name", capture.name);
            value.set("begin", capture.expression.begin);
            value.set("end", capture.expression.end);
            value.set("text", sources.text(capture.expression));
            captures.push(std::move(value));
        }
        entry.set("captures", std::move(captures));
        records.push(std::move(entry));
    }
    if (as_json) {
        auto report = json::Value::object();
        report.set("schemaVersion", 1);
        report.set("matches", std::move(records));
        std::cout << report.dump() << '\n';
    } else {
        std::cout << matches.size() << (matches.size() == 1 ? " match" : " matches")
                  << " (preview only)\n";
    }
}

void run(int argc, char** argv, Sources& sources, Diagnostics& diagnostics, bool as_json) {
    std::string rules, package, dependency;
    std::vector<fs::path> paths;
    for (int i = 1; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--json") {
            continue;
        }
        if (arg == "--rules" || arg == "--package" || arg == "--dependency") {
            auto& value = arg == "--rules" ? rules : arg == "--package" ? package : dependency;
            if (!value.empty() || ++i == argc || !*argv[i] ||
                std::string_view(argv[i]).starts_with("-")) {
                diagnostics.error("E0001", {}, "expected one value for " + std::string(arg));
                return;
            }
            value = argv[i];
        } else if (arg.starts_with("-")) {
            diagnostics.error("E0001", {}, "unknown option " + std::string(arg));
            return;
        } else {
            paths.emplace_back(arg);
        }
    }
    bool files = !paths.empty();
    bool project = !package.empty();
    if (rules.empty() || files == project || (!project && !dependency.empty())) {
        diagnostics.error("E0001", {}, std::string(usage));
        return;
    }
    auto rule_file = load(rules, 1 << 20, sources, diagnostics);
    if (!rule_file) {
        return;
    }
    Package context;
    if (project) {
        context.root = fs::canonical(package);
        std::string error;
        auto listed = project::list_sources(context.root, error, false);
        if (!listed) {
            diagnostics.error("E0585", {}, error);
            return;
        }
        context.listed = std::move(*listed);
        if (!dependency.empty() && !context.resolve(dependency, sources, diagnostics)) {
            return;
        }
        for (const auto& module : context.inputs().modules) {
            paths.insert(paths.end(), module.files.begin(), module.files.end());
        }
    }
    std::vector<FileId> inputs;
    std::set<fs::path> seen;
    size_t remaining = 64u << 20;
    for (const auto& path : paths) {
        if (!seen.insert(fs::weakly_canonical(path)).second) {
            continue;
        }
        if (inputs.size() == 10000) {
            diagnostics.error("E0585", {}, "expected at most 10000 regular source files");
            return;
        }
        auto file = load(path, std::min<size_t>(remaining, 16u << 20), sources, diagnostics);
        if (!file) {
            return;
        }
        remaining -= sources.file(file).text.size();
        inputs.push_back(file);
    }
    auto configure = [&](CompileOptions& options, std::vector<SourceInput>& files) {
        options.load_module = standard_loader(argv[0]);
        return !project || context.configure(options, files, sources, diagnostics);
    };
    auto result = rewrite::preview(sources, rule_file, inputs, diagnostics, configure);
    diagnostics.publish_warnings();
    if (!diagnostics.has_errors()) {
        display(sources, result, as_json);
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--help") {
        std::cout << usage;
        return 0;
    }
    yugo::Sources sources;
    yugo::Diagnostics diagnostics;
    bool json = std::find(argv + 1, argv + argc, std::string_view("--json")) != argv + argc;
    try {
        run(argc, argv, sources, diagnostics, json);
    } catch (const std::exception& e) {
        diagnostics.error("E0002", {}, e.what());
    }
    if (!diagnostics.all().empty()) {
        std::cerr << (json ? diagnostics.render_json(sources) : diagnostics.render_text(sources));
    }
    return diagnostics.has_errors() ? 1 : 0;
}
