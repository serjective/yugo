#include "../project/patches.h"
#include "../resources_internal.h"
#include "workspace.h"
#include "yugo/executable.h"
#include "yugo/json.h"
#include "yugo/project.h"
#include "yugo/rewrite.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <cctype>
#include <iostream>
#include <set>

namespace {
using namespace yugo;
namespace fs = std::filesystem;
constexpr std::string_view usage =
    "Usage: yugo-rewrite --rules FILE [--json] SOURCE...\n"
    "       yugo-rewrite --rules FILE [--json] --package DIR [--dependency NAME]\n"
    "                    [--module NAME] [--output FILE.yugopatch [--expect-preview DIGEST]]\n"
    "       yugo-rewrite --rules FILE --package DIR [--module NAME]\n"
    "                    (--workspace-edit [--expect-preview DIGEST] | --apply --expect-preview "
    "DIGEST)\n"
    "Preview syntax and type-aware rewrites. Dependency lookup is offline.\n"
    "Use --workspace-edit for JSON editor edits. Only --apply modifies local sources.\n"
    "Use --module . for the root. Output creates a new package-relative patch.\n";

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
    std::string module_filter;
    project::PackageSources listed;
    project::PackageGraph graph;
    uint32_t selected = 0;
    bool patchable = true;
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
                    patchable =
                        project::patchable_dependency(*manifest, dependency, graph.packages[index]);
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
        if (!module_filter.empty()) {
            if (module_filter != ".") {
                options.module_name = module_filter;
            }
            return true;
        }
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

// This optional review token is intentionally stricter than declaration
// fingerprints. It covers the exact selected files, rules and resulting edits,
// independently of local cache locations or compiler-assigned file IDs.
std::string preview_digest(const Sources& sources, FileId rules, std::string_view dependency,
                           const std::map<FileId, std::string>& modules,
                           std::span<const rewrite::Match> matches) {
    Sha256 hash;
    hash.update("yugo-rewrite-preview-1\n");
    auto field = [&](std::string_view value) {
        hash.update(std::to_string(value.size()));
        hash.update(":");
        hash.update(value);
    };
    field(dependency);
    field(sources.file(rules).text);
    for (const auto& [file, module] : modules) {
        const auto& input = sources.file(file);
        field(module);
        field(fs::path(input.name).filename().string());
        field(input.text);
        while (!matches.empty() && matches.front().expression.file == file) {
            const auto& match = matches.front();
            field("edit");
            field(std::to_string(match.expression.begin));
            field(std::to_string(match.expression.end));
            field(match.replacement);
            matches = matches.subspan(1);
        }
        field("end");
    }
    return "sha256:" + hex_digest(hash.finish());
}

bool write_patch(const Package& context, Sources& sources, FileId rules,
                 const std::map<FileId, std::string>& modules,
                 std::span<const rewrite::Match> matches, const std::string& output,
                 Diagnostics& diagnostics) {
    auto directory = output.substr(0, output.find('/'));
    std::transform(directory.begin(), directory.end(), directory.begin(),
                   [](unsigned char c) { return char(std::tolower(c)); });
    if (directory == "vendor" || directory == "build") {
        diagnostics.error("E0566", {}, "choose a patch path outside vendor/ and build/");
        return false;
    }
    if (matches.empty()) {
        diagnostics.error("E0589", {rules, 0, 0}, "cannot generate a patch without matches");
        return false;
    }
    const auto& module = modules.at(matches.front().expression.file);
    for (const auto& match : matches) {
        if (modules.at(match.expression.file) != module) {
            diagnostics.emit({Severity::Error,
                              "E0589",
                              "a patch can target only one module, select one with --module",
                              match.expression,
                              {{matches.front().expression, "first module matched here"}},
                              {"use --module . for the package root"},
                              {}});
            return false;
        }
    }
    std::vector<FileId> files;
    for (const auto& [file, name] : modules) {
        if (name == module) {
            files.push_back(file);
        }
    }
    auto patch = rewrite::generate_patch(sources, module, files, matches, diagnostics);
    return patch && project::publish_patch(context.root, output, *patch, diagnostics);
}

void display(const Sources& sources, const std::vector<rewrite::Match>& matches, bool as_json,
             const std::string& digest, const std::string& output, bool applied) {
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
        if (!digest.empty()) {
            report.set("previewDigest", digest);
        }
        if (applied) {
            report.set("applied", true);
        }
        if (!output.empty()) {
            report.set("output", output);
        }
        std::cout << report.dump() << '\n';
    } else {
        std::cout << matches.size() << (matches.size() == 1 ? " match" : " matches")
                  << (applied          ? " applied\n"
                      : output.empty() ? " (preview only)\n"
                                       : "\n");
        if (!digest.empty()) {
            std::cout << "Preview digest " << digest << '\n';
        }
        if (!output.empty()) {
            std::cout << "Created " << output << ". Review it before adding it to yugo.toml.\n";
        }
    }
}

void run(int argc, char** argv, Sources& sources, Diagnostics& diagnostics, bool as_json) {
    namespace workspace = rewrite::workspace;
    Package context;
    bool apply = false, editor = false;
    std::string rules, package, dependency, output, expected;
    const std::map<std::string_view, std::string*> options{
        {"--rules", &rules},           {"--package", &package},
        {"--dependency", &dependency}, {"--module", &context.module_filter},
        {"--output", &output},         {"--expect-preview", &expected}};
    struct Input {
        fs::path path;
        std::string module;
    };
    std::vector<Input> paths;
    for (int i = 1; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--json") {
            continue;
        }
        if (arg == "--apply" && !apply) {
            apply = true;
        } else if (arg == "--workspace-edit" && !editor) {
            editor = true;
        } else if (auto it = options.find(arg); it != options.end()) {
            auto& value = *it->second;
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
            paths.push_back({arg, {}});
        }
    }
    bool files = !paths.empty();
    bool project_mode = !package.empty();
    bool local = apply || editor;
    if (rules.empty() || files == project_mode ||
        (!project_mode &&
         (!dependency.empty() || !context.module_filter.empty() || !output.empty())) ||
        (local && (!project_mode || !dependency.empty() || !output.empty())) ||
        (apply && (editor || expected.empty())) ||
        (!expected.empty() && output.empty() && !local)) {
        diagnostics.error("E0001", {}, std::string(usage));
        return;
    }
    auto rule_file = load(rules, 1 << 20, sources, diagnostics);
    if (!rule_file) {
        return;
    }
    if (project_mode) {
        context.root = fs::canonical(package);
        if (local && !workspace::local_package(context.root, diagnostics)) {
            return;
        }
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
        if (!output.empty() && !context.patchable) {
            diagnostics.error("E0566", {}, "cannot generate a patch for the root or a replacement");
            return;
        }
        for (const auto& module : context.inputs().modules) {
            if (!context.module_filter.empty() &&
                context.module_filter != (module.name.empty() ? "." : module.name)) {
                continue;
            }
            for (const auto& path : module.files) {
                paths.push_back({path, module.name});
            }
        }
        if (paths.empty()) {
            diagnostics.error("E0585", {},
                              "no ordinary source files in the selected module or package");
            return;
        }
    }
    std::vector<FileId> inputs;
    std::map<FileId, std::string> modules;
    std::set<fs::path> seen;
    size_t remaining = 64u << 20;
    for (const auto& [path, module] : paths) {
        if (local && !workspace::local_source(context.root, path, diagnostics)) {
            return;
        }
        if (!seen.insert(fs::weakly_canonical(path)).second) {
            if (!output.empty() || local) {
                diagnostics.error("E0589", {}, "duplicate source path in package");
                return;
            }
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
        if (project_mode) {
            modules.emplace(file, module);
        }
    }
    bool typed = false;
    rewrite::Configure configure = [&](CompileOptions& options, std::vector<SourceInput>& files) {
        typed = true;
        options.load_module = standard_loader(argv[0]);
        return !project_mode || context.configure(options, files, sources, diagnostics);
    };
    auto result = rewrite::preview(sources, rule_file, inputs, diagnostics, configure);
    diagnostics.publish_warnings();
    if (diagnostics.has_errors()) {
        return;
    }
    std::string digest;
    if (project_mode) {
        digest = preview_digest(sources, rule_file, dependency, modules, result);
    }
    if (!expected.empty() && digest != expected) {
        diagnostics.error("E0590", {rule_file, 0, 0},
                          "preview changed, review the current matches again");
        return;
    }
    if (!output.empty() &&
        !write_patch(context, sources, rule_file, modules, result, output, diagnostics)) {
        return;
    }
    if (local) {
        auto changes = workspace::prepare(sources, inputs, result, diagnostics,
                                          typed ? configure : rewrite::Configure{});
        if (diagnostics.has_errors()) {
            return;
        }
        if (editor) {
            std::cout << workspace::describe(sources, changes, digest).dump() << '\n';
            return;
        }
        if (!workspace::apply(context.root, context.module_filter, sources, rule_file, inputs,
                              changes, diagnostics)) {
            return;
        }
    }
    display(sources, result, as_json, digest, output, apply);
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--help") {
        std::cout << usage;
        return 0;
    }
    yugo::Sources sources;
    yugo::Diagnostics diagnostics;
    bool json = std::any_of(argv + 1, argv + argc, [](std::string_view arg) {
        return arg == "--json" || arg == "--workspace-edit";
    });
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
