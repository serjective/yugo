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
    "Preview syntax-based rewrites without modifying sources. Dependency lookup is offline.\n";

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

// Resolve the same selected node as the build, including any existing patch list.
// Never refresh a lock, fetch from the network, prepare FFI or execute build scripts.
std::optional<project::PackageSources> package_sources(const fs::path& root,
                                                       std::string_view dependency,
                                                       Sources& sources, Diagnostics& diagnostics) {
    std::string error;
    auto listed = project::list_sources(root, error, false);
    if (!listed) {
        diagnostics.error("E0585", {}, error);
        return {};
    }
    if (dependency.empty()) {
        return listed;
    }
    auto path = root / "yugo.toml";
    auto manifest_id = load(path, 1 << 20, sources, diagnostics);
    auto lock_id = load(root / "yugo.lock", 16 << 20, sources, diagnostics);
    if (!manifest_id || !lock_id) {
        return {};
    }
    auto manifest = project::parse_manifest(sources, manifest_id, path, project::ManifestRole::Root,
                                            diagnostics);
    auto lock = project::parse_lock(sources, lock_id, diagnostics);
    if (!manifest || !lock) {
        return {};
    }
    std::unique_ptr<project::PackageIndex> index;
    auto vendor = root / "vendor";
    if (fs::exists(vendor / "yugo-vendor.toml")) {
        auto packages = project::read_vendor_manifest(vendor, error);
        if (!packages) {
            diagnostics.error("E0532", {}, error);
            return {};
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
        project::resolve_packages(*manifest, *listed, lock, options, sources, diagnostics);
    if (!resolution) {
        return {};
    }
    if (resolution->lock_changed) {
        diagnostics.error("E0531", {}, "dependency selection changed, run yugoc fetch first");
        return {};
    }
    auto& packages = resolution->graph.packages;
    const auto& package = packages.front();
    for (auto* edges :
         {&package.dependencies, &package.dev_dependencies, &package.build_dependencies}) {
        for (const auto& [name, index] : *edges) {
            if (name == dependency) {
                return std::move(packages[index].sources);
            }
        }
    }
    diagnostics.error("E0585", {}, "no direct dependency named '" + std::string(dependency) + "'");
    return {};
}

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
                  << " (syntax preview only)\n";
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
    if (!package.empty()) {
        auto listed = package_sources(fs::canonical(package), dependency, sources, diagnostics);
        if (!listed) {
            return;
        }
        for (const auto& module : listed->modules) {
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
    auto result = rewrite::preview(sources, rule_file, inputs, diagnostics);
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
