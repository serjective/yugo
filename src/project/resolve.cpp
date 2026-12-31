#include "patches.h"
#include "yugo/project.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <atomic>
#include <deque>
#include <map>
#include <set>
#include <thread>

// Select the highest concrete minimum requested on each compatibility line, not the
// newest available release. Lock entries satisfying a requirement supply its minimum.
namespace yugo::project {
namespace {
std::string inputs_digest(const Manifest& manifest) {
    std::vector<std::string> lines;
    auto patch_inputs = [&](const std::vector<PatchFile>& patches) {
        std::string result;
        for (const auto& patch : patches) {
            result += " patch " + std::to_string(patch.path.size()) + ":" + patch.path;
        }
        return result;
    };
    for (const auto& dependency : manifest.dependencies) {
        std::string line = (dependency.build ? "build "
                            : dependency.dev ? "dev "
                                             : "dependency ") +
                           dependency.alias + " ";
        switch (dependency.kind) {
        case SourceKind::Git:
            line += "git " + dependency.git + " " +
                    (dependency.version ? "version " + dependency.version->text()
                                        : "rev " + dependency.rev);
            break;
        case SourceKind::Path:
            line += "path " + dependency.path;
            break;
        case SourceKind::Archive:
            line += "archive " + dependency.url + " " + dependency.sha256;
            break;
        }
        if (!dependency.patches.empty()) {
            line += patch_inputs(dependency.patches);
        }
        lines.push_back(std::move(line));
    }
    for (const auto& source : manifest.source_dependencies) {
        lines.push_back("source " + source.name + " " + source.path + " " + source.url + " " +
                        source.sha256 + patch_inputs(source.patches));
    }
    for (const auto& [name, snapshot] : manifest.toolchains) {
        lines.push_back("toolchain " + name + " " + snapshot.sha256);
    }
    for (const auto& script : manifest.build.approved_scripts) {
        lines.push_back("build-script " + script);
    }
    for (const auto& constraint : manifest.constraints) {
        lines.push_back("constraint " + constraint.source + " " + constraint.minimum.text());
    }
    for (const auto& replacement : manifest.replacements) {
        lines.push_back("replace " + replacement.source + " " + replacement.path);
    }
    std::sort(lines.begin(), lines.end());
    std::string text = "yugo-inputs-1\n";
    for (const auto& line : lines) {
        text += line + "\n";
    }
    return "sha256:" + sha256_hex(text);
}

struct Target {
    bool versioned = false;
    std::string identity;
    Line line;
    std::optional<uint32_t> effects = {};
    std::string origin = {};
};
struct Visit {
    std::string identity;
    SourceKind kind = SourceKind::Path;
    Version version;
    std::string url, commit, sha256, tree;
    std::filesystem::path root;
    Manifest manifest;
    bool local = false;
    std::vector<std::pair<std::string, Target>> edges, dev_edges, build_edges;
};

class Resolver {
  public:
    Resolver(const Manifest& root, const PackageSources& root_sources,
             const std::optional<Lock>& existing, const ResolveOptions& options, Sources& sources,
             Diagnostics& diagnostics)
        : root_(root), root_sources_(root_sources), existing_(existing), options_(options),
          sources_(sources), diagnostics_(diagnostics) {
        std::error_code ec;
        auto canonical = std::filesystem::weakly_canonical(root.root, ec);
        canonical_root_ = ec ? root.root : canonical;
        Visit visit;
        visit.identity = "path:" + canonical_root_.string();
        visit.version = root.version;
        visit.root = root.root;
        visit.manifest = root;
        visit.local = true;
        add_visit(std::move(visit));
        for (const auto& replacement : root.replacements) {
            replacements_.emplace(normalize_source(replacement.source), &replacement);
        }
        for (const auto& constraint : root.constraints) {
            constraints_[normalize_source(constraint.source)].push_back(&constraint);
        }
        // Normalize lock repositories once to avoid quadratic work. Check for moved
        // release tags even when ignoring locked selections.
        if (existing_) {
            for (const auto& package : existing_->packages) {
                if (!package.source.starts_with("git+")) {
                    continue;
                }
                auto hash = package.source.find('#');
                if (hash == std::string::npos) {
                    recorded_tags_[normalize_source(package.source.substr(4))].push_back(&package);
                } else if (!options_.ignore_lock) {
                    locked_revs_[normalize_source(package.source.substr(4, hash - 4))].push_back(
                        &package);
                }
            }
        }
        if (existing_ && !options_.ignore_lock) {
            for (const auto& package : existing_->packages) {
                locked_[package.id] = &package;
            }
            locked_tags_ = recorded_tags_;
        }
    }

    std::optional<Resolution> run() {
        for (size_t next = 0; next < visits_.size() && ok_; ++next) {
            expand(next);
            if (visits_.size() > options_.max_visits) {
                error("E0543", root_.name_span,
                      "resolution visited more than " + std::to_string(options_.max_visits) +
                          " package versions");
                return std::nullopt;
            }
        }
        if (!ok_) {
            return std::nullopt;
        }
        return build();
    }

  private:
    void error(std::string code, SourceSpan span, std::string message,
               std::vector<std::string> notes = {}) {
        ok_ = false;
        diagnostics_.emit(
            {Severity::Error, std::move(code), std::move(message), span, {}, std::move(notes), {}});
    }
    size_t add_visit(Visit visit) {
        auto index = visits_.size();
        by_identity_.emplace(visit.identity + "@" + visit.version.text(), index);
        if (visit.kind != SourceKind::Git || !visit.commit.empty()) {
            exact_.emplace(visit.identity, index);
        }
        visits_.push_back(std::move(visit));
        return index;
    }

    void expand(size_t index) {
        // Copied: visiting may grow visits_.
        auto dependencies = visits_[index].manifest.dependencies;
        for (const auto& dependency : dependencies) {
            if ((dependency.dev || dependency.build) && index != 0) {
                continue; // Only the root package's tests are built.
            }
            auto target = target_for(index, dependency);
            if (!target) {
                continue;
            }
            if (dependency.effects) {
                target->effects = dependency.effects;
                auto at = sources_.position(dependency.effects_span);
                target->origin = sources_.file(dependency.effects_span.file).name + ":" +
                                 std::to_string(at.line) + ":" + std::to_string(at.column) + ": '" +
                                 dependency.alias + "' is granted " +
                                 std::string(sources_.text(dependency.effects_span));
            }
            auto& edges = dependency.build ? visits_[index].build_edges
                          : dependency.dev ? visits_[index].dev_edges
                                           : visits_[index].edges;
            edges.emplace_back(dependency.alias, std::move(*target));
        }
    }

    std::optional<Target> target_for(size_t from, const Dependency& dependency) {
        if (dependency.kind == SourceKind::Path) {
            if (!visits_[from].local) {
                error("E0542", dependency.span,
                      "'" + visits_[from].manifest.name +
                          "' is not a local package, so it cannot have path dependencies",
                      {"only the root package and other path packages use paths; published "
                       "packages depend on git or archive sources"});
                return std::nullopt;
            }
            std::filesystem::path directory = dependency.path;
            if (directory.is_relative()) {
                directory = visits_[from].root / directory;
            }
            return path_target(directory, dependency);
        }
        if (dependency.kind == SourceKind::Archive) {
            return archive_target(dependency);
        }
        auto source = normalize_source(dependency.git);
        // A local repository is reachable from local packages and from packages that came
        // from local repositories themselves, never from a published package.
        if (source.starts_with("file://") && !visits_[from].local &&
            !normalize_source(visits_[from].url).starts_with("file://")) {
            error("E0542", dependency.span,
                  "'" + visits_[from].manifest.name +
                      "' is not a local package, so it cannot depend on a local repository",
                  {"file:// sources are for the root package, path packages and packages from "
                   "file:// repositories"});
            return std::nullopt;
        }
        if (auto replaced = replacements_.find(source); replaced != replacements_.end()) {
            if (!dependency.patches.empty()) {
                error("E0566", dependency.patches.front().span,
                      "cannot patch a [replace] dependency");
                return std::nullopt;
            }
            std::filesystem::path directory = replaced->second->path;
            if (directory.is_relative()) {
                directory = root_.root / directory;
            }
            return path_target(directory, dependency);
        }
        if (!options_.index) {
            error("E0540", dependency.span,
                  "git dependencies need the package cache, which this build of yugoc does not "
                  "have");
            return std::nullopt;
        }
        if (!dependency.version) {
            if (from != 0) {
                error("E0541", dependency.span, "only the root package can pin a commit with 'rev'",
                      {"a published package names a version; the root package can pin a "
                       "commit of its own dependencies"});
                return std::nullopt;
            }
            return rev_target(source, dependency);
        }
        Target target{true, "git:" + source, dependency.version->line()};
        auto release = choose(source, dependency.git, *dependency.version, dependency.version_span);
        if (!release || !versioned_visit(source, dependency.git, *release)) {
            return std::nullopt;
        }
        raise(target, release->version);
        // [constraints] raise a minimum once the repository's line is reached anyway.
        if (seen_lines_.insert({target.identity, target.line}).second) {
            if (auto found = constraints_.find(source); found != constraints_.end()) {
                for (const auto* constraint : found->second) {
                    if (constraint->minimum.line() != target.line) {
                        continue;
                    }
                    auto raised =
                        choose(source, dependency.git, constraint->minimum, constraint->span);
                    if (!raised || !versioned_visit(source, dependency.git, *raised)) {
                        return std::nullopt;
                    }
                    raise(target, raised->version);
                }
            }
        }
        return target;
    }
    void raise(const Target& target, const Version& version) {
        auto& selected = selected_[{target.identity, target.line}];
        if (!selected || *selected < version) {
            selected = version;
        }
    }

    std::optional<Target> path_target(const std::filesystem::path& directory,
                                      const Dependency& dependency) {
        std::error_code ec;
        auto canonical = std::filesystem::weakly_canonical(directory, ec);
        if (ec || !std::filesystem::is_regular_file(canonical / "yugo.toml", ec)) {
            error("E0540", dependency.span,
                  "'" + dependency.alias + "' needs a package at " +
                      directory.lexically_normal().string() + ", but there is no yugo.toml there");
            return std::nullopt;
        }
        auto identity = "path:" + canonical.string();
        if (!exact_.contains(identity)) {
            auto manifest = read_manifest(canonical / "yugo.toml", ManifestRole::Dependency,
                                          sources_, diagnostics_);
            if (!manifest) {
                ok_ = false;
                return std::nullopt;
            }
            Visit visit;
            visit.identity = identity;
            visit.version = manifest->version;
            visit.root = canonical;
            visit.manifest = std::move(*manifest);
            visit.local = true;
            add_visit(std::move(visit));
        }
        return Target{false, identity, {}};
    }

    std::optional<Target> archive_target(const Dependency& dependency) {
        auto identity = "archive:" + dependency.sha256;
        if (exact_.contains(identity)) {
            return Target{false, identity, {}};
        }
        if (!options_.index) {
            error("E0540", dependency.span,
                  "archive dependencies need the package cache, which this build of yugoc does "
                  "not have");
            return std::nullopt;
        }
        std::string problem;
        auto files = options_.index->fetch_archive(dependency.url, dependency.sha256, problem);
        if (!files) {
            error(fetch_code(problem), dependency.span,
                  "cannot fetch " + dependency.url + ": " + problem);
            return std::nullopt;
        }
        auto manifest = read_manifest(files->root / "yugo.toml", ManifestRole::Dependency, sources_,
                                      diagnostics_);
        if (!manifest) {
            ok_ = false;
            return std::nullopt;
        }
        Visit visit;
        visit.identity = identity;
        visit.kind = SourceKind::Archive;
        visit.version = manifest->version;
        visit.url = dependency.url;
        visit.sha256 = dependency.sha256;
        visit.root = files->root;
        visit.tree = files->tree;
        visit.manifest = std::move(*manifest);
        add_visit(std::move(visit));
        return Target{false, identity, {}};
    }

    std::optional<Target> rev_target(const std::string& source, const Dependency& dependency) {
        std::string commit;
        if (auto found = locked_revs_.find(source); found != locked_revs_.end()) {
            for (const auto* package : found->second) {
                if (package->commit.starts_with(dependency.rev)) {
                    commit = package->commit;
                }
            }
        }
        std::string problem;
        if (commit.empty()) {
            auto full = options_.index->commit(dependency.git, dependency.rev, problem);
            if (!full) {
                error(fetch_code(problem), dependency.span,
                      "cannot find commit " + dependency.rev + " of " + dependency.git + ": " +
                          problem);
                return std::nullopt;
            }
            commit = *full;
        }
        auto identity = "rev:" + source + "#" + commit;
        if (!exact_.contains(identity)) {
            auto manifest =
                remote_manifest(dependency.git, commit, commit.substr(0, 12), dependency.span);
            if (!manifest) {
                return std::nullopt;
            }
            Visit visit;
            visit.identity = identity;
            visit.kind = SourceKind::Git;
            visit.version = manifest->version;
            visit.url = dependency.git;
            visit.commit = commit;
            visit.manifest = std::move(*manifest);
            add_visit(std::move(visit));
        }
        return Target{false, identity, {}};
    }

    std::optional<PackageIndex::Release> choose(const std::string& source, const std::string& url,
                                                const Requirement& requirement, SourceSpan span) {
        auto accepts = [&](const Version& version) {
            return requirement.accepts(version) ||
                   (options_.prerelease && Line::of(version) == requirement.line() &&
                    version >= requirement.minimum);
        };
        std::optional<PackageIndex::Release> locked;
        if (auto found = locked_tags_.find(source); found != locked_tags_.end()) {
            for (const auto* package : found->second) {
                if (Line::of(package->version) == requirement.line() && accepts(package->version) &&
                    (!locked || locked->version < package->version)) {
                    locked = PackageIndex::Release{package->version, package->commit};
                }
            }
        }
        if (locked) {
            return locked;
        }
        auto releases = list_releases(url, span);
        if (!releases) {
            return std::nullopt;
        }
        std::optional<PackageIndex::Release> best;
        std::optional<Version> newest_on_line;
        for (const auto& release : *releases) {
            if (Line::of(release.version) == requirement.line() &&
                (!newest_on_line || *newest_on_line < release.version)) {
                newest_on_line = release.version;
            }
            if (accepts(release.version) && (!best || release.version < best->version)) {
                best = release;
            }
        }
        if (!best) {
            std::vector<std::string> notes;
            if (newest_on_line) {
                notes.push_back("the newest release on line " + requirement.line().text() + " is " +
                                newest_on_line->text());
            } else if (!releases->empty()) {
                std::vector<Version> versions;
                for (const auto& release : *releases) {
                    versions.push_back(release.version);
                }
                std::sort(versions.begin(), versions.end());
                std::string list;
                for (size_t i = versions.size() > 5 ? versions.size() - 5 : 0; i < versions.size();
                     ++i) {
                    list += (list.empty() ? "" : ", ") + versions[i].text();
                }
                notes.push_back("it has releases on other lines: " + list);
            } else {
                notes.push_back("it has no release tags; releases are tags named vX.Y.Z");
            }
            error("E0540", span,
                  "no release of " + url + " satisfies \"" + requirement.text() + "\"",
                  std::move(notes));
            return std::nullopt;
        }
        return best;
    }
    std::optional<std::vector<PackageIndex::Release>> list_releases(const std::string& url,
                                                                    SourceSpan span) {
        auto source = normalize_source(url);
        if (auto found = releases_.find(source); found != releases_.end()) {
            return found->second;
        }
        std::string problem;
        auto releases = options_.index->releases(url, problem);
        if (!releases) {
            error(fetch_code(problem), span, "cannot list the releases of " + url + ": " + problem);
            return std::nullopt;
        }
        // A tag that moved since the lock recorded it.
        if (auto recorded = recorded_tags_.find(source); recorded != recorded_tags_.end()) {
            for (const auto& release : *releases) {
                for (const auto* locked : recorded->second) {
                    const auto& package = *locked;
                    if (package.version == release.version && package.commit != release.commit) {
                        error("E0552", span,
                              "the release tag v" + release.version.text() + " of " + url +
                                  " now names a different commit than yugo.lock records",
                              {"locked " + package.commit + ", now " + release.commit,
                               "a moved release tag can mean a compromised repository; if the "
                               "change is expected, remove the package from yugo.lock"});
                        return std::nullopt;
                    }
                }
            }
        }
        releases_.emplace(source, *releases);
        return releases;
    }
    bool versioned_visit(const std::string& source, const std::string& url,
                         const PackageIndex::Release& release) {
        auto identity = "git:" + source;
        if (by_identity_.contains(identity + "@" + release.version.text())) {
            return true;
        }
        auto manifest = remote_manifest(url, release.commit, "v" + release.version.text(), {});
        if (!manifest) {
            return false;
        }
        Visit visit;
        visit.identity = identity;
        visit.kind = SourceKind::Git;
        visit.version = release.version;
        visit.url = url;
        visit.commit = release.commit;
        visit.manifest = std::move(*manifest);
        add_visit(std::move(visit));
        return true;
    }
    std::optional<Manifest> remote_manifest(const std::string& url, const std::string& commit,
                                            const std::string& label, SourceSpan span) {
        std::string problem;
        auto text = options_.index->manifest(url, commit, problem);
        if (!text) {
            error(fetch_code(problem), span,
                  "cannot read yugo.toml of " + url + " at " + label + ": " + problem);
            return std::nullopt;
        }
        auto path = std::filesystem::path(url + " " + label) / "yugo.toml";
        auto file = sources_.add(path.string(), std::move(*text));
        auto manifest =
            parse_manifest(sources_, file, path, ManifestRole::Dependency, diagnostics_);
        if (!manifest) {
            ok_ = false;
        }
        return manifest;
    }
    static std::string fetch_code(std::string& problem) {
        if (problem.size() > 7 && problem[0] == 'E' && problem.substr(5, 2) == ": ") {
            auto code = problem.substr(0, 5);
            problem = problem.substr(7);
            return code;
        }
        return "E0551";
    }

    std::optional<Resolution> build() {
        PackageGraph graph;
        std::vector<size_t> visit_of;
        std::map<size_t, uint32_t> node_of;
        std::deque<size_t> work;
        auto node_for = [&](const Target& target) -> std::optional<uint32_t> {
            size_t visit;
            if (target.versioned) {
                auto selected = selected_.at({target.identity, target.line});
                visit = by_identity_.at(target.identity + "@" + selected->text());
            } else {
                visit = exact_.at(target.identity);
            }
            if (auto found = node_of.find(visit); found != node_of.end()) {
                return found->second;
            }
            if (graph.packages.size() >= options_.max_packages) {
                error("E0543", root_.name_span,
                      "the dependency graph has more than " +
                          std::to_string(options_.max_packages) + " packages");
                return std::nullopt;
            }
            auto index = static_cast<uint32_t>(graph.packages.size());
            node_of.emplace(visit, index);
            visit_of.push_back(visit);
            graph.packages.emplace_back();
            work.push_back(visit);
            return index;
        };
        node_of.emplace(0, 0);
        visit_of.push_back(0);
        graph.packages.emplace_back();
        work.push_back(0);
        struct Edge {
            uint32_t from, to;
            const Target* target;
        };
        std::vector<Edge> grants;
        while (!work.empty() && ok_) {
            auto visit_index = work.front();
            work.pop_front();
            auto index = node_of.at(visit_index);
            for (unsigned phase : {0u, 1u, 2u}) {
                const auto& edges = phase == 2   ? visits_[visit_index].build_edges
                                    : phase == 1 ? visits_[visit_index].dev_edges
                                                 : visits_[visit_index].edges;
                for (const auto& [alias, target] : edges) {
                    auto node = node_for(target);
                    if (!node) {
                        return std::nullopt;
                    }
                    (phase == 2   ? graph.packages[index].build_dependencies
                     : phase == 1 ? graph.packages[index].dev_dependencies
                                  : graph.packages[index].dependencies)
                        .emplace_back(alias, *node);
                    grants.push_back({index, *node, &target});
                }
            }
        }
        if (!ok_) {
            return std::nullopt;
        }
        grant_authority(graph, grants);
        // Resolve aliases first. A selected node has exactly one effective source tree.
        std::map<uint32_t, const Dependency*> patched;
        for (const auto& dependency : root_.dependencies) {
            if (dependency.patches.empty()) {
                continue;
            }
            const auto& root = graph.packages.front();
            const auto& edges = dependency.build ? root.build_dependencies
                                : dependency.dev ? root.dev_dependencies
                                                 : root.dependencies;
            for (const auto& [alias, target] : edges) {
                if (alias != dependency.alias) {
                    continue;
                }
                if (target == 0) {
                    error("E0566", dependency.patches.front().span,
                          "a dependency patch cannot target the root project");
                    return std::nullopt;
                }
                auto [it, inserted] = patched.emplace(target, &dependency);
                if (!inserted && !std::equal(dependency.patches.begin(), dependency.patches.end(),
                                             it->second->patches.begin(), it->second->patches.end(),
                                             [](auto& a, auto& b) { return a.path == b.path; })) {
                    error("E0566", dependency.patches.front().span,
                          "conflicting patch lists for aliases " + alias + " and " +
                              it->second->alias);
                    return std::nullopt;
                }
            }
        }
        Resolution resolution;
        if (existing_) {
            for (const auto& [id, entry] : existing_->patches) {
                if (id.starts_with("source:")) {
                    resolution.lock.patches.emplace(id, entry);
                }
            }
        }
        std::vector<uint32_t> pending;
        for (uint32_t i = 1; i < graph.packages.size(); ++i) {
            if (visits_[visit_of[i]].kind == SourceKind::Git) {
                pending.push_back(i);
            }
        }
        std::vector<std::optional<PackageIndex::Files>> fetched(graph.packages.size());
        std::vector<std::string> problems(graph.packages.size());
        std::atomic<size_t> next{0};
        auto fetch = [&] {
            for (size_t k; (k = next.fetch_add(1)) < pending.size();) {
                auto i = pending[k];
                const auto& visit = visits_[visit_of[i]];
                fetched[i] = options_.index->fetch(visit.url, visit.commit, problems[i]);
            }
        };
        auto threads = std::min<size_t>(std::max(1u, options_.parallel_fetches), pending.size());
        std::vector<std::thread> workers;
        for (size_t t = 1; t < threads; ++t) {
            workers.emplace_back(fetch);
        }
        fetch();
        for (auto& worker : workers) {
            worker.join();
        }
        std::vector<std::string> ids(graph.packages.size());
        for (uint32_t i = 0; i < graph.packages.size(); ++i) {
            auto& visit = visits_[visit_of[i]];
            auto& node = graph.packages[i];
            node.name = visit.manifest.name;
            node.ffi = visit.manifest.ffi;
            node.build_script = visit.manifest.build.script;
            node.build_script_modules = visit.manifest.build.script_modules;
            node.version = visit.version;
            node.identity = visit.identity;
            if (i == 0) {
                node.root = root_.root;
                node.sources = root_sources_;
                continue;
            }
            ids[i] = node.name + " " + node.version.text() + " " + source_of(visit);
            node.lock_id = ids[i];
            if (visit.kind == SourceKind::Git) {
                auto& problem = problems[i];
                if (!fetched[i]) {
                    error(fetch_code(problem), {},
                          "cannot fetch " + visit.url + " at " + visit.commit + ": " + problem);
                    return std::nullopt;
                }
                visit.root = fetched[i]->root;
                visit.tree = fetched[i]->tree;
            }
            if (auto locked = locked_.find(ids[i]);
                locked != locked_.end() && !locked->second->tree.empty() && !visit.tree.empty() &&
                locked->second->tree != visit.tree) {
                error("E0557", {},
                      "the files of " + ids[i] + " differ from the ones yugo.lock records",
                      {"locked " + locked->second->tree, "now " + visit.tree,
                       "the source changed after it was locked; if that is expected, remove the "
                       "package from yugo.lock"});
                return std::nullopt;
            }
            node.root = visit.root;
            if (auto it = patched.find(i); it != patched.end()) {
                if (existing_ && existing_->patches.contains(ids[i])) {
                    resolution.lock.patches.emplace(ids[i], existing_->patches.at(ids[i]));
                }
                auto base =
                    visit.kind == SourceKind::Path ? std::nullopt : std::optional(visit.tree);
                auto effective =
                    prepare_patches(root_.root, visit.root, base, ids[i], it->second->patches,
                                    options_.locked, resolution.lock, sources_, diagnostics_);
                if (!effective) {
                    return std::nullopt;
                }
                node.upstream = visit.root;
                node.root = *effective;
            }
            std::string problem;
            SourceSpan where;
            auto listed =
                list_sources(node.root, problem, !node.build_script, visit.manifest.layout, &where);
            if (!listed && node.build_script && !visit.manifest.layout.recursive) {
                listed = PackageSources{{ModuleFiles{}}, {}};
            }
            if (!listed) {
                error("E0521", where,
                      "the package '" + node.name + "' " + node.version.text() +
                          " has an invalid layout: " + problem);
                return std::nullopt;
            }
            node.sources = std::move(*listed);
        }
        assign_keys(graph);
        resolution.lock.inputs = inputs_digest(root_);
        if (existing_) {
            resolution.lock.source_dependencies = existing_->source_dependencies;
        }
        for (const auto& [alias, target] : graph.packages[0].dependencies) {
            resolution.lock.dependencies.emplace_back(alias, ids[target]);
        }
        for (const auto& [alias, target] : graph.packages[0].dev_dependencies) {
            resolution.lock.dev_dependencies.emplace_back(alias, ids[target]);
        }
        for (const auto& [alias, target] : graph.packages[0].build_dependencies) {
            resolution.lock.build_dependencies.emplace_back(alias, ids[target]);
            if (std::find(root_.build.approved_scripts.begin(), root_.build.approved_scripts.end(),
                          alias) != root_.build.approved_scripts.end()) {
                const auto& node = graph.packages[target];
                if (!node.build_script) {
                    error("E0565", {},
                          "approved build dependency '" + alias + "' has no build.script");
                    return std::nullopt;
                }
                std::string problem;
                auto script = read_file(node.root / *node.build_script, problem);
                if (!script) {
                    error("E0565", {}, problem);
                    return std::nullopt;
                }
                auto script_tree = tree_hash(node.root, problem);
                if (!script_tree) {
                    error("E0565", {}, problem);
                    return std::nullopt;
                }
                resolution.lock.build_scripts.emplace_back(
                    alias, ids[target] + " " + *node.build_script + " " + *script_tree);
            }
        }
        for (const auto& alias : root_.build.approved_scripts) {
            if (std::none_of(graph.packages[0].build_dependencies.begin(),
                             graph.packages[0].build_dependencies.end(),
                             [&](const auto& dep) { return dep.first == alias; })) {
                error("E0565", {}, "approved script '" + alias + "' is not a build dependency");
                return std::nullopt;
            }
        }
        for (uint32_t i = 1; i < graph.packages.size(); ++i) {
            const auto& visit = visits_[visit_of[i]];
            LockedPackage package;
            package.id = ids[i];
            package.name = graph.packages[i].name;
            package.version = graph.packages[i].version;
            package.source = source_of(visit);
            package.commit = visit.commit;
            package.sha256 = visit.sha256;
            package.tree = visit.tree;
            for (const auto& [alias, target] : graph.packages[i].dependencies) {
                package.dependencies.emplace_back(alias, ids[target]);
            }
            // What builds observed stays with the same package until a build sees otherwise.
            if (existing_) {
                for (const auto& previous : existing_->packages) {
                    if (previous.id == package.id) {
                        package.effects = previous.effects;
                        package.unsafe = previous.unsafe;
                    }
                }
            }
            resolution.lock.packages.push_back(std::move(package));
        }
        resolution.graph = std::move(graph);
        resolution.lock_changed = !existing_ || existing_->text() != resolution.lock.text();
        return resolution;
    }
    // Grants grow by union over incoming paths after intersection with each edge grant;
    // monotonic growth bounds convergence by packages times effects.
    template <class Edge>
    static void grant_authority(PackageGraph& graph, const std::vector<Edge>& edges) {
        struct Grant {
            bool reached = false, unrestricted = false;
            uint32_t effects = 0;
            std::string origin;
        };
        std::vector<Grant> grants(graph.packages.size());
        grants[0] = {true, true, 0, {}};
        for (bool changed = true; changed;) {
            changed = false;
            for (const auto& edge : edges) {
                const auto& parent = grants[edge.from];
                if (!parent.reached) {
                    continue;
                }
                Grant offered = parent;
                if (edge.target->effects) {
                    offered.effects = parent.unrestricted ? *edge.target->effects
                                                          : parent.effects & *edge.target->effects;
                    offered.unrestricted = false;
                    offered.origin = edge.target->origin;
                }
                auto& child = grants[edge.to];
                if (!child.reached) {
                    child = offered;
                    changed = true;
                } else if (!child.unrestricted &&
                           (offered.unrestricted || (offered.effects & ~child.effects))) {
                    child.unrestricted = offered.unrestricted;
                    child.effects |= offered.effects;
                    changed = true;
                }
            }
        }
        for (uint32_t i = 1; i < graph.packages.size(); ++i) {
            if (grants[i].reached && !grants[i].unrestricted) {
                graph.packages[i].authority = Authority{grants[i].effects, grants[i].origin};
            }
        }
    }
    std::string source_of(const Visit& visit) const {
        switch (visit.kind) {
        case SourceKind::Git:
            return "git+" + visit.url +
                   (visit.identity.starts_with("rev:") ? "#" + visit.commit : "");
        case SourceKind::Archive:
            return "archive+" + visit.url;
        case SourceKind::Path:
            break;
        }
        auto relative = visit.root.lexically_relative(canonical_root_);
        return "path+" +
               (relative.empty() ? visit.root.generic_string() : relative.generic_string());
    }

    const Manifest& root_;
    const PackageSources& root_sources_;
    const std::optional<Lock>& existing_;
    const ResolveOptions& options_;
    Sources& sources_;
    Diagnostics& diagnostics_;
    std::filesystem::path canonical_root_;
    std::vector<Visit> visits_;
    std::map<std::string, size_t> by_identity_;
    std::map<std::string, size_t> exact_;
    std::map<std::pair<std::string, Line>, std::optional<Version>> selected_;
    std::set<std::pair<std::string, Line>> seen_lines_;
    std::map<std::string, std::vector<PackageIndex::Release>> releases_;
    std::map<std::string, const Replacement*> replacements_;
    std::map<std::string, std::vector<const Constraint*>> constraints_;
    std::map<std::string, const LockedPackage*> locked_;
    std::map<std::string, std::vector<const LockedPackage*>> recorded_tags_, locked_tags_,
        locked_revs_;
    bool ok_ = true;
};
}

std::optional<Resolution> resolve_packages(const Manifest& root, const PackageSources& root_sources,
                                           const std::optional<Lock>& existing,
                                           const ResolveOptions& options, Sources& sources,
                                           Diagnostics& diagnostics) {
    return Resolver(root, root_sources, existing, options, sources, diagnostics).run();
}
}
