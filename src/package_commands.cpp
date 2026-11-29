#include "commands.h"
#include "yugo/sha256.h"
#include "yugo/toml.h"

#include <algorithm>
#include <iostream>
#include <map>
#include <set>
#include <sys/stat.h>

namespace yugo {
namespace {
std::pair<std::string, std::string> coded(std::string problem) {
    if (problem.size() > 7 && problem[0] == 'E' && problem.substr(5, 2) == ": ") {
        return {problem.substr(0, 5), problem.substr(7)};
    }
    return {"E0551", problem};
}
struct Newest {
    std::optional<project::Version> on_line, elsewhere;
};
std::optional<Newest> newest_release(project::PackageIndex& index, const std::string& url,
                                     project::Line line, bool prerelease, SourceSpan span,
                                     Diagnostics& diagnostics) {
    std::string problem;
    auto releases = index.releases(url, problem);
    if (!releases) {
        auto [code, message] = coded(problem);
        diagnostics.emit({Severity::Error,
                          code,
                          "cannot list the releases of " + url + ": " + message,
                          span,
                          {},
                          {},
                          {}});
        return std::nullopt;
    }
    Newest result;
    for (const auto& release : *releases) {
        if (!release.version.prerelease.empty() && !prerelease) {
            continue;
        }
        auto& slot = project::Line::of(release.version) == line ? result.on_line : result.elsewhere;
        if (!slot || *slot < release.version) {
            slot = release.version;
        }
    }
    if (result.elsewhere && result.on_line && *result.elsewhere < *result.on_line) {
        result.elsewhere.reset();
    }
    return result;
}
std::optional<project::Manifest> reparse(const Project& project, std::string text, Sources& sources,
                                         Diagnostics& diagnostics) {
    auto file = sources.add(project.manifest.path.string(), std::move(text));
    return project::parse_manifest(sources, file, project.manifest.path,
                                   project::ManifestRole::Root, diagnostics);
}
bool write_manifest(const Project& project, const std::string& text, Diagnostics& diagnostics) {
    std::string error;
    if (!write_file_atomic(project.manifest.path, text, error)) {
        diagnostics.error("E0002", {}, error);
        return false;
    }
    return true;
}
bool copy_tree(const std::filesystem::path& from, const std::filesystem::path& to,
               std::string& error, size_t max_file_bytes = 16 << 20) {
    std::error_code ec;
    for (std::filesystem::recursive_directory_iterator it(from, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (it->is_symlink(ec) || !it->is_regular_file(ec)) {
            continue;
        }
        auto target = to / it->path().lexically_relative(from);
        std::filesystem::create_directories(target.parent_path(), ec);
        auto text = read_file(it->path(), error, max_file_bytes);
        if (!text || !write_file(target, *text, error)) {
            return false;
        }
        struct stat status;
        bool executable = stat(it->path().c_str(), &status) == 0 && (status.st_mode & 0111);
        chmod(target.c_str(), executable ? 0755 : 0644);
    }
    if (ec) {
        error = "cannot copy " + from.string() + ": " + ec.message();
        return false;
    }
    return true;
}
}

int fetch_command(Project& project, const Command& command, Sources& sources,
                  Diagnostics& diagnostics, std::ostream& out, std::ostream& err) {
    render(diagnostics, sources, command.options.json, err);
    auto count = project.graph.packages.size() - 1;
    out << (count == 1 ? "1 package is" : std::to_string(count) + " packages are") << " ready\n";
    return 0;
}

int update_command(Project& project, const Command& command, Sources& sources,
                   Diagnostics& diagnostics, std::ostream& out, std::ostream& err) {
    bool json = command.options.json;
    if (command.locked) {
        diagnostics.error("E0001", {},
                          "yugoc update changes yugo.lock; --locked and --frozen "
                          "forbid that");
        return fail(diagnostics, sources, json, err);
    }
    std::optional<project::Lock> lock;
    std::string written;
    if (!read_lock(project, sources, diagnostics, lock, written)) {
        return fail(diagnostics, sources, json, err);
    }
    auto index = package_index(project, command, lock, false, diagnostics);
    if (!index) {
        diagnostics.error("E0540", {},
                          "yugoc update needs the package cache (set YUGO_CACHE or HOME)");
        return fail(diagnostics, sources, json, err);
    }
    const std::string original(sources.file(project.manifest.file).text);
    std::set<std::string> names(command.positional.begin(), command.positional.end()), matched;
    auto wanted = [&](const std::string& name) { return names.empty() || names.contains(name); };
    std::vector<toml::TextEdit> edits;
    std::vector<std::string> report, notes;
    std::set<std::string> direct;
    for (const auto& dependency : project.manifest.dependencies) {
        if (dependency.kind != project::SourceKind::Git || !dependency.version) {
            continue;
        }
        direct.insert(project::normalize_source(dependency.git));
        if (!wanted(dependency.alias)) {
            continue;
        }
        matched.insert(dependency.alias);
        auto newest =
            newest_release(*index, dependency.git, dependency.version->line(),
                           command.prerelease || !dependency.version->minimum.prerelease.empty(),
                           dependency.version_span, diagnostics);
        if (!newest) {
            return fail(diagnostics, sources, json, err);
        }
        if (newest->on_line && dependency.version->minimum < *newest->on_line) {
            edits.push_back({dependency.version_span.begin, dependency.version_span.end,
                             toml::quoted(newest->on_line->text())});
            report.push_back(dependency.alias + " " + dependency.version->text() + " -> " +
                             newest->on_line->text());
        }
        if (newest->elsewhere) {
            notes.push_back(dependency.alias + " " + newest->elsewhere->text() +
                            " is on another line; change the requirement in yugo.toml to move "
                            "to it");
        }
    }
    auto staged = toml::apply_edits(original, edits);
    auto raised = reparse(project, *staged, sources, diagnostics);
    if (!raised) {
        return fail(diagnostics, sources, json, err);
    }
    project::ResolveOptions options;
    options.ignore_lock = true;
    options.prerelease = command.prerelease;
    options.index = index.get();
    auto graph =
        project::resolve_packages(*raised, project.sources, lock, options, sources, diagnostics);
    if (!graph) {
        return fail(diagnostics, sources, json, err);
    }
    std::vector<std::pair<std::string, std::string>> constraints;
    for (size_t i = 1; i < graph->graph.packages.size(); ++i) {
        const auto& node = graph->graph.packages[i];
        if (!node.identity.starts_with("git:")) {
            continue;
        }
        auto source = node.identity.substr(4);
        if (direct.contains(source) || !wanted(node.name)) {
            continue;
        }
        matched.insert(node.name);
        auto newest = newest_release(*index, source, project::Line::of(node.version),
                                     command.prerelease, {}, diagnostics);
        if (!newest) {
            return fail(diagnostics, sources, json, err);
        }
        if (!newest->on_line || !(node.version < *newest->on_line)) {
            continue;
        }
        report.push_back(node.name + " " + node.version.text() + " -> " + newest->on_line->text() +
                         " (through [constraints])");
        auto existing = std::find_if(project.manifest.constraints.begin(),
                                     project.manifest.constraints.end(), [&](const auto& c) {
                                         return project::normalize_source(c.source) == source &&
                                                c.minimum.line() == project::Line::of(node.version);
                                     });
        if (existing != project.manifest.constraints.end()) {
            edits.push_back(
                {existing->span.begin, existing->span.end, toml::quoted(newest->on_line->text())});
        } else {
            constraints.emplace_back(source, newest->on_line->text());
        }
    }
    for (const auto& name : names) {
        if (!matched.contains(name)) {
            diagnostics.error("E0001", {},
                              "'" + name +
                                  "' is not a git dependency of this package (by "
                                  "import name) or a package in its graph");
            return fail(diagnostics, sources, json, err);
        }
    }
    if (!constraints.empty()) {
        Diagnostics ignored;
        auto document = toml::parse(sources, project.manifest.file, ignored);
        std::string problem;
        auto insertion =
            toml::add_entry(document, original, {"constraints"}, constraints.front().first,
                            toml::quoted(constraints.front().second), problem);
        if (!insertion || (constraints.size() > 1 && !insertion->replacement.ends_with('\n'))) {
            diagnostics.error("E0001", {},
                              "cannot add [constraints] to yugo.toml automatically" +
                                  (problem.empty() ? "" : ": " + problem));
            return fail(diagnostics, sources, json, err);
        }
        for (size_t i = 1; i < constraints.size(); ++i) {
            insertion->replacement += toml::key_text(constraints[i].first) + " = " +
                                      toml::quoted(constraints[i].second) + "\n";
        }
        edits.push_back(*insertion);
    }
    render(diagnostics, sources, json, err);
    auto updated = toml::apply_edits(original, edits);
    if (report.empty()) {
        out << "Every dependency is at the newest release on its line\n";
    }
    for (const auto& line : report) {
        out << (command.dry_run ? "Would update " : "Updated ") << line << "\n";
    }
    for (const auto& note : notes) {
        out << "Note: " << note << "\n";
    }
    if (command.dry_run || report.empty()) {
        return 0;
    }
    Diagnostics after(command.options.compile.max_errors);
    auto manifest = reparse(project, *updated, sources, after);
    if (!manifest || !write_manifest(project, *updated, after)) {
        return fail(after, sources, json, err);
    }
    project.manifest = std::move(*manifest);
    ResolveSettings settings;
    settings.ignore_lock = true;
    settings.prerelease = command.prerelease;
    settings.vendored = false;
    if (!resolve(project, command, sources, after, settings)) {
        return fail(after, sources, json, err);
    }
    return 0;
}

int add_command(Project& project, const Command& command, Sources& sources,
                Diagnostics& diagnostics, std::ostream& out, std::ostream& err) {
    bool json = command.options.json;
    auto usage =
        "yugoc add NAME (--git URL [--version V] | --path DIR | --url URL --sha256 HEX) [--dev]";
    int kinds = int(!command.git.empty()) + int(!command.path.empty()) + int(!command.url.empty());
    if (command.positional.size() != 1 || kinds != 1) {
        diagnostics.error("E0001", {}, std::string("usage: ") + usage);
        return fail(diagnostics, sources, json, err);
    }
    const auto& name = command.positional.front();
    if (!project::valid_package_name(name) || project::reserved_package_name(name) ||
        name == project.manifest.name) {
        diagnostics.error("E0516", {}, "'" + name + "' cannot be an import name");
        return fail(diagnostics, sources, json, err);
    }
    for (const auto& dependency : project.manifest.dependencies) {
        if (dependency.alias == name) {
            diagnostics.emit({Severity::Error,
                              "E0516",
                              "'" + name + "' is already a dependency",
                              dependency.alias_span,
                              {},
                              {},
                              {}});
            return fail(diagnostics, sources, json, err);
        }
    }
    std::string entry, summary;
    if (!command.git.empty()) {
        auto version = command.version;
        if (version.empty()) {
            std::optional<project::Lock> lock;
            std::string written;
            auto index = package_index(project, command, lock, false, diagnostics);
            if (!index) {
                diagnostics.error("E0540", {},
                                  "finding the newest release needs the package cache");
                return fail(diagnostics, sources, json, err);
            }
            std::string problem;
            auto releases = index->releases(command.git, problem);
            if (!releases) {
                auto [code, message] = coded(problem);
                diagnostics.error(code, {},
                                  "cannot list the releases of " + command.git + ": " + message);
                return fail(diagnostics, sources, json, err);
            }
            std::optional<project::Version> newest;
            for (const auto& release : *releases) {
                if (release.version.prerelease.empty() && (!newest || *newest < release.version)) {
                    newest = release.version;
                }
            }
            if (!newest) {
                diagnostics.emit({Severity::Error,
                                  "E0540",
                                  command.git + " has no release tags",
                                  {},
                                  {},
                                  {"releases are tags named vX.Y.Z; pass --version, or pin a "
                                   "commit with rev in yugo.toml"},
                                  {}});
                return fail(diagnostics, sources, json, err);
            }
            version = newest->text();
        }
        entry =
            "{ git = " + toml::quoted(command.git) + ", version = " + toml::quoted(version) + " }";
        summary = "git " + command.git + ", version " + version;
    } else if (!command.path.empty()) {
        entry = "{ path = " + toml::quoted(command.path) + " }";
        summary = "path " + command.path;
    } else {
        if (command.sha256.empty()) {
            diagnostics.error("E0001", {}, "an archive needs its checksum: --sha256 HEX");
            return fail(diagnostics, sources, json, err);
        }
        entry = "{ url = " + toml::quoted(command.url) +
                ", sha256 = " + toml::quoted(command.sha256) + " }";
        summary = "archive " + command.url;
    }
    const std::string original(sources.file(project.manifest.file).text);
    Diagnostics ignored;
    auto document = toml::parse(sources, project.manifest.file, ignored);
    std::string problem;
    auto edit =
        toml::add_entry(document, original, {command.dev ? "dev-dependencies" : "dependencies"},
                        name, entry, problem);
    if (!edit) {
        diagnostics.error("E0001", {}, "cannot add the dependency to yugo.toml: " + problem);
        return fail(diagnostics, sources, json, err);
    }
    auto updated = *toml::apply_edits(original, {*edit});
    auto manifest = reparse(project, updated, sources, diagnostics);
    if (!manifest) {
        return fail(diagnostics, sources, json, err);
    }
    project.manifest = std::move(*manifest);
    ResolveSettings settings;
    settings.vendored = false;
    if (!resolve(project, command, sources, diagnostics, settings) ||
        !write_manifest(project, updated, diagnostics)) {
        return fail(diagnostics, sources, json, err);
    }
    render(diagnostics, sources, json, err);
    out << "Added " << name << " (" << summary << ")" << (command.dev ? " for tests" : "") << "\n";
    return 0;
}

int vendor_command(Project& project, const Command& command, Sources& sources,
                   Diagnostics& diagnostics, std::ostream& out, std::ostream& err) {
    bool json = command.options.json;
    auto vendor = project.manifest.root / "vendor";
    std::string error;
    if (command.verify) {
        std::optional<project::Lock> lock;
        std::string written;
        if (!read_lock(project, sources, diagnostics, lock, written)) {
            return fail(diagnostics, sources, json, err);
        }
        auto packages = project::read_vendor_manifest(vendor, error);
        if (!lock || !packages) {
            diagnostics.error("E0532", {}, lock ? error : "vendor/ needs yugo.lock");
            return fail(diagnostics, sources, json, err);
        }
        std::map<std::string, const project::VendoredPackage*> vendored;
        for (const auto& package : *packages) {
            vendored.emplace(package.id, &package);
        }
        for (const auto& locked : lock->packages) {
            if (locked.source.starts_with("path+")) {
                continue;
            }
            auto found = vendored.find(locked.id);
            if (found == vendored.end()) {
                diagnostics.error("E0532", {}, "vendor/ does not contain " + locked.id);
                continue;
            }
            auto tree = project::tree_hash(vendor / found->second->directory, error);
            if (!tree || *tree != locked.tree || found->second->tree != locked.tree) {
                diagnostics.emit({Severity::Error,
                                  "E0532",
                                  "vendor/" + found->second->directory +
                                      " differs from the package yugo.lock records",
                                  {},
                                  {},
                                  {"locked " + locked.tree, "vendored " + tree.value_or(error),
                                   "run yugoc vendor to restore it"},
                                  {}});
            }
        }
        project.lock = lock;
        auto verification = command;
        verification.locked = true;
        if (diagnostics.has_errors() ||
            !prepare_build_sources(project, verification, diagnostics)) {
            return fail(diagnostics, sources, json, err);
        }
        render(diagnostics, sources, json, err);
        out << "vendor/ matches yugo.lock\n";
        return 0;
    }
    ResolveSettings settings;
    settings.vendored = false;
    if (!resolve(project, command, sources, diagnostics, settings)) {
        return fail(diagnostics, sources, json, err);
    }
    std::optional<project::Lock> lock;
    std::string written;
    if (!read_lock(project, sources, diagnostics, lock, written)) {
        return fail(diagnostics, sources, json, err);
    }
    if (!prepare_build_sources(project, command, diagnostics)) {
        return fail(diagnostics, sources, json, err);
    }
    for (const auto& source : project.manifest.source_dependencies) {
        if (source.url.empty()) {
            continue;
        }
        auto destination = vendor / "sources" / source.name;
        std::error_code ec;
        std::filesystem::create_directories(destination.parent_path(), ec);
        TempDirectory stage(destination.parent_path(), ".source-");
        if (!copy_tree(project.source_paths.at(source.name), stage.path() / source.name, error,
                       128 << 20)) {
            diagnostics.error("E0565", source.span, error);
            return fail(diagnostics, sources, json, err);
        }
        std::filesystem::remove_all(destination, ec);
        if (!ec) {
            std::filesystem::rename(stage.path() / source.name, destination, ec);
        }
        if (ec) {
            diagnostics.error("E0565", source.span, ec.message());
            return fail(diagnostics, sources, json, err);
        }
    }
    std::map<std::string, const project::LockedPackage*> locked;
    for (const auto& package : lock->packages) {
        locked.emplace(package.id, &package);
    }
    std::vector<project::VendoredPackage> packages;
    std::set<std::string> directories;
    for (size_t i = 1; i < project.graph.packages.size(); ++i) {
        const auto& node = project.graph.packages[i];
        auto found = locked.find(node.lock_id);
        if (found == locked.end() || found->second->source.starts_with("path+")) {
            continue;
        }
        auto directory = node.name + "@" + node.version.text();
        if (!directories.insert(directory).second) {
            directory += "~" + sha256_hex(node.lock_id).substr(0, 8);
            directories.insert(directory);
        }
        std::error_code ec;
        std::filesystem::remove_all(vendor / directory, ec);
        if (!copy_tree(node.root, vendor / directory, error)) {
            diagnostics.error("E0002", {}, error);
            return fail(diagnostics, sources, json, err);
        }
        packages.push_back({node.lock_id, directory, found->second->tree});
    }
    if (auto previous = project::read_vendor_manifest(vendor, error)) {
        for (const auto& package : *previous) {
            if (!directories.contains(package.directory)) {
                std::error_code ec;
                std::filesystem::remove_all(vendor / package.directory, ec);
            }
        }
    }
    std::error_code ec;
    std::filesystem::create_directories(vendor, ec);
    if (!write_file_atomic(vendor / "yugo-vendor.toml", project::vendor_manifest_text(packages),
                           error)) {
        diagnostics.error("E0002", {}, error);
        return fail(diagnostics, sources, json, err);
    }
    render(diagnostics, sources, json, err);
    out << "Vendored " << packages.size() << (packages.size() == 1 ? " package" : " packages")
        << " into vendor/\n";
    return 0;
}
}
