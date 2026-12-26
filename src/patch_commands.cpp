#include "commands.h"
#include "project/patches.h"

#include <algorithm>

namespace yugo {
namespace {
namespace fs = std::filesystem;
const project::PackageNode* direct_package(const Project& project, std::string_view alias) {
    const auto& root = project.graph.packages.front();
    for (auto* edges : {&root.dependencies, &root.dev_dependencies, &root.build_dependencies}) {
        for (const auto& [name, index] : *edges) {
            if (name == alias) {
                return &project.graph.packages[index];
            }
        }
    }
    return nullptr;
}

bool write_initial(const Project& project, const Command& command, Sources& sources,
                   Diagnostics& diagnostics) {
    const auto& alias = command.positional[1];
    auto* node = direct_package(project, alias);
    if (!node || !project::patchable_dependency(project.manifest, alias, *node)) {
        diagnostics.error("E0566", {},
                          "expected '" + alias +
                              "' to name a direct Yugo package without a replacement");
        return false;
    }
    auto text = project::initial_patch(node->root, command.patch_module, command.patch_function,
                                       command.patch_operation, sources, diagnostics);
    if (!text) {
        return false;
    }
    return project::publish_patch(project.manifest.root, command.patch_output, *text, diagnostics);
}

bool show_diff(const fs::path& upstream, const fs::path& effective, bool local, bool native,
               Diagnostics& diagnostics, std::ostream& out) {
    ProcessOptions options;
    options.input = std::string_view{};
    options.inherit_only = std::vector<std::string>{"PATH", "TMPDIR", "SystemRoot"};
    options.environment = {
        {"GIT_CONFIG_NOSYSTEM", "1"}, {"GIT_CONFIG_GLOBAL", "/dev/null"}, {"LC_ALL", "C"}};
    TempDirectory temp;
    options.directory = fs::canonical(temp.path());
    options.environment.emplace_back("GIT_CEILING_DIRECTORIES",
                                     options.directory.parent_path().string());
    auto before = fs::absolute(upstream).string(), after = fs::absolute(effective).string();
    if (local) {
        // Diff against the same files as the snapshot. Never send .git,
        // build artifacts or local settings to git diff --no-index.
        before = (options.directory / "before").string();
        fs::create_directory(before);
        std::string error;
        if (!project::inspect_checkout(upstream, native, before, nullptr, error)) {
            diagnostics.error("E0567", {}, "cannot show patch diff: " + error);
            return false;
        }
    }
    auto diff = run_process({process_environment("YUGO_GIT").value_or("git"), "diff", "--no-index",
                             "--no-color", "--no-ext-diff", "--no-textconv", "--no-renames", "--",
                             before, after},
                            options);
    if (!diff.ok() &&
        (diff.exit_code != 1 || diff.timed_out || !diff.error.empty() || diff.signal)) {
        diagnostics.error("E0567", {},
                          "cannot show patch diff: " + diff.error + diff.err.substr(0, 4096));
        return false;
    }
    // Only strip temporary directory prefixes from Git headers, never from hunk contents.
    std::string_view remaining = diff.out;
    while (!remaining.empty()) {
        auto end = remaining.find('\n');
        std::string line(remaining.substr(0, end));
        if (line.starts_with("diff --git ") || line.starts_with("--- ") ||
            line.starts_with("+++ ")) {
            for (const auto& prefix : {before, after}) {
                size_t pos = 0;
                while ((pos = line.find(prefix + "/", pos)) != std::string::npos) {
                    line.replace(pos, prefix.size() + 1, "/");
                    ++pos;
                }
            }
        }
        out << line << "\n";
        remaining.remove_prefix(end == remaining.npos ? remaining.size() : end + 1);
    }
    return true;
}
} // namespace

int patch_command(Project& project, const Command& command, Sources& sources,
                  Diagnostics& diagnostics, std::ostream& out, std::ostream& err) {
    const auto& operation = command.positional.front();
    try {
        if (operation == "init") {
            if (write_initial(project, command, sources, diagnostics)) {
                out << "Created " << command.patch_output << ". Add it to patches in yugo.toml.\n";
            }
        } else if (operation == "check") {
            out << "All dependency patches apply\n";
        } else {
            std::set<fs::path> shown;
            auto display = [&](const std::string& name, const std::string& revision,
                               const std::vector<project::PatchFile>& patches,
                               const fs::path& upstream, const fs::path& effective, bool local,
                               bool native) {
                if (operation == "list") {
                    out << name << " " << revision << "\n";
                    for (const auto& patch : patches) {
                        out << "  " << patch.path << "\n";
                    }
                } else if (shown.insert(effective).second && !diagnostics.has_errors()) {
                    show_diff(upstream, effective, local, native, diagnostics, out);
                }
            };
            for (const auto& dependency : project.manifest.dependencies) {
                if (!dependency.patches.empty()) {
                    auto* node = direct_package(project, dependency.alias);
                    if (node) {
                        auto revision = node->version.text();
                        for (const auto& package : project.lock->packages) {
                            if (package.id == node->lock_id) {
                                revision +=
                                    " " + (package.source.starts_with("path+") ? package.source
                                           : package.commit.empty()            ? package.sha256
                                                                               : package.commit);
                                break;
                            }
                        }
                        display(dependency.alias, revision, dependency.patches, node->upstream,
                                node->root, dependency.kind == project::SourceKind::Path, false);
                    }
                }
            }
            for (const auto& source : project.manifest.source_dependencies) {
                if (!source.patches.empty()) {
                    display(source.name,
                            source.path.empty() ? source.sha256 : "path+" + source.path,
                            source.patches, project.source_upstreams.at(source.name),
                            project.source_paths.at(source.name), !source.path.empty(), true);
                }
            }
        }
    } catch (const std::exception& e) {
        diagnostics.error("E0567", {}, e.what());
    }
    render(diagnostics, sources, command.options.json, err);
    return diagnostics.has_errors() ? 1 : 0;
}
} // namespace yugo
