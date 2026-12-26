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
    if (!node || node->identity.starts_with("path:")) {
        diagnostics.error("E0566", {},
                          "expected a direct Git or archive package named '" + alias + "'");
        return false;
    }
    if (project::forbidden_patch_path(command.patch_output)) {
        diagnostics.error("E0566", {}, "use a project-relative output path");
        return false;
    }
    auto text = project::initial_patch(node->root, command.patch_module, command.patch_function,
                                       command.patch_operation, sources, diagnostics);
    if (!text) {
        return false;
    }
    auto path = project.manifest.root;
    for (const auto& part : fs::path(command.patch_output)) {
        path /= part;
        if (fs::is_symlink(path)) {
            diagnostics.error("E0566", {}, "patch output cannot follow a symbolic link");
            return false;
        }
    }
    fs::create_directories(path.parent_path());
    // An exclusive link publishes a complete new file and cannot overwrite another author.
    TempDirectory stage(path.parent_path(), ".init-");
    auto file = stage.path() / "new";
    std::string error;
    if (!write_file(file, *text, error)) {
        diagnostics.error("E0002", {}, error);
        return false;
    }
    std::error_code ec;
    fs::create_hard_link(file, path, ec);
    if (ec) {
        diagnostics.error("E0002", {},
                          "cannot create " + command.patch_output + ": " + ec.message());
        return false;
    }
    return true;
}

bool show_diff(const fs::path& upstream, const fs::path& effective, Diagnostics& diagnostics,
               std::ostream& out) {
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
                               const fs::path& upstream, const fs::path& effective) {
                if (operation == "list") {
                    out << name << " " << revision << "\n";
                    for (const auto& patch : patches) {
                        out << "  " << patch.path << "\n";
                    }
                } else if (shown.insert(effective).second && !diagnostics.has_errors()) {
                    show_diff(upstream, effective, diagnostics, out);
                }
            };
            for (const auto& dependency : project.manifest.dependencies) {
                if (!dependency.patches.empty()) {
                    auto* node = direct_package(project, dependency.alias);
                    if (node) {
                        auto revision = node->version.text();
                        for (const auto& package : project.lock->packages) {
                            if (package.id == node->lock_id) {
                                revision += " " + (package.commit.empty() ? package.sha256
                                                                          : package.commit);
                                break;
                            }
                        }
                        display(dependency.alias, revision, dependency.patches, node->upstream,
                                node->root);
                    }
                }
            }
            for (const auto& source : project.manifest.source_dependencies) {
                if (!source.patches.empty()) {
                    display(source.name, source.sha256, source.patches,
                            project.source_upstreams.at(source.name),
                            project.source_paths.at(source.name));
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
