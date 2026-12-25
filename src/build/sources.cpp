#include "../commands.h"
#include "../project/patches.h"
#include <algorithm>

namespace yugo {
bool prepare_build_sources(Project& project, const Command& command, Sources& sources,
                           Diagnostics& diagnostics) {
    if (!project.lock || (project.manifest.source_dependencies.empty() &&
                          project.lock->source_dependencies.empty())) {
        return true;
    }
    std::vector<std::pair<std::string, std::string>> identities;
    std::unique_ptr<project::PackageIndex> index;
    std::erase_if(project.lock->patches, [&](const auto& item) {
        return item.first.starts_with("source:") &&
               std::none_of(project.manifest.source_dependencies.begin(),
                            project.manifest.source_dependencies.end(), [&](const auto& source) {
                                return !source.patches.empty() &&
                                       item.first == "source:" + source.name;
                            });
    });
    for (const auto& source : project.manifest.source_dependencies) {
        std::filesystem::path path;
        std::string identity, error;
        if (!source.path.empty()) {
            path =
                std::filesystem::absolute(project.manifest.root / source.path).lexically_normal();
            std::error_code ec;
            if (!std::filesystem::is_directory(path, ec)) {
                diagnostics.error("E0565", source.span,
                                  "source directory is missing: " + path.string());
                return false;
            }
            auto tree = project::tree_hash(path, error);
            if (!tree) {
                diagnostics.error("E0565", source.span, error);
                return false;
            }
            identity = "path:" + source.path + " " + *tree;
        } else {
            auto vendored = project.manifest.root / "vendor/sources" / source.name;
            std::error_code ec;
            if (std::filesystem::is_directory(vendored, ec) &&
                (command.name != "vendor" || command.verify)) {
                path = vendored;
                auto tree = project::tree_hash(path, error);
                if (!tree) {
                    diagnostics.error("E0565", source.span, error);
                    return false;
                }
                identity = "archive:" + source.sha256 + " " + *tree;
            } else {
                if (command.name == "vendor" && command.verify) {
                    diagnostics.error("E0532", source.span,
                                      "missing vendored sources for " + source.name);
                    return false;
                }
                if (!index) {
                    project::CacheOptions options;
                    auto cache = user_cache_directory(process_environment);
                    if (!cache) {
                        diagnostics.error("E0565", source.span, "no package cache directory");
                        return false;
                    }
                    options.directory = *cache;
                    options.offline =
                        command.offline || (command.name != "fetch" && command.name != "vendor");
                    options.curl = process_environment("YUGO_CURL").value_or("curl");
                    options.gzip = process_environment("YUGO_GZIP").value_or("gzip");
                    index = project::cache_index(options, diagnostics);
                }
                auto fetched = index->fetch_source_archive(source.url, source.sha256, error);
                if (!fetched) {
                    diagnostics.error("E0565", source.span,
                                      error +
                                          "; acquire native sources explicitly with yugoc fetch");
                    return false;
                }
                path = fetched->root;
                auto tree = project::tree_hash(path, error);
                if (!tree || *tree != fetched->tree) {
                    diagnostics.error("E0557", source.span,
                                      "cached native source files differ from their verified tree");
                    return false;
                }
                identity = "archive:" + source.sha256 + " " + *tree;
            }
        }
        auto old = std::find_if(project.lock->source_dependencies.begin(),
                                project.lock->source_dependencies.end(),
                                [&](const auto& entry) { return entry.first == source.name; });
        if (path == project.manifest.root / "vendor/sources" / source.name &&
            (old == project.lock->source_dependencies.end() || old->second != identity)) {
            diagnostics.error("E0557", source.span,
                              "vendored native source has no matching verified lock identity");
            return false;
        }
        if (old != project.lock->source_dependencies.end() && !source.url.empty() &&
            old->second.starts_with("archive:" + source.sha256 + " ") && old->second != identity) {
            diagnostics.error("E0557", source.span, "native source tree differs from yugo.lock");
            return false;
        }
        identities.emplace_back(source.name, identity);
        if (!source.patches.empty()) {
            auto effective = project::prepare_patches(
                project.manifest.root, path, identity.substr(identity.find(' ') + 1),
                "source:" + source.name, source.patches, command.locked, *project.lock, sources,
                diagnostics);
            if (!effective) {
                return false;
            }
            project.source_upstreams.emplace(source.name, path);
            path = *effective;
        }
        project.source_paths.emplace(source.name, path);
    }
    std::sort(identities.begin(), identities.end());
    auto previous = project.lock->source_dependencies;
    std::sort(previous.begin(), previous.end());
    if (identities != previous) {
        if (command.locked) {
            diagnostics.error(
                "E0531", {},
                "native source identities changed, and --locked forbids updating yugo.lock");
            return false;
        }
        project.lock->source_dependencies = std::move(identities);
    }
    return true;
}
}
