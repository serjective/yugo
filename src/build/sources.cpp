#include "../commands.h"
#include "yugo/build/graph.h"
#include <algorithm>

namespace yugo {
bool prepare_build_sources(Project& project, const Command& command, Diagnostics& diagnostics) {
    if (!project.lock || (project.manifest.source_dependencies.empty() &&
                          project.lock->source_dependencies.empty())) {
        return true;
    }
    FileLock lock;
    std::string lock_error, written;
    auto directory = project.manifest.root / "build/.yugo";
    std::error_code ec;
    std::filesystem::create_directories(directory, ec);
    if (ec || !lock.acquire(directory / "package.lock", 30000, lock_error)) {
        diagnostics.error("E0565", {}, ec ? ec.message() : lock_error);
        return false;
    }
    Sources sources;
    if (!read_lock(project, sources, diagnostics, project.lock, written) || !project.lock) {
        return false;
    }
    std::vector<std::pair<std::string, std::string>> identities;
    std::unique_ptr<project::PackageIndex> index;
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
        std::string error;
        if (!write_file_atomic(project.manifest.root / "yugo.lock", project.lock->text(), error)) {
            diagnostics.error("E0565", {}, error);
            return false;
        }
    }
    return true;
}
}
