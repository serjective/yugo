#include "../commands.h"
#include "../project/patches.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include <algorithm>

namespace yugo {
namespace {
constexpr size_t max_override_bytes = 32 << 20;

std::filesystem::path override_file(const Project& project, std::string_view digest) {
    return project.manifest.root / "build/.yugo/overrides" / (std::string(digest) + ".json");
}
} // namespace

// Workers always resolve offline and locked. Give them the parent's exact selection
// without writing machine-specific paths or observed authority to the shared lock.
// The digest also distinguishes concurrent builds and participates in action keys.
bool save_build_overrides(Project& project, Diagnostics& diagnostics) {
    if (project.local.replacements.empty()) {
        return true;
    }
    auto paths = json::Value::object();
    for (const auto& [name, replacement] : project.local.replacements) {
        paths.set(name, replacement.path);
    }
    auto snapshot = json::Value::object();
    snapshot.set("replace", std::move(paths));
    snapshot.set("lock", project.lock->text());
    auto text = snapshot.dump();
    if (text.size() > max_override_bytes) {
        diagnostics.error("E0562", {}, "local build dependency snapshot exceeds 32 MiB");
        return false;
    }
    project.worker_overrides = sha256_hex(text);
    auto path = override_file(project, project.worker_overrides);
    std::error_code ec;
    std::string error;
    if (std::filesystem::is_regular_file(path, ec) &&
        read_file(path, error, max_override_bytes) == text) {
        return true;
    }
    std::filesystem::create_directories(path.parent_path(), ec);
    if (ec || !write_file_atomic(path, text, error)) {
        diagnostics.error("E0562", {}, ec ? ec.message() : error);
        return false;
    }
    return true;
}

bool load_build_overrides(Project& project, std::string_view digest, Sources& sources,
                          Diagnostics& diagnostics) {
    auto invalid = [&] {
        diagnostics.error("E0562", {},
                          "invalid local build dependency snapshot; rebuild the project");
        return false;
    };
    if (digest.size() != 64 || digest.find_first_not_of("0123456789abcdef") != digest.npos) {
        return invalid();
    }
    auto path = override_file(project, digest);
    std::string error;
    auto text = read_file(path, error, max_override_bytes);
    if (!text || sha256_hex(*text) != digest) {
        return invalid();
    }
    auto snapshot = json::parse(*text, {max_override_bytes, 4}).value;
    auto paths = snapshot ? snapshot->find("replace") : nullptr;
    auto lock = snapshot ? snapshot->string_field("lock") : std::nullopt;
    if (!paths || !paths->is_object() || !paths->size() || !lock) {
        return invalid();
    }
    for (const auto& [name, value] : paths->members()) {
        if (!value.is_string()) {
            return invalid();
        }
        project.local.replacements.emplace(name, project::LocalReplacement{value.string(), {}});
    }
    project.worker_overrides = digest;
    auto file = sources.add(path.string(), std::string(*lock));
    project.lock = project::parse_lock(sources, file, diagnostics);
    return project.lock && project::apply_local_replacements(
                               project.manifest, project.local.replacements, diagnostics);
}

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
        std::optional<std::string> verified_base;
        if (!source.path.empty()) {
            path =
                std::filesystem::absolute(project.manifest.root / source.path).lexically_normal();
            std::error_code ec;
            if (!std::filesystem::is_directory(path, ec)) {
                diagnostics.error("E0565", source.span,
                                  "source directory is missing: " + path.string());
                return false;
            }
            // Patched checkouts are hashed over the exact filtered source
            // selection by prepare_patches below.
            if (source.patches.empty()) {
                auto tree = project::tree_hash(path, error);
                if (!tree) {
                    diagnostics.error("E0565", source.span, error);
                    return false;
                }
                identity = "path:" + source.path + " " + *tree;
            }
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
                verified_base = std::move(tree);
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
                verified_base = std::move(tree);
            }
            identity = "archive:" + source.sha256 + " " + *verified_base;
        }
        auto old = std::find_if(project.lock->source_dependencies.begin(),
                                project.lock->source_dependencies.end(),
                                [&](const auto& entry) { return entry.first == source.name; });
        // Only archive inputs use the vendor lock identity. A declared local
        // path may happen to use this directory layout, even on its first build.
        if (!source.url.empty() && path == project.manifest.root / "vendor/sources" / source.name &&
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
        if (!source.patches.empty()) {
            auto id = "source:" + source.name;
            auto effective = project::prepare_patches(project.manifest.root, path, verified_base,
                                                      id, source.patches, command.locked,
                                                      *project.lock, sources, diagnostics);
            if (!effective) {
                return false;
            }
            if (!source.path.empty()) {
                identity = "path:" + source.path + " " + project.lock->patches.at(id).base;
            }
            project.source_upstreams.emplace(source.name, path);
            path = *effective;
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
    }
    return true;
}
}
