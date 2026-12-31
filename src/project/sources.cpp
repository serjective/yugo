#include "yugo/frontend.h"
#include "yugo/project.h"

#include <algorithm>

namespace yugo::project {
bool test_source(std::string_view name) {
    return test_source_name(name);
}

namespace fs = std::filesystem;
namespace {
constexpr size_t max_depth = 64, max_directories = 16384;

std::optional<PackageSources> recursive_sources(const fs::path& src, std::string& error,
                                                bool require_root, const SourceLayout& layout,
                                                SourceSpan* problem) {
    PackageSources result;
    result.modules.emplace_back();
    result.roots.emplace(src, 0);
    result.locations.push_back({src, false});
    std::error_code ec;
    auto status = fs::symlink_status(src, ec);
    if (!require_root && layout.modules.empty() && status.type() == fs::file_type::not_found) {
        return result;
    }
    if (!fs::is_directory(status)) {
        error = "expected a non-symlink src/ directory at " + src.string();
        return {};
    }
    result.modules.front().directory = src;
    // The map's order also determines the stable order of named modules.
    for (const auto& [name, span] : layout.modules) {
        auto relative = name;
        std::replace(relative.begin(), relative.end(), '.', '/');
        auto path = src / relative;
        result.roots.emplace(path, result.modules.size());
        auto& module = result.modules.emplace_back();
        module.name = name;
        module.directory = std::move(path);
    }
    struct Directory {
        fs::path path;
        size_t owner, depth;
    };
    std::vector<Directory> pending{{src, 0, 0}};
    size_t files = 0;
    for (size_t next = 0; next < pending.size(); ++next) {
        auto current = std::move(pending[next]);
        auto listing = list_source_directory(current.path, error);
        if (!listing) {
            return {};
        }
        if (current.depth == max_depth && !listing->children.empty()) {
            error = "recursive source directory exceeds 64 levels below src/: " +
                    (current.path / listing->children.front()).string();
            return {};
        }
        if (pending.size() - 1 + listing->children.size() > max_directories) {
            error = "src/ has more than 16384 directories";
            return {};
        }
        for (const auto& name : listing->children) {
            auto path = current.path / name;
            auto root = result.roots.find(path);
            auto owner = root == result.roots.end() ? current.owner : root->second;
            pending.push_back({std::move(path), owner, current.depth + 1});
        }
        files += listing->files.size();
        if (files > 16384) {
            error = "src/ has more than 16384 source files";
            return {};
        }
        auto& module = result.modules[current.owner];
        for (const auto& name : listing->files) {
            (test_source(name) ? module.test_files : module.files).push_back(current.path / name);
        }
        module.directories.push_back(std::move(*listing));
    }
    for (auto& module : result.modules) {
        if (!module.name.empty() && module.files.empty() && module.test_files.empty()) {
            if (problem) {
                *problem = layout.modules.at(module.name);
            }
            error = "source module '" + module.name + "' " +
                    (module.directories.empty() ? "has no directory at "
                                                : "owns no .yugo files under ") +
                    module.directory.string();
            return {};
        }
        // Compare file names the same way as editor overlays. Component-wise
        // path ordering would put a/b.yugo before a.yugo.
        auto by_path = [](const fs::path& a, const fs::path& b) { return a.native() < b.native(); };
        std::sort(module.files.begin(), module.files.end(), by_path);
        std::sort(module.test_files.begin(), module.test_files.end(), by_path);
    }
    if (require_root && result.modules.front().files.empty()) {
        error = "the package's root module owns no ordinary .yugo files under src/";
        return {};
    }
    return result;
}

std::optional<PackageSources> directory_sources(const fs::path& root, std::string& error,
                                                bool require_root) {
    std::error_code ec;
    auto src = root / "src";
    if (!std::filesystem::is_directory(src, ec)) {
        error = "the package has no src/ directory (" + src.string() + ")";
        return std::nullopt;
    }
    PackageSources result;
    result.locations.push_back({src, false});
    ModuleFiles root_module;
    root_module.directory = src;
    std::vector<std::filesystem::path> directories;
    auto add = [](ModuleFiles& module, const std::filesystem::path& path) {
        (test_source(path.filename().string()) ? module.test_files : module.files).push_back(path);
    };
    auto member = [](ModuleFiles& module, const std::filesystem::directory_entry& entry,
                     std::error_code& ec) {
        if (entry.path().extension() == ".yugo" && entry.is_regular_file(ec)) {
            module.members.push_back(entry.path().filename().string());
        }
    };
    for (std::filesystem::directory_iterator it(src, ec), end; !ec && it != end; it.increment(ec)) {
        const auto& path = it->path();
        auto name = path.filename().string();
        member(root_module, *it, ec);
        if (name.starts_with('.')) {
            continue;
        }
        if (it->is_directory(ec)) {
            directories.push_back(path);
        } else if (path.extension() == ".yugo" && it->is_regular_file(ec)) {
            add(root_module, path);
        }
    }
    if (ec) {
        error = "cannot list " + src.string() + ": " + ec.message();
        return std::nullopt;
    }
    if (root_module.files.empty() && require_root) {
        error = "src/ has no .yugo files for the package's root module";
        return std::nullopt;
    }
    std::sort(root_module.files.begin(), root_module.files.end());
    std::sort(root_module.test_files.begin(), root_module.test_files.end());
    std::sort(root_module.members.begin(), root_module.members.end());
    result.modules.push_back(std::move(root_module));
    constexpr size_t max_module_depth = 8;
    struct Directory {
        std::filesystem::path path;
        std::string name, display;
        size_t depth = 1;
        bool valid = true;
    };
    std::sort(directories.begin(), directories.end());
    std::vector<Directory> pending;
    for (const auto& directory : directories) {
        auto name = directory.filename().string();
        pending.push_back({directory, name, name, 1, valid_package_name(name)});
    }
    for (size_t next = 0; next < pending.size(); ++next) {
        if (next == max_directories) {
            error = "src/ has more than " + std::to_string(max_directories) + " directories";
            return std::nullopt;
        }
        auto directory = pending[next];
        ModuleFiles module;
        module.name = directory.name;
        module.directory = directory.path;
        std::vector<std::filesystem::path> children;
        for (std::filesystem::directory_iterator it(directory.path, ec), end; !ec && it != end;
             it.increment(ec)) {
            const auto& path = it->path();
            member(module, *it, ec);
            if (path.filename().string().starts_with('.')) {
                continue;
            }
            if (it->is_directory(ec)) {
                if (directory.depth <= max_module_depth) {
                    children.push_back(path);
                }
            } else if (path.extension() == ".yugo" && it->is_regular_file(ec)) {
                add(module, path);
            }
        }
        if (ec) {
            error = "cannot list " + directory.path.string() + ": " + ec.message();
            return std::nullopt;
        }
        std::sort(children.begin(), children.end());
        for (const auto& child : children) {
            auto part = child.filename().string();
            pending.push_back({child, directory.name + "." + part, directory.display + "/" + part,
                               directory.depth + 1, directory.valid && valid_package_name(part)});
        }
        if (module.files.empty() && module.test_files.empty()) {
            std::sort(module.members.begin(), module.members.end());
            result.groups.push_back({directory.path.string(), std::move(module.members)});
            continue;
        }
        if (!directory.valid) {
            error = "src/" + directory.display +
                    "/ is not a valid module name (use ASCII identifiers for its directories)";
            return std::nullopt;
        }
        if (directory.depth > max_module_depth) {
            error = "src/" + directory.display + "/ nests a module more than " +
                    std::to_string(max_module_depth) + " levels deep";
            return std::nullopt;
        }
        if (auto problem = module_path_problem(directory.name); !problem.empty()) {
            error = "src/" + directory.display + "/: " + problem;
            return std::nullopt;
        }
        auto first = directory.name.substr(0, directory.name.find('.'));
        if (reserved_package_name(first)) {
            error =
                "src/" + first + "/ uses a name reserved for the compiler and the standard library";
            return std::nullopt;
        }
        std::sort(module.files.begin(), module.files.end());
        std::sort(module.test_files.begin(), module.test_files.end());
        std::sort(module.members.begin(), module.members.end());
        result.modules.push_back(std::move(module));
    }
    std::sort(result.modules.begin() + 1, result.modules.end(),
              [](const auto& a, const auto& b) { return a.name < b.name; });
    return result;
}
} // namespace

std::optional<size_t> PackageSources::owner(const fs::path& file) const {
    if (roots.empty() || file.extension() != ".yugo") {
        return {};
    }
    auto path = file.lexically_normal();
    auto relative = path.lexically_relative(roots.begin()->first);
    if (relative.empty() ||
        std::any_of(relative.begin(), relative.end(),
                    [](const auto& part) { return part.string().starts_with('.'); }) ||
        std::distance(relative.begin(), relative.end()) > static_cast<ptrdiff_t>(max_depth + 1)) {
        return {};
    }
    for (auto parent = path.parent_path(); !parent.empty(); parent = parent.parent_path()) {
        if (auto it = roots.find(parent); it != roots.end()) {
            return it->second;
        }
        if (parent == parent.root_path()) {
            break;
        }
    }
    return {};
}

std::optional<PackageSources> list_sources(const fs::path& root, std::string& error,
                                           bool require_root, const SourceLayout& layout,
                                           SourceSpan* problem) {
    if (problem) {
        *problem = layout.span;
    }
    auto listed = layout.recursive ? recursive_sources((root / "src").lexically_normal(), error,
                                                       require_root, layout, problem)
                                   : directory_sources(root, error, require_root);
    if (!listed) {
        return {};
    }
    auto& result = *listed;
    std::error_code ec;
    auto tests = root / "tests";
    if (std::filesystem::is_directory(tests, ec)) {
        for (std::filesystem::directory_iterator it(tests, ec), end; !ec && it != end;
             it.increment(ec)) {
            if (it->path().extension() == ".yugo" && it->is_regular_file(ec)) {
                result.integration_tests.push_back(it->path());
            }
        }
        if (ec) {
            error = "cannot list " + tests.string() + ": " + ec.message();
            return std::nullopt;
        }
        std::sort(result.integration_tests.begin(), result.integration_tests.end());
    }
    return listed;
}

std::optional<PackageSources> list_tool_sources(const fs::path& root, std::string& error) {
    std::error_code ec;
    auto path = root / "yugo.toml";
    if (!fs::exists(path, ec) && !ec) {
        return list_sources(root, error, false);
    }
    Sources sources;
    Diagnostics diagnostics;
    auto manifest = read_manifest(path, ManifestRole::Dependency, sources, diagnostics);
    if (!manifest) {
        error = diagnostics.render_text(sources);
        return {};
    }
    return list_sources(root, error, false, manifest->layout);
}
}
