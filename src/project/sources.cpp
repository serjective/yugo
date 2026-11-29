#include "yugo/frontend.h"
#include "yugo/project.h"

#include <algorithm>

namespace yugo::project {
bool test_source(std::string_view name) {
    return test_source_name(name);
}

std::optional<PackageSources> list_sources(const std::filesystem::path& root, std::string& error,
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
    constexpr size_t max_depth = 8, max_directories = 16384;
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
                if (directory.depth <= max_depth) {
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
        if (directory.depth > max_depth) {
            error = "src/" + directory.display + "/ nests a module more than " +
                    std::to_string(max_depth) + " levels deep";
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
    return result;
}
}
