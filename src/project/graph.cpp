#include "yugo/project.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <map>
#include <set>

namespace yugo::project {
namespace {
ModuleLoadResult read_module(const std::vector<std::filesystem::path>& files,
                             const std::vector<std::filesystem::path>& test_files, bool tests,
                             const std::filesystem::path& directory = {},
                             const std::vector<std::string>& members = {}) {
    ModuleLoadResult result;
    if (!directory.empty()) {
        std::error_code ec;
        auto canonical = std::filesystem::canonical(directory, ec);
        result.origin.directory = ec ? directory.string() : canonical.string();
        result.origin.members = members;
    }
    auto add = [&](const std::filesystem::path& path) {
        std::string error;
        auto text = read_file(path, error);
        if (!text) {
            if (result.error.empty()) {
                result.error = error;
            }
            return;
        }
        std::error_code ec;
        auto canonical = std::filesystem::canonical(path, ec);
        result.files.push_back({ec ? path.string() : canonical.string(), std::move(*text)});
    };
    for (const auto& path : files) {
        add(path);
    }
    if (tests) {
        for (const auto& path : test_files) {
            add(path);
        }
    }
    return result;
}

ModuleLoadResult read_package_module(const PackageNode& package, const ModuleFiles& module,
                                     bool tests) {
    auto result =
        read_module(module.files, module.test_files, tests, module.directory, module.members);
    if (package.sources.recursive()) {
        result.origin.directories = module.directories;
        result.origin.layout_manifest = (package.root / "yugo.toml").string();
    }
    return result;
}
}

void assign_keys(PackageGraph& graph) {
    if (graph.packages.empty()) {
        return;
    }
    auto& root = graph.packages[0];
    root.key = root.name;
    std::set<std::string> taken{root.name};
    for (const auto& unit : root.ffi) {
        taken.insert(unit.name);
    }
    for (const auto& module : root.sources.modules) {
        if (!module.name.empty()) {
            taken.insert(module.name);
        }
    }
    std::map<std::string, std::vector<uint32_t>> by_name;
    for (uint32_t i = 1; i < graph.packages.size(); ++i) {
        by_name[graph.packages[i].name].push_back(i);
    }
    for (const auto& [name, packages] : by_name) {
        if (packages.size() == 1 && !taken.contains(name)) {
            graph.packages[packages[0]].key = name;
            continue;
        }
        std::map<std::string, std::vector<uint32_t>> by_line;
        for (auto i : packages) {
            by_line[name + "@" + Line::of(graph.packages[i].version).key()].push_back(i);
        }
        for (const auto& [line_key, same_line] : by_line) {
            for (auto i : same_line) {
                auto& package = graph.packages[i];
                package.key = same_line.size() == 1
                                  ? line_key
                                  : line_key + "~" + sha256_hex(package.identity).substr(0, 8);
            }
        }
    }
}

ModuleResolver::ModuleResolver(const PackageGraph& graph, Build build, StandardLoader standard)
    : graph_(graph), build_(build), standard_(std::move(standard)) {
    for (uint32_t p = 0; p < graph_.packages.size(); ++p) {
        const auto& package = graph_.packages[p];
        for (size_t m = 0; m < package.sources.modules.size(); ++m) {
            const auto& module = package.sources.modules[m];
            std::string key = module.name.empty() ? package.key
                              : p == 0            ? module.name
                                                  : package.key + "/" + module.name;
            modules_.emplace(std::move(key), Module{p, m});
        }
    }
}

std::string ModuleResolver::root_name() const {
    return build_ == Build::IntegrationTests ? "tests" : graph_.packages[0].key;
}
ScopeId ModuleResolver::root_scope() const {
    return build_ == Build::IntegrationTests
               ? ScopeId{static_cast<uint32_t>(graph_.packages.size() + 2)}
               : package_scope(0);
}
ModuleLoadResult ModuleResolver::root_files() const {
    const auto& root = graph_.packages[0];
    if (build_ == Build::IntegrationTests) {
        std::vector<std::string> members;
        for (const auto& file : root.sources.integration_tests) {
            members.push_back(file.filename().string());
        }
        return read_module(root.sources.integration_tests, {}, false, root.root / "tests", members);
    }
    return read_package_module(root, root.sources.modules.front(), build_ == Build::UnitTests);
}

ModuleResolution ModuleResolver::resolve(ScopeId scope, std::string_view name,
                                         bool test_file) const {
    ModuleResolution result;
    std::string requested(name);
    if (standard_module_name(name)) {
        result.key = requested;
        result.scope = ScopeId{1};
        return result;
    }
    if (scope == ScopeId{1}) {
        result.error = "the standard library has no module '" + requested + "'";
        return result;
    }
    bool integration = scope == ScopeId{static_cast<uint32_t>(graph_.packages.size() + 2)};
    uint32_t package = integration ? 0 : scope.value - 2;
    if (package >= graph_.packages.size()) {
        result.error = "unknown module scope";
        return result;
    }
    const auto& node = graph_.packages[package];
    const auto& sources = node.sources;
    auto relative = requested;
    std::replace(relative.begin(), relative.end(), '.', '/');
    bool top_level = requested.find('.') == std::string::npos;
    auto pass_directory = [&](const std::filesystem::path& location) {
        auto directory = (location / relative).string();
        auto group = std::find_if(sources.groups.begin(), sources.groups.end(),
                                  [&](const auto& item) { return item.path == directory; });
        if (group != sources.groups.end()) {
            result.passed.push_back(*group);
        } else {
            result.absent.push_back(std::move(directory));
        }
    };
    auto probe = [&](uint32_t upto) {
        // A folder under recursive src/ can only become a module by editing
        // the manifest. Only extra search roots have filesystem candidates.
        for (uint32_t i = sources.recursive() ? 1 : 0; i < sources.locations.size() && i < upto;
             ++i) {
            const auto& location = sources.locations[i];
            if (location.files && top_level) {
                result.absent.push_back((location.path / (requested + ".yugo")).string());
            }
            pass_directory(location.path);
        }
    };
    auto root_module = [&](uint32_t target) {
        if (!integration) {
            probe(UINT32_MAX);
        }
        result.key = graph_.packages[target].key;
        result.scope = package_scope(target);
        return result;
    };
    if (integration && name == node.name) {
        return root_module(0);
    }
    if (!integration) {
        for (const auto& module : node.sources.modules) {
            if (!module.name.empty() && module.name == name) {
                probe(module.location);
                // The other form beside it would make the import ambiguous.
                if (module.location < sources.locations.size() &&
                    sources.locations[module.location].files && top_level) {
                    const auto& location = sources.locations[module.location].path;
                    if (module.directory.empty()) {
                        pass_directory(location);
                    } else {
                        result.absent.push_back((location / (requested + ".yugo")).string());
                    }
                }
                result.key = package == 0 ? module.name : node.key + "/" + module.name;
                result.scope = scope;
                return result;
            }
        }
        if (name == node.name) {
            return root_module(package);
        }
    }
    for (const auto& [alias, target] : node.dependencies) {
        if (alias == name) {
            return root_module(target);
        }
    }
    // `json.lexer` would reach into the dependency `json`, whose modules are private.
    if (auto dot = requested.find('.'); dot != std::string::npos) {
        auto first = requested.substr(0, dot);
        bool package_name = integration && first == node.name;
        for (const auto& [alias, target] : node.dependencies) {
            package_name = package_name || alias == first;
        }
        for (const auto& [alias, target] : node.dev_dependencies) {
            package_name = package_name || (package == 0 && alias == first);
        }
        if (package_name) {
            result.error =
                "'" + first + "' is a package, and the modules inside a package are " + "private";
            result.notes = {"import '" + first + "'; its root module can make declarations of " +
                            "its other modules available with `public import`"};
            return result;
        }
    }
    if (package == 0) {
        for (const auto& [alias, target] : node.dev_dependencies) {
            if (alias != name) {
                continue;
            }
            if (integration || test_file) {
                return root_module(target);
            }
            result.code = "E0517";
            result.error = "it is a dev-dependency, available only to tests";
            result.notes = {"import it from a *.test.yugo file or from tests/, or move it to "
                            "[dependencies] in yugo.toml"};
            return result;
        }
    }
    if (integration) {
        result.error = "integration tests import the package ('" + node.name +
                       "'), its dependencies, its dev-dependencies and the standard library";
    } else if (package == 0) {
        result.error = "this package has no module or dependency named '" + requested + "'";
        auto directory = requested;
        std::replace(directory.begin(), directory.end(), '.', '/');
        if (sources.recursive()) {
            result.notes = {"folders share their enclosing module; use its declarations directly, "
                            "list '" +
                            requested +
                            "' in sources.modules for an independent module, "
                            "or declare a dependency in yugo.toml"};
        } else {
            result.notes = {"add src/" + directory +
                            "/ for an internal module, or declare a dependency in yugo.toml"};
        }
    } else {
        result.error = "package '" + node.name + "' " + node.version.text() +
                       " has no module or dependency named '" + requested + "'";
        result.notes = {"modules of other packages are private: only a package's root module "
                        "can be imported, under the name its dependent chooses"};
    }
    return result;
}

ModuleLoadResult ModuleResolver::load(std::string_view key) const {
    auto found = modules_.find(std::string(key));
    if (found == modules_.end()) {
        if (standard_module_name(key)) {
            return standard_(key);
        }
        return {{}, "no module has the key '" + std::string(key) + "'"};
    }
    const auto& package = graph_.packages[found->second.package];
    const auto& module = package.sources.modules[found->second.module];
    bool tests = build_ == Build::UnitTests && found->second.package == 0;
    return read_package_module(package, module, tests);
}

void ModuleResolver::configure(CompileOptions& options) const {
    options.module_name = root_name();
    options.root_scope = root_scope();
    options.resolve_module = [this](ScopeId scope, std::string_view name, bool test_file) {
        return resolve(scope, name, test_file);
    };
    options.load_module = [this](std::string_view key) { return load(key); };
    std::unordered_map<uint32_t, std::filesystem::path> resource_roots;
    for (uint32_t p = 0; p < graph_.packages.size(); ++p) {
        resource_roots.emplace(package_scope(p).value, graph_.packages[p].root);
    }
    options.load_resource = filesystem_resources(std::move(resource_roots));
    options.authority.clear();
    for (uint32_t p = 1; p < graph_.packages.size(); ++p) {
        if (graph_.packages[p].authority) {
            options.authority.emplace(package_scope(p).value, *graph_.packages[p].authority);
        }
    }
}
}
