#include "yugo/dependencies.h"
#include "yugo/json.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <array>
#include <filesystem>
#include <fstream>
#include <map>
#include <unordered_map>

namespace yugo {
std::string_view dependency_role_name(DependencyRole role) {
    switch (role) {
    case DependencyRole::Root:
        return "root";
    case DependencyRole::Module:
        return "module";
    case DependencyRole::Asset:
        return "asset";
    case DependencyRole::LinkObject:
        return "link-object";
    case DependencyRole::LinkerScript:
        return "linker-script";
    case DependencyRole::Runtime:
        return "runtime";
    case DependencyRole::Linker:
        return "linker";
    case DependencyRole::Other:
        break;
    }
    return "other";
}
namespace {
std::string normal_path(std::string_view path) {
    std::error_code ec;
    auto result = std::filesystem::weakly_canonical(std::filesystem::path(path), ec);
    if (ec) {
        ec.clear();
        result = std::filesystem::absolute(std::filesystem::path(path), ec).lexically_normal();
    }
    return result.string();
}
bool regular_file(const std::string& path) {
    std::error_code ec;
    return std::filesystem::is_regular_file(path, ec);
}
std::string file_digest(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        return {};
    }
    Sha256 hasher;
    std::array<char, 65536> buffer;
    while (in) {
        in.read(buffer.data(), buffer.size());
        hasher.update(std::string_view(buffer.data(), static_cast<size_t>(in.gcount())));
    }
    if (in.bad()) {
        return {};
    }
    return hex_digest(hasher.finish());
}
bool source_role(DependencyRole role) {
    return role == DependencyRole::Root || role == DependencyRole::Module ||
           role == DependencyRole::Other;
}
std::string make_escaped(std::string_view path) {
    std::string result;
    for (char ch : path) {
        if (ch == ' ' || ch == '#') {
            result += '\\';
        } else if (ch == '$') {
            result += '$';
        }
        result += ch;
    }
    return result;
}
}

Dependencies collect_dependencies(const Compilation& c, const LinkInputs& link, bool hash) {
    Dependencies result;
    // Modules: every source module but the unused slot 0; the root module is index 0.
    std::vector<uint32_t> module_index(c.source_modules.size(), no_dependency_module);
    std::unordered_map<uint32_t, uint32_t> module_of_file;
    for (uint32_t id = 1; id < c.source_modules.size(); ++id) {
        const auto& source = c.source_modules[id];
        module_index[id] = static_cast<uint32_t>(result.modules.size());
        DependencyModule module;
        module.name = source.name;
        if (!source.origin.directory.empty()) {
            module.directory = normal_path(source.origin.directory);
        }
        result.modules.push_back(std::move(module));
        for (auto file : source.files) {
            module_of_file.emplace(file.value, module_index[id]);
        }
    }
    for (uint32_t id = 1; id < c.source_modules.size(); ++id) {
        auto& imports = result.modules[module_index[id]].imports;
        for (const auto& import : c.source_modules[id].imports) {
            if (import.target.value < module_index.size() &&
                module_index[import.target.value] != no_dependency_module) {
                imports.push_back(module_index[import.target.value]);
            }
        }
        std::sort(imports.begin(), imports.end());
        imports.erase(std::unique(imports.begin(), imports.end()), imports.end());
    }
    std::unordered_map<std::string, uint32_t> file_index;
    auto add_file = [&](std::string path, DependencyRole role, uint32_t module,
                        std::string digest) {
        auto [found, inserted] =
            file_index.emplace(path, static_cast<uint32_t>(result.files.size()));
        if (inserted) {
            result.files.push_back({std::move(path), role, module, std::move(digest)});
        }
        return found->second;
    };
    for (uint32_t id = 1; id <= c.sources.size(); ++id) {
        const auto& file = c.sources.file(FileId{id});
        if (file.name.empty() || file.name.front() == '<') {
            continue;
        }
        auto found = module_of_file.find(id);
        auto module = found == module_of_file.end() ? no_dependency_module : found->second;
        auto role = module == no_dependency_module ? DependencyRole::Other
                    : module == 0                  ? DependencyRole::Root
                                                   : DependencyRole::Module;
        auto index = add_file(file.name, role, module, hash ? sha256_hex(file.text) : "");
        if (module != no_dependency_module) {
            result.modules[module].files.push_back(index);
        }
    }
    std::map<std::string, DependencyDirectory> directories;
    std::vector<std::string> absent;
    for (const auto& source : c.source_modules) {
        const auto& origin = source.origin;
        if (!origin.layout_manifest.empty()) {
            result.recursive = true;
            auto path = normal_path(origin.layout_manifest);
            if (!file_index.contains(path)) {
                add_file(path, DependencyRole::Other, no_dependency_module,
                         hash ? file_digest(path) : "");
            }
        }
        if (!origin.directories.empty()) {
            for (const auto& directory : origin.directories) {
                auto& entry = directories[normal_path(directory.path)];
                entry.members = directory.files;
                entry.children = directory.children;
                entry.module = true;
            }
        } else if (!origin.directory.empty()) {
            auto& entry = directories[normal_path(origin.directory)];
            entry.members = origin.members;
            entry.module = true;
        }
        for (const auto& passed : origin.passed) {
            auto [entry, inserted] = directories.try_emplace(normal_path(passed.path));
            if (inserted) {
                entry->second.members = passed.members;
            }
        }
        for (const auto& path : origin.absent) {
            absent.push_back(normal_path(path));
        }
    }
    for (const auto& entry : c.resources.entries) {
        if (!entry.attempted) {
            continue;
        }
        const auto& loaded = entry.loaded;
        bool read = loaded.error.empty() && !loaded.digest.empty();
        for (const auto& path : loaded.dependencies) {
            if (read || regular_file(path)) {
                add_file(path, DependencyRole::Asset, no_dependency_module,
                         hash && read ? loaded.digest : "");
            } else {
                absent.push_back(normal_path(path));
            }
        }
    }
    auto add_link = [&](std::string_view value, DependencyRole role) {
        auto path = std::string(value.starts_with('@') ? value.substr(1) : value);
        if (path.empty() || path.starts_with('-') || !regular_file(path)) {
            return;
        }
        auto normal = normal_path(path);
        auto digest = hash ? file_digest(normal) : std::string();
        add_file(std::move(normal), role, no_dependency_module, std::move(digest));
    };
    if (!c.options.runtime_profile_file.empty()) {
        add_file(normal_path(c.options.runtime_profile_file), DependencyRole::Runtime,
                 no_dependency_module, hash ? c.runtime_profile_digest : "");
    }
    add_link(link.linker, DependencyRole::Linker);
    add_link(link.device_assembler, DependencyRole::Other);
    add_link(link.linker_script, DependencyRole::LinkerScript);
    for (const auto& object : link.objects) {
        add_link(object, DependencyRole::LinkObject);
    }
    for (const auto& runtime : link.runtimes) {
        add_link(runtime, DependencyRole::Runtime);
    }
    for (auto& [path, entry] : directories) {
        if (!file_index.contains(path)) {
            entry.path = path;
            result.directories.push_back(std::move(entry));
        }
    }
    std::sort(absent.begin(), absent.end());
    absent.erase(std::unique(absent.begin(), absent.end()), absent.end());
    std::erase_if(absent, [&](const std::string& path) {
        return file_index.contains(path) || directories.contains(path);
    });
    result.absent = std::move(absent);
    return result;
}

std::string make_rule(const Dependencies& dependencies, std::string_view target, bool phony) {
    // The order of earlier releases: sources, module directories, then assets and link inputs.
    std::vector<std::string_view> listed;
    for (const auto& file : dependencies.files) {
        if (source_role(file.role)) {
            listed.push_back(file.path);
        }
    }
    for (const auto& directory : dependencies.directories) {
        if (directory.module) {
            listed.push_back(directory.path);
        }
    }
    for (const auto& file : dependencies.files) {
        if (!source_role(file.role)) {
            listed.push_back(file.path);
        }
    }
    std::string text = make_escaped(target) + ":";
    for (auto path : listed) {
        text += " \\\n  " + make_escaped(path);
    }
    text += "\n";
    if (phony) {
        for (auto path : listed) {
            text += "\n" + make_escaped(path) + ":\n";
        }
    }
    return text;
}

std::string dependency_record(const Dependencies& dependencies,
                              std::span<const std::string> outputs) {
    auto strings = [](const auto& items) {
        auto array = json::Value::array();
        for (const auto& item : items) {
            array.push(item);
        }
        return array;
    };
    auto record = json::Value::object();
    record.set("kind", "yugo.dependencies");
    record.set("schemaVersion", dependencies.recursive ? 2 : 1);
    record.set("outputs", strings(outputs));
    auto files = json::Value::array();
    for (const auto& file : dependencies.files) {
        auto entry = json::Value::object();
        entry.set("path", file.path);
        entry.set("role", dependency_role_name(file.role));
        if (file.module != no_dependency_module) {
            entry.set("module", file.module);
        }
        if (!file.sha256.empty()) {
            entry.set("sha256", file.sha256);
        }
        files.push(std::move(entry));
    }
    record.set("files", std::move(files));
    auto directories = json::Value::array();
    for (const auto& directory : dependencies.directories) {
        auto entry = json::Value::object();
        entry.set("path", directory.path);
        entry.set("module", directory.module);
        entry.set("members", strings(directory.members));
        if (directory.children) {
            entry.set("children", strings(*directory.children));
        }
        directories.push(std::move(entry));
    }
    record.set("directories", std::move(directories));
    record.set("absent", strings(dependencies.absent));
    auto modules = json::Value::array();
    for (const auto& module : dependencies.modules) {
        auto entry = json::Value::object();
        entry.set("name", module.name);
        if (!module.directory.empty()) {
            entry.set("directory", module.directory);
        }
        entry.set("files", strings(module.files));
        entry.set("imports", strings(module.imports));
        modules.push(std::move(entry));
    }
    record.set("modules", std::move(modules));
    return record.dump() + "\n";
}
}
