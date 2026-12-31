#ifndef YUGO_DEPENDENCIES_H
#define YUGO_DEPENDENCIES_H
#include "yugo/frontend.h"
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

// Paths are absolute and canonical where they exist. Directory and absent lists are
// sorted and unique, and no path may occur in more than one input category.
namespace yugo {
enum class DependencyRole : uint8_t {
    Root,
    Module,
    Asset,
    LinkObject,
    LinkerScript,
    Runtime,
    Other,
    Linker,
};
std::string_view dependency_role_name(DependencyRole role);
inline constexpr uint32_t no_dependency_module = UINT32_MAX;
struct DependencyFile {
    std::string path;
    DependencyRole role = DependencyRole::Other;
    uint32_t module = no_dependency_module;
    std::string sha256 = {};
};
struct DependencyDirectory {
    std::string path;
    std::vector<std::string> members;
    bool module = false;
    std::optional<std::vector<std::string>> children = {};
};
struct DependencyModule {
    std::string name;
    std::string directory;
    std::vector<uint32_t> files;
    std::vector<uint32_t> imports;
};
struct Dependencies {
    std::vector<DependencyFile> files;
    std::vector<DependencyDirectory> directories;
    std::vector<std::string> absent;
    std::vector<DependencyModule> modules;
    bool recursive = false;
    size_t entries() const {
        return files.size() + directories.size() + absent.size();
    }
};
struct LinkInputs {
    // `--link-object` entries; those that are not existing files (linker flags such as
    // `-framework` and the names after them) are not dependencies.
    std::vector<std::string> objects;
    std::string linker_script;
    std::vector<std::string> runtimes;
    std::string linker = {};
    std::string device_assembler = {};
};
// With `hash`, each file's DependencyFile::sha256: sources and assets from the bytes the
// compilation read, link inputs read now. The Make rule never needs hashes.
Dependencies collect_dependencies(const Compilation& compilation, const LinkInputs& link,
                                  bool hash);
// The Make rule for `target` (-MD): every file, then every module directory (adding or
// removing a module file changes its mtime). Missing candidates and passed-over directories
// have no Make form and are left out: a module created where it would shadow the one found
// is noticed only by the record. `phony` adds an empty rule per dependency (-MP).
std::string make_rule(const Dependencies& dependencies, std::string_view target, bool phony);
std::string dependency_record(const Dependencies& dependencies,
                              std::span<const std::string> outputs);
inline constexpr size_t max_dependency_entries = 200000;
}
#endif
