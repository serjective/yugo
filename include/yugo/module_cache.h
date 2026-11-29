#ifndef YUGO_MODULE_CACHE_H
#define YUGO_MODULE_CACHE_H
#include <cstdint>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// Records contain fingerprints and products, never compiler state. Missing or damaged
// records must only lose reuse, not change compilation results.
namespace yugo {
struct ModuleRecord {
    std::string compiler;
    std::string configuration;
    std::string module;
    std::string sources;
    struct Dependency {
        std::string module, sources;
        bool operator==(const Dependency&) const = default;
    };
    std::vector<Dependency> dependencies;
    std::string object;
    uint64_t object_bytes = 0;
    // The module's source key when the object was built (empty: the build had none, and
    // the record never stands in for the IR).
    std::string source_key;
    bool operator==(const ModuleRecord&) const = default;
};
std::string encode_module_record(const ModuleRecord& record);
std::optional<ModuleRecord> decode_module_record(std::string_view bytes, std::string& error);
std::string module_record_file_name(std::string_view module);

std::string module_rebuild_reason(const std::optional<ModuleRecord>& previous,
                                  const ModuleRecord& current);

// Records of one compiler build and configuration, under
// `<directory>/<file name>.modul`. Reads treat anything unusable as absent; writes are
// atomic and failures only lose the record.
class ModuleRecordStore {
  public:
    explicit ModuleRecordStore(std::filesystem::path directory)
        : directory_(std::move(directory)) {}
    std::optional<ModuleRecord> load(std::string_view module) const;
    void store(const ModuleRecord& record) const;
    const std::filesystem::path& directory() const {
        return directory_;
    }

  private:
    std::filesystem::path directory_;
};
}
#endif
