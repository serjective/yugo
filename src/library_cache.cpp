#include "codegen_identity.h"
#include "driver_internal.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <cstdlib>
#include <vector>

namespace yugo {
namespace {
constexpr std::string_view header = "yugo-library-object-1\n";
constexpr size_t maximum_object = size_t{128} << 20;
bool key_valid(std::string_view key) {
    return key.size() == 64 && key.find_first_not_of("0123456789abcdef") == key.npos;
}
class FileLibraryCache final : public LibraryObjectCache {
  public:
    explicit FileLibraryCache(std::filesystem::path directory) : directory_(std::move(directory)) {}
    std::optional<std::string> load(std::string_view key) override {
        if (!key_valid(key)) {
            return std::nullopt;
        }
        std::string error;
        auto contents = read_file(directory_ / std::string(key), error, maximum_object + 256);
        auto prefix = std::string(header) + std::string(key) + '\n';
        if (!contents || !contents->starts_with(prefix) || contents->size() <= prefix.size() + 65 ||
            (*contents)[prefix.size() + 64] != '\n') {
            return std::nullopt;
        }
        std::string_view bytes(*contents);
        auto digest = bytes.substr(prefix.size(), 64);
        bytes.remove_prefix(prefix.size() + 65);
        if (bytes.size() > maximum_object || !key_valid(digest) || sha256_hex(bytes) != digest) {
            return std::nullopt;
        }
        return std::string(bytes);
    }
    void store(std::string_view key, std::string_view bytes) override {
        if (!key_valid(key) || bytes.empty() || bytes.size() > maximum_object) {
            return;
        }
        std::error_code ec;
        std::filesystem::create_directories(directory_, ec);
        if (ec) {
            return;
        }
        auto contents = std::string(header) + std::string(key) + '\n' + sha256_hex(bytes) + '\n';
        contents.append(bytes);
        std::string error;
        write_file_atomic(directory_ / std::string(key), contents, error);
    }

  private:
    const std::filesystem::path directory_;
};
}
std::shared_ptr<LibraryObjectCache> unit_object_store(const EnvironmentLookup& lookup,
                                                      std::string_view codegen_identity,
                                                      const std::filesystem::path& local) {
    auto cache = build_cache_directory(lookup, local);
    if (!cache) {
        return nullptr;
    }
    if (codegen_identity.empty()) {
        codegen_identity = YUGO_CODEGEN_IDENTITY;
    }
    if (!key_valid(codegen_identity)) {
        return nullptr;
    }
    return std::make_shared<FileLibraryCache>(*cache / "v1" / "objects" /
                                              std::string(codegen_identity));
}
uint64_t unit_object_limit(const EnvironmentLookup& lookup) {
    uint64_t megabytes = 512;
    if (auto setting = lookup("YUGO_MODULE_CACHE_LIMIT_MB")) {
        char* end = nullptr;
        auto parsed = std::strtoull(setting->c_str(), &end, 10);
        if (end != setting->c_str() && *end == '\0' && parsed <= (uint64_t{1} << 30)) {
            megabytes = parsed;
        }
    }
    return megabytes << 20;
}
uint64_t prune_unit_objects(const EnvironmentLookup& lookup, uint64_t limit,
                            const std::filesystem::path& local) {
    auto cache = build_cache_directory(lookup, local);
    if (!cache || limit == 0) {
        return 0;
    }
    struct Entry {
        std::filesystem::path path;
        std::filesystem::file_time_type modified;
        uint64_t bytes = 0;
    };
    std::vector<Entry> entries;
    uint64_t total = 0;
    std::error_code ec;
    for (auto it = std::filesystem::recursive_directory_iterator(*cache / "v1" / "objects", ec);
         !ec && it != std::filesystem::recursive_directory_iterator() && entries.size() < 1000000;
         it.increment(ec)) {
        std::error_code entry_error;
        if (!it->is_regular_file(entry_error) || entry_error) {
            continue;
        }
        auto bytes = it->file_size(entry_error);
        auto modified = it->last_write_time(entry_error);
        if (entry_error) {
            continue;
        }
        total += bytes;
        entries.push_back({it->path(), modified, bytes});
    }
    if (total <= limit) {
        return 0;
    }
    std::sort(entries.begin(), entries.end(), [](const Entry& a, const Entry& b) {
        return a.modified != b.modified ? a.modified < b.modified : a.path < b.path;
    });
    uint64_t removed = 0;
    for (const auto& entry : entries) {
        if (total - removed <= limit / 4 * 3) {
            break;
        }
        std::error_code remove_error;
        if (std::filesystem::remove(entry.path, remove_error) && !remove_error) {
            removed += entry.bytes;
        }
    }
    return removed;
}
std::filesystem::path module_record_directory(const EnvironmentLookup& lookup,
                                              const std::filesystem::path& local) {
    auto cache = build_cache_directory(lookup, local);
    if (!cache || !key_valid(YUGO_CODEGEN_IDENTITY)) {
        return {};
    }
    return *cache / "v1" / "modules" / YUGO_CODEGEN_IDENTITY;
}
}
