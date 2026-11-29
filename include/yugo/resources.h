#ifndef YUGO_RESOURCES_H
#define YUGO_RESOURCES_H
#include "yugo/blobs.h"
#include <filesystem>
#include <functional>

namespace yugo {
using ScopeId = Id<struct ScopeTag>;
struct ResourceLimits {
    size_t file_bytes = size_t{64} << 20;
    size_t total_bytes = size_t{256} << 20;
};
struct ResourceRequest {
    std::string source, path;
    ScopeId scope;
    size_t max_bytes = 0;
    const std::atomic<bool>* cancel = nullptr;
};
struct ResourceResult {
    std::string identity, digest;
    size_t size = 0;
    std::vector<std::string> dependencies;
    std::shared_ptr<const std::string> bytes;
    std::string error;
    bool limit = false;
};
// contents=false fingerprints without retaining bytes; contents=true also returns them.
// Providers enforce max_bytes, return SHA-256 of the exact bytes and honor cancellation.
// compile() uses providers supplied by the caller or by the declaring module's loader.
using ResourceLoader = std::function<ResourceResult(const ResourceRequest&, bool contents)>;
ResourceLoader
filesystem_resources(std::unordered_map<uint32_t, std::filesystem::path> package_roots = {},
                     std::vector<std::filesystem::path> boundaries = {});

struct ResourceEntry {
    ResourceRequest request;
    SourceSpan origin;
    ResourceResult fingerprint;
    ResourceResult loaded;
    BlobId blob;
    bool attempted = false;
    bool text_checked = false;
    std::optional<size_t> invalid_utf8;
};
struct ResourceState {
    std::vector<ResourceEntry> entries;
    std::unordered_map<std::string, size_t> by_request;
    std::unordered_map<std::string, BlobId> loaded_files;
    size_t bytes = 0;
    bool inventoried = false;
};
struct Compilation;
// Inventory before validation, diagnostics only at semantically checked uses.
void inventory_resources(Compilation& compilation);
ResourceEntry& resource_entry(Compilation& compilation, SourceSpan origin, std::string path);
BlobId load_resource(Compilation& compilation, SourceSpan origin, std::string path, bool text);
// Content keys for module/build caches; false means validation must not trust this module.
bool resource_key(const Compilation& compilation, uint32_t module, Sha256& digest);
std::vector<std::string> resource_dependencies(const Compilation& compilation);
bool resources_current(const Compilation& compilation);
}
#endif
