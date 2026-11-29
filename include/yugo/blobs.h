#ifndef YUGO_BLOBS_H
#define YUGO_BLOBS_H
#include "yugo/sha256.h"
#include "yugo/support.h"
#include <memory>
#include <unordered_map>

namespace yugo {
using BlobId = Id<struct BlobTag>;
// Immutable, content-interned bytes. IDs belong to one pool; importing a shared payload
// explicitly remaps the ID without copying its bytes. Copies of a pool retain the data.
class BlobPool {
    struct Entry {
        std::shared_ptr<const std::string> bytes;
        std::string digest;
        size_t hash = 0;
    };
    std::vector<Entry> entries_;
    std::unordered_multimap<std::string, BlobId> index_;

  public:
    bool valid(BlobId id) const {
        return id && id.value <= entries_.size();
    }
    size_t size() const {
        return entries_.size();
    }
    const std::string& get(BlobId id) const {
        return *entries_.at(id.value - 1).bytes;
    }
    const std::string& digest(BlobId id) const {
        return entries_.at(id.value - 1).digest;
    }
    size_t hash(BlobId id) const {
        return entries_.at(id.value - 1).hash;
    }
    BlobId intern(std::shared_ptr<const std::string> bytes, std::string digest) {
        auto [begin, end] = index_.equal_range(digest);
        for (auto it = begin; it != end; ++it) {
            if (entries_[it->second.value - 1].bytes == bytes || get(it->second) == *bytes) {
                return it->second;
            }
        }
        if (entries_.size() >= UINT32_MAX) {
            throw std::length_error("constant byte pool exhausted");
        }
        BlobId id{static_cast<uint32_t>(entries_.size() + 1)};
        auto hash = std::hash<std::string_view>{}(*bytes);
        entries_.push_back({std::move(bytes), std::move(digest), hash});
        index_.emplace(entries_.back().digest, id);
        return id;
    }
    BlobId import(const BlobPool& source, BlobId id) {
        const auto& entry = source.entries_.at(id.value - 1);
        return intern(entry.bytes, entry.digest);
    }
};
}
#endif
