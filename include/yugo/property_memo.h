#ifndef YUGO_PROPERTY_MEMO_H
#define YUGO_PROPERTY_MEMO_H
#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <unordered_map>

namespace yugo {
class PropertyMemo {
  public:
    struct Entry {
        uint32_t first = 0;
        bool second = false;
    };
    Entry* find(uint32_t key) {
        for (size_t i = 0; i < count_; ++i) {
            if (inline_[i].first == key) {
                return &inline_[i];
            }
        }
        if (spill_) {
            if (auto found = spill_->find(key); found != spill_->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }
    Entry* end() {
        return nullptr;
    }
    bool& operator[](uint32_t key) {
        if (auto* found = find(key)) {
            return found->second;
        }
        if (count_ < inline_capacity) {
            inline_[count_] = {key, false};
            return inline_[count_++].second;
        }
        if (!spill_) {
            spill_ = std::make_unique<std::unordered_map<uint32_t, Entry>>();
        }
        auto& entry = (*spill_)[key];
        entry.first = key;
        return entry.second;
    }

  private:
    static constexpr size_t inline_capacity = 16;
    std::array<Entry, inline_capacity> inline_;
    size_t count_ = 0;
    std::unique_ptr<std::unordered_map<uint32_t, Entry>> spill_;
};
}
#endif
