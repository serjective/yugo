#ifndef YUGO_CFG_BORROW_BITS_H
#define YUGO_CFG_BORROW_BITS_H
#include <algorithm>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace yugo::cfg::borrow {
// Local flags have a large universe but usually occupy only a few words at one
// program point. Keep the first word inline and store only nonzero later words.
// Sorted, unique block indices and the absence of zero blocks make equality and
// ordering independent of insertion history. No operation scans absent words.
class Bits {
    struct Block {
        size_t index;
        uint64_t bits;
        auto operator<=>(const Block&) const = default;
    };
    uint64_t first_ = 0;
    std::vector<Block> blocks_;

    void set(size_t bit, bool value) {
        auto index = bit / 64;
        auto mask = uint64_t{1} << (bit % 64);
        if (!index) {
            first_ = value ? first_ | mask : first_ & ~mask;
            return;
        }
        auto at =
            std::lower_bound(blocks_.begin(), blocks_.end(), index,
                             [](const Block& block, size_t key) { return block.index < key; });
        if (at != blocks_.end() && at->index == index) {
            at->bits = value ? at->bits | mask : at->bits & ~mask;
            if (!at->bits) {
                blocks_.erase(at);
            }
        } else if (value) {
            blocks_.insert(at, {index, mask});
        }
    }

  public:
    class Reference {
        Bits& bits_;
        size_t bit_;

      public:
        Reference(Bits& bits, size_t bit) : bits_(bits), bit_(bit) {}
        operator bool() const {
            return static_cast<const Bits&>(bits_)[bit_];
        }
        Reference& operator=(bool value) {
            bits_.set(bit_, value);
            return *this;
        }
        Reference& operator=(const Reference& other) {
            return *this = static_cast<bool>(other);
        }
    };
    // Logical cells for copies, and allocated cells for reused scratch/table sets.
    // Both include the inline word; each later block occupies two words.
    size_t cells() const {
        return 1 + 2 * blocks_.size();
    }
    size_t capacity_cells() const {
        return 1 + 2 * blocks_.capacity();
    }
    bool operator[](size_t bit) const {
        auto index = bit / 64;
        if (!index) {
            return first_ >> (bit % 64) & 1;
        }
        auto at =
            std::lower_bound(blocks_.begin(), blocks_.end(), index,
                             [](const Block& block, size_t key) { return block.index < key; });
        return at != blocks_.end() && at->index == index && (at->bits >> (bit % 64) & 1);
    }
    Reference operator[](size_t bit) {
        return {*this, bit};
    }
    void intersect(const Bits& other) {
        first_ &= other.first_;
        size_t next = 0, kept = 0;
        for (auto block : blocks_) {
            while (next < other.blocks_.size() && other.blocks_[next].index < block.index) {
                ++next;
            }
            if (next < other.blocks_.size() && other.blocks_[next].index == block.index) {
                block.bits &= other.blocks_[next].bits;
                if (block.bits) {
                    blocks_[kept++] = block;
                }
            }
        }
        blocks_.resize(kept);
    }
    void unite(const Bits& other) {
        first_ |= other.first_;
        if (other.blocks_.empty() || this == &other) {
            return;
        }
        if (blocks_.empty()) {
            blocks_ = other.blocks_;
            return;
        }
        std::vector<Block> merged;
        merged.reserve(blocks_.size() + other.blocks_.size());
        size_t left = 0, right = 0;
        while (left < blocks_.size() && right < other.blocks_.size()) {
            if (blocks_[left].index < other.blocks_[right].index) {
                merged.push_back(blocks_[left++]);
            } else if (blocks_[left].index > other.blocks_[right].index) {
                merged.push_back(other.blocks_[right++]);
            } else {
                merged.push_back(
                    {blocks_[left].index, blocks_[left].bits | other.blocks_[right].bits});
                ++left;
                ++right;
            }
        }
        merged.insert(merged.end(), blocks_.begin() + left, blocks_.end());
        merged.insert(merged.end(), other.blocks_.begin() + right, other.blocks_.end());
        blocks_ = std::move(merged);
    }
    auto operator<=>(const Bits&) const = default;
};
} // namespace yugo::cfg::borrow
#endif
