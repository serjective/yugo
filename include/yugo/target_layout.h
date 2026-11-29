#ifndef YUGO_TARGET_LAYOUT_H
#define YUGO_TARGET_LAYOUT_H
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <string>

namespace yugo {
// Compiler-side sizes stay wide, independently of the machine being compiled for.
struct TypeLayout {
    uint64_t size = 0;
    uint32_t alignment = 1;
    bool operator==(const TypeLayout&) const = default;
};
struct IntegerWidths {
    uint32_t default_bits = 64;
    uint32_t size_bits = 64;
    static constexpr bool supported(uint32_t bits) {
        return bits == 8 || bits == 16 || bits == 32 || bits == 64;
    }
    constexpr bool valid() const {
        return supported(default_bits) && supported(size_bits);
    }
    bool operator==(const IntegerWidths&) const = default;
};
struct PointerLayout {
    uint32_t bits = 64;       // Representation bits, not the CPU's register width.
    uint32_t alignment = 8;
    uint32_t index_bits = 64; // Address arithmetic; may be narrower than the representation.
    constexpr bool valid() const {
        return bits && bits <= 64 && bits % 8 == 0 && alignment && std::has_single_bit(alignment) &&
               alignment <= 65536 && index_bits && index_bits <= bits;
    }
    constexpr uint32_t bytes() const {
        return bits / 8;
    }
    constexpr TypeLayout storage() const {
        return {(uint64_t(bytes()) + alignment - 1) / alignment * alignment, alignment};
    }
    bool operator==(const PointerLayout&) const = default;
};
// A resolved, backend-independent data model. Eight-bit bytes and integral pointer
// representations up to 64 bits are explicit boundaries, not a claim of native support.
// CPU instruction capabilities, calling conventions and runtime ABI remain separate.
// Treat this value as immutable after target resolution; layout caches belong to it.
struct TargetDataLayout {
    IntegerWidths integers;
    PointerLayout data_pointer;
    PointerLayout function_pointer;
    bool little_endian = true;
    // ABI alignment, indexed by log2(byte width). Fixed-width scalars keep their sizes.
    std::array<uint32_t, 4> integer_alignments{1, 2, 4, 8};
    std::array<uint32_t, 4> float_alignments{1, 2, 4, 8};
    uint64_t max_object_size = INT64_MAX;

    constexpr bool valid() const {
        if (!integers.valid() || !data_pointer.valid() || !function_pointer.valid() ||
            !max_object_size || max_object_size > uint64_t(INT64_MAX)) {
            return false;
        }
        for (unsigned i = 0; i < 4; ++i) {
            for (auto alignment : {integer_alignments[i], float_alignments[i]}) {
                if (!alignment || !std::has_single_bit(alignment) || alignment > (1u << i)) {
                    return false;
                }
            }
        }
        return true;
    }
    constexpr TypeLayout integer(uint32_t bits) const {
        auto bytes = bits / 8;
        return {bytes, integer_alignments[std::countr_zero(bytes)]};
    }
    constexpr TypeLayout floating(uint32_t bits) const {
        auto bytes = bits / 8;
        return {bytes, float_alignments[std::countr_zero(bytes)]};
    }
    constexpr uint64_t object_size_limit() const {
        auto bits = std::min(data_pointer.index_bits, integers.size_bits);
        return std::min(max_object_size, (uint64_t{1} << (bits - 1)) - 1);
    }
    // Both descriptors obey normal aggregate padding, even if pointers and lengths
    // have different sizes or alignments.
    constexpr uint64_t span_count_offset() const {
        auto pointer = data_pointer.storage();
        auto count = integer(integers.size_bits);
        return (pointer.size + count.alignment - 1) / count.alignment * count.alignment;
    }
    constexpr TypeLayout span() const {
        auto count = integer(integers.size_bits);
        auto alignment = std::max(data_pointer.alignment, count.alignment);
        auto size = span_count_offset() + count.size;
        return {(size + alignment - 1) / alignment * alignment, alignment};
    }
    constexpr TypeLayout dynamic_reference() const {
        auto pointer = data_pointer.storage();
        return {2 * pointer.size, pointer.alignment};
    }
    std::string identity() const;
    bool operator==(const TargetDataLayout&) const = default;
};
}
#endif
