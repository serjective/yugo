#ifndef YUGO_CFG_C_LAYOUT_H
#define YUGO_CFG_C_LAYOUT_H
#include <cstdint>
#include <limits>

namespace yugo::cfg {
struct CRecordLayout {
    bool explicit_layout = false, opaque = false, flexible = false;
    uint64_t size = 0;
    uint32_t alignment = 1, natural_alignment = 1;
    bool operator==(const CRecordLayout&) const = default;
};
struct CFieldLayout {
    static constexpr uint64_t absent = std::numeric_limits<uint64_t>::max();
    uint64_t offset = absent; // Bytes; bit_offset is relative to this byte.
    uint8_t bit_offset = 0, bit_width = 0;
    bool bitfield = false, flexible = false, volatile_access = false;
    bool operator==(const CFieldLayout&) const = default;
};
}
#endif
