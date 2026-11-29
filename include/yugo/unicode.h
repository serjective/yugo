#ifndef YUGO_UNICODE_H
#define YUGO_UNICODE_H
#include <stdint.h>

namespace yugo {
constexpr bool is_unicode_scalar(uint64_t value) {
    return value <= 0x10ffff && (value < 0xd800 || value > 0xdfff);
}

// Requires a valid scalar and space for four bytes. No allocation or terminator.
inline unsigned encode_utf8_scalar(uint32_t value, char* bytes) {
    if (value < 0x80) {
        bytes[0] = static_cast<char>(value);
        return 1;
    }
    if (value < 0x800) {
        bytes[0] = static_cast<char>(0xc0 | (value >> 6));
        bytes[1] = static_cast<char>(0x80 | (value & 0x3f));
        return 2;
    }
    if (value < 0x10000) {
        bytes[0] = static_cast<char>(0xe0 | (value >> 12));
        bytes[1] = static_cast<char>(0x80 | ((value >> 6) & 0x3f));
        bytes[2] = static_cast<char>(0x80 | (value & 0x3f));
        return 3;
    }
    bytes[0] = static_cast<char>(0xf0 | (value >> 18));
    bytes[1] = static_cast<char>(0x80 | ((value >> 12) & 0x3f));
    bytes[2] = static_cast<char>(0x80 | ((value >> 6) & 0x3f));
    bytes[3] = static_cast<char>(0x80 | (value & 0x3f));
    return 4;
}
}
#endif
