#ifndef YUGO_DETAIL_UTF8_H
#define YUGO_DETAIL_UTF8_H
#include <cstdint>

namespace yugo::detail {
// Scalar reference for the interpreter. Check the entire sequence length before
// reading continuation bytes, including the restricted second-byte ranges.
template <class ByteAt> bool is_utf8(uint64_t count, ByteAt byte_at) {
    uint64_t at = 0;
    while (at < count) {
        auto first = byte_at(at);
        if (first < 0x80) {
            ++at;
            continue;
        }
        if (first < 0xc2 || first > 0xf4) {
            return false;
        }
        unsigned length = first < 0xe0 ? 2 : first < 0xf0 ? 3 : 4;
        if (count - at < length) {
            return false;
        }
        auto second = byte_at(at + 1);
        auto lower = first == 0xe0 ? 0xa0 : first == 0xf0 ? 0x90 : 0x80;
        auto upper = first == 0xed ? 0x9f : first == 0xf4 ? 0x8f : 0xbf;
        if (second < lower || second > upper) {
            return false;
        }
        for (unsigned i = 2; i < length; ++i) {
            auto next = byte_at(at + i);
            if (next < 0x80 || next > 0xbf) {
                return false;
            }
        }
        at += length;
    }
    return true;
}
} // namespace yugo::detail
#endif
