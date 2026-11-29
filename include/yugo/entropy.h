#ifndef YUGO_ENTROPY_H
#define YUGO_ENTROPY_H
#include <cstdint>
#include <cstdlib>

namespace yugo {
// The native host supplies arc4random_buf. No predictable fallback is
// permitted: this seed is used by containers processing untrusted input.
inline uint64_t collection_random_word() {
    uint64_t result;
    ::arc4random_buf(&result, sizeof(result));
    return result;
}
}
#endif
