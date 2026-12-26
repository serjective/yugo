#include "yugo/environment.h"
#include <stddef.h>

extern "C" {
[[noreturn]] void yugo_env_trap(const yugo_trap_site*, uint64_t, uint64_t) {
    __builtin_trap();
}

int memcmp(const void*, const void*, size_t);
int bcmp(const void* a, const void* b, size_t size) {
    return memcmp(a, b, size);
}

// LLVM lowers checked 64-bit multiplication to this compiler helper on wasm32.
// Keep the split outside this routine: LLVM otherwise recognizes the high product
// and replaces its computation with another call to __multi3.
[[gnu::noinline]] static uint64_t high_product(uint64_t xl, uint64_t xh, uint64_t yl, uint64_t yh) {
    uint64_t first = xh * yl, second = xl * yh;
    uint64_t carry = ((xl * yl) >> 32) + uint32_t(first) + uint32_t(second);
    return xh * yh + (first >> 32) + (second >> 32) + (carry >> 32);
}

using Wide = unsigned __int128;
Wide __multi3(Wide a, Wide b) {
    uint64_t x = a, y = b;
    uint64_t high = high_product(uint32_t(x), x >> 32, uint32_t(y), y >> 32);
    high += uint64_t(a >> 64) * y + uint64_t(b >> 64) * x;
    return (Wide(high) << 64) | (x * y);
}
}
