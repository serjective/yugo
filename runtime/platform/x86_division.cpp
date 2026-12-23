#include <stdint.h>

// Freestanding compiler support. Use shifts by one to avoid recursively
// lowering a wide division to a call to the function being defined.
namespace {
uint64_t divide(uint64_t a, uint64_t b, bool remainder) {
    if (!b) {
        __builtin_trap();
    }
    uint64_t r = 0;
    for (unsigned i = 0; i < 64; ++i) {
        r = (r << 1) | (a >> 63);
        a <<= 1;
        if (r >= b) {
            r -= b;
            a |= 1;
        }
    }
    return remainder ? r : a;
}
uint64_t magnitude(int64_t a) {
    return a < 0 ? 0 - static_cast<uint64_t>(a) : static_cast<uint64_t>(a);
}
} // namespace
#ifdef _WIN32
#define HELPER(name, win, type)                                                                    \
    extern "C" uint64_t __stdcall name(type, type) __asm__(win);                                   \
    extern "C" uint64_t __stdcall name(type a, type b)
#else
#define HELPER(name, win, type) extern "C" uint64_t name(type a, type b)
#endif
HELPER(__udivdi3, "__aulldiv", uint64_t) {
    return divide(a, b, false);
}
HELPER(__umoddi3, "__aullrem", uint64_t) {
    return divide(a, b, true);
}
HELPER(__divdi3, "__alldiv", int64_t) {
    auto value = divide(magnitude(a), magnitude(b), false);
    return (a < 0) != (b < 0) ? -value : value;
}
HELPER(__moddi3, "__allrem", int64_t) {
    auto value = divide(magnitude(a), magnitude(b), true);
    return a < 0 ? -value : value;
}
