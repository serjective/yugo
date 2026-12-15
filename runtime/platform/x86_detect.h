#ifndef YUGO_RT_X86_DETECT_H
#define YUGO_RT_X86_DETECT_H
#include "x86_cpu_features.h"
#include <cpuid.h>

namespace yugo::rt {
inline uint64_t detect_x86_features() {
    static uint64_t cached = 0;
    if (auto value = __atomic_load_n(&cached, __ATOMIC_RELAXED)) {
        return value & ~(uint64_t(1) << 63);
    }
    unsigned a = 0, b = 0, c = 0, d = 0;
    __get_cpuid(1, &a, &b, &c, &d);
    unsigned ecx = c, edx = d;
    uint64_t xcr0 = 0;
    if (yugo::rt::x86_can_read_xcr0(ecx)) {
        unsigned low, high;
        __asm__ volatile("xgetbv" : "=a"(low), "=d"(high) : "c"(0));
        xcr0 = uint64_t(low) | (uint64_t(high) << 32);
    }
    b = 0;
    __get_cpuid_count(7, 0, &a, &b, &c, &d);
    unsigned ebx7 = b;
    c = d = 0;
    __get_cpuid(0x80000001u, &a, &b, &c, &d);
    auto features = yugo::rt::x86_cpu_features(ecx, edx, ebx7, c, d, xcr0);
    __atomic_store_n(&cached, features | (uint64_t(1) << 63), __ATOMIC_RELAXED);
    return features;
}
} // namespace yugo::rt
#endif
