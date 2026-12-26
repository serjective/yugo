#ifndef YUGO_RT_X86_CPU_FEATURES_H
#define YUGO_RT_X86_CPU_FEATURES_H
#include <stdint.h>

namespace yugo::rt {
// Call XGETBV only after CPUID promises both the instruction and OS-enabled XSAVE.
inline bool x86_can_read_xcr0(uint32_t leaf1_ecx) {
    constexpr uint32_t required = (1u << 26) | (1u << 27);
    return (leaf1_ecx & required) == required;
}
// An absent or unreadable XCR0 is zero; AVX requires both XMM and YMM state.
inline uint64_t x86_cpu_features(uint32_t leaf1_ecx, uint32_t leaf1_edx, uint32_t leaf7_ebx,
                                 uint32_t extended_ecx, uint32_t extended_edx, uint64_t xcr0 = 0) {
    enum Feature {
#define YUGO_CPU_FEATURE(id, ...) id,
#include "yugo/cpu_features.def"
#undef YUGO_CPU_FEATURE
    };
    uint64_t result = 0;
    auto add = [&](Feature feature, bool present) {
        if (present) {
            result |= uint64_t(1) << feature;
        }
    };
    add(Sse2, leaf1_edx & (1u << 26));
    add(Sse3, leaf1_ecx & (1u << 0));
    add(Ssse3, leaf1_ecx & (1u << 9));
    add(Sse41, leaf1_ecx & (1u << 19));
    add(Sse42, leaf1_ecx & (1u << 20));
    add(Popcnt, leaf1_ecx & (1u << 23));
    add(Lzcnt, extended_ecx & (1u << 5));
    add(Bmi1, leaf7_ebx & (1u << 3));
    add(Bmi2, leaf7_ebx & (1u << 8));
    add(Rdtscp, extended_edx & (1u << 27));
    bool avx = x86_can_read_xcr0(leaf1_ecx) && (leaf1_ecx & (1u << 28)) && (xcr0 & 6u) == 6u;
    add(Avx, avx);
    add(Fma, avx && (leaf1_ecx & (1u << 12)));
    add(Avx2, avx && (leaf7_ebx & (1u << 5)));
    add(Sha, leaf7_ebx & (1u << 29));
    return result;
}
}
#endif
