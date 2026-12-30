#ifndef YUGO_GPU_TRAP_H
#define YUGO_GPU_TRAP_H
#include "yugo/gpu_runtime.h"
#include <cstring>
#include <string>

extern "C" [[noreturn]] void _yugo_rt_trap(const char* file, uint32_t line, uint32_t column,
                                           const char* message);
extern "C" [[noreturn]] void _yugo_rt_assert_failed_at(const char* file, uint32_t line,
                                                       uint32_t column, const char* condition,
                                                       uint32_t kind, uint64_t left, uint64_t right,
                                                       const char* suffix);

namespace yugo::gpu {
// A trap record naming no site in the library indicates device misbehavior.
inline int32_t report_trap(const YugoGpuLibrary* descriptor, const YugoGpuTrapRecord& trap) {
    if (trap.site >= descriptor->site_count) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    auto suffix = " (GPU thread (" + std::to_string(trap.x) + ", " + std::to_string(trap.y) + ", " +
                  std::to_string(trap.z) + "))";
    const auto& site = descriptor->sites[trap.site];
    if (trap.kind == 0xffffffffu) {
        auto message = std::string(site.message) + suffix;
        _yugo_rt_trap(site.file, site.line, site.column, message.c_str());
    }
    auto kind = trap.kind;
    uint64_t left = trap.left, right = trap.right;
    if (kind >= 5 && kind <= 7) {
        // binary32, binary16 and bfloat16 operands arrive as their bits; the formatter takes
        // binary64, to which each widens exactly.
        auto widen = [kind](uint64_t bits) {
            float value;
            if (kind == 6) {
                auto narrow = static_cast<uint16_t>(bits);
                _Float16 half;
                std::memcpy(&half, &narrow, sizeof half);
                value = half;
            } else {
                // bfloat16 is binary32's upper half.
                auto narrow = static_cast<uint32_t>(kind == 7 ? (bits & 0xffff) << 16 : bits);
                std::memcpy(&value, &narrow, sizeof value);
            }
            double wide = value;
            uint64_t result;
            std::memcpy(&result, &wide, sizeof result);
            return result;
        };
        kind = 4;
        left = widen(left);
        right = widen(right);
    }
    _yugo_rt_assert_failed_at(site.file, site.line, site.column, site.message, kind, left, right,
                              suffix.c_str());
}
} // namespace yugo::gpu
#endif
