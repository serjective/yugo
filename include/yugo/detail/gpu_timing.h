#ifndef YUGO_DETAIL_GPU_TIMING_H
#define YUGO_DETAIL_GPU_TIMING_H
#include "yugo/gpu_runtime.h"

namespace yugo::gpu {
// Markers are validated even when the device cannot supply timestamps.
// Count requested ranges, including empty ones, independently of samples.
struct TimingRanges {
    static constexpr uint32_t limit = 4096;
    uint32_t count = 0;
    bool active = false;

    bool mark(bool begin) {
        if (begin == active || (begin && count == limit)) {
            return false;
        }
        active = begin;
        if (begin) {
            ++count;
        }
        return true;
    }
};

// The CPU readings from sampleTimestamps are nanoseconds. The counter's
// units can differ. Subtract integer readings before applying the scale.
struct ClockPair {
    uint64_t cpu = 0, gpu = 0;
};
inline YugoGpuTiming convert_timing(ClockPair before, ClockPair after, uint64_t start,
                                    uint64_t end) {
    if (!before.cpu || !before.gpu || after.cpu <= before.cpu || after.gpu <= before.gpu ||
        start < before.gpu || end < start || end > after.gpu) {
        return {};
    }
    double scale = double(after.cpu - before.cpu) / double(after.gpu - before.gpu);
    auto seconds = [&](uint64_t value) {
        return (double(before.cpu) + double(value - before.gpu) * scale) * 1e-9;
    };
    return {seconds(start), seconds(end)};
}
} // namespace yugo::gpu
#endif
