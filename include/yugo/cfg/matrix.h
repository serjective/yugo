#ifndef YUGO_CFG_MATRIX_H
#define YUGO_CFG_MATRIX_H
#include "yugo/cfg.h"
#include "yugo/cfg/scalar.h"
#include "yugo/target.h"
#include <cstdint>

namespace yugo::cfg {
struct MatrixCoordinate {
    uint32_t row = 0, column = 0;
};

inline MatrixElement matrix_element(FloatFormat format) {
    switch (format) {
    case FloatFormat::Binary16:
        return MatrixElement::F16;
    case FloatFormat::BFloat16:
        return MatrixElement::BF16;
    case FloatFormat::Binary32:
        return MatrixElement::F32;
    case FloatFormat::Binary64:
        return MatrixElement::F64;
    }
    return MatrixElement::None;
}
inline uint32_t matrix_lane_elements(const DeviceCapabilities& caps) {
    return caps.matrix.side && caps.simd_width
               ? uint32_t(caps.matrix.side) * caps.matrix.side / caps.simd_width
               : 0;
}
inline bool matrix_supports(const MatrixCapabilities& matrix, MatrixElement input,
                            MatrixElement accumulator) {
    for (uint8_t i = 0; i < matrix.count; ++i) {
        const auto& in = matrix.instructions[i];
        if (in.scope == MatrixScope::Subgroup && in.a == input && in.b == input &&
            in.accumulator == accumulator && in.m && in.n && in.k && matrix.side % in.m == 0 &&
            matrix.side % in.n == 0 && matrix.side % in.k == 0) {
            return true;
        }
    }
    return false;
}
// Apple8 uses one element map for every role and type. NvidiaMma16 follows the
// instruction fragment layout but has not been checked against hardware.
inline MatrixCoordinate matrix_coordinate(MatrixLayout layout, MatrixRole role, uint32_t lane,
                                          uint32_t k) {
    switch (layout) {
    case MatrixLayout::Apple8:
        return {(lane % 8) / 2 + 4 * (lane / 16), 2 * (lane % 2) + k + 4 * ((lane / 8) % 2)};
    case MatrixLayout::NvidiaMma16: {
        uint32_t group = lane / 4, t = lane % 4;
        if (role == MatrixRole::Right) {
            return {2 * t + k % 2 + 8 * ((k / 2) % 2), group + 8 * (k / 4)};
        }
        return {group + 8 * ((k / 2) % 2), 2 * t + k % 2 + 8 * (k / 4)};
    }
    case MatrixLayout::None:
        break;
    }
    return {};
}
}
#endif
