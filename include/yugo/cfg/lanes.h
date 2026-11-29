#ifndef YUGO_CFG_LANES_H
#define YUGO_CFG_LANES_H
#include "yugo/cfg.h"
#include "yugo/cfg/scalar.h"

namespace yugo::cfg {
// f32 and f64 lanes; f16 and bf16 have their own arithmetic rules in every backend.
template <class Types, class TypeId> bool wide_float_lane(const Types& types, TypeId lane) {
    return types.floating(lane) && !narrow_float(float_format_of(types, lane));
}
template <class Types, class TypeId>
bool lane_binary(const Types& types, TypeId lane, Binary binary, bool checked) {
    if (wide_float_lane(types, lane)) {
        return binary >= Binary::Add && binary <= Binary::Divide;
    }
    if (!types.integer(lane)) {
        return false;
    }
    switch (binary) {
    case Binary::Add:
    case Binary::Subtract:
    case Binary::Multiply:
        return !checked;
    case Binary::BitAnd:
    case Binary::BitOr:
    case Binary::BitXor:
        return true;
    default:
        return false;
    }
}
template <class Types, class TypeId>
bool lane_unary(const Types& types, TypeId lane, Unary unary, bool checked) {
    if (wide_float_lane(types, lane)) {
        return unary == Unary::Negate;
    }
    return types.integer(lane) &&
           (unary == Unary::Complement || (unary == Unary::Negate && !checked));
}
}
#endif
