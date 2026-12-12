#ifndef YUGO_CFG_SCALAR_EVALUATION_H
#define YUGO_CFG_SCALAR_EVALUATION_H
#include "yugo/cfg.h"
#include "yugo/cfg/scalar.h"
#include "yugo/unicode.h"
#include <bit>
#include <cmath>

namespace yugo::cfg {
// Shared executable and compile-time arithmetic. Callers provide storage and
// source-located trap handling; this layer cannot perform runtime effects.
inline uint64_t scalar_mask(unsigned bits) {
    return bits == 64 ? UINT64_MAX : (uint64_t{1} << bits) - 1;
}
inline int64_t scalar_signed_value(uint64_t value, unsigned bits) {
    if (bits < 64 && (value & (uint64_t{1} << (bits - 1)))) {
        value |= ~scalar_mask(bits);
    }
    return std::bit_cast<int64_t>(value);
}
inline uint64_t evaluate_scalar_bits(RawOp op, uint64_t value, unsigned bits, uint64_t amount) {
    value &= scalar_mask(bits);
    auto shift = static_cast<unsigned>(amount & (bits - 1));
    switch (op) {
    case RawOp::CountOnes:
        return static_cast<uint64_t>(std::popcount(value));
    case RawOp::LeadingZeros:
        return value ? static_cast<uint64_t>(std::countl_zero(value)) - (64 - bits) : bits;
    case RawOp::TrailingZeros:
        return value ? static_cast<uint64_t>(std::countr_zero(value)) : bits;
    case RawOp::ReverseBits:
        value = ((value & 0x5555555555555555ULL) << 1) | ((value >> 1) & 0x5555555555555555ULL);
        value = ((value & 0x3333333333333333ULL) << 2) | ((value >> 2) & 0x3333333333333333ULL);
        value = ((value & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((value >> 4) & 0x0f0f0f0f0f0f0f0fULL);
        [[fallthrough]];
    case RawOp::ByteSwap:
        return __builtin_bswap64(value) >> (64 - bits);
    case RawOp::RotateLeft:
        return shift ? ((value << shift) | (value >> (bits - shift))) & scalar_mask(bits) : value;
    case RawOp::RotateRight:
        return shift ? ((value >> shift) | (value << (bits - shift))) & scalar_mask(bits) : value;
    default:
        return 0;
    }
}

inline double round_even(double x) {
    double floor = std::floor(x);
    double fraction = x - floor; // Exact: below 2^52 the subtraction loses nothing.
    double result = floor;
    if (fraction > 0.5 || (fraction == 0.5 && std::fmod(floor, 2.0) != 0)) {
        result = floor + 1;
    }
    return std::copysign(result, x);
}
inline double minimum_maximum(double a, double b, bool minimum) {
    if (std::isnan(a) || std::isnan(b)) {
        return propagate_nan(a, b);
    }
    if (a == b) {
        // Equal values differ at most in the sign of zero.
        return std::signbit(a) == minimum ? a : b;
    }
    return (a < b) == minimum ? a : b;
}
// The inputs are format values held as doubles; results round once to that format.
// NaN payloads are unspecified, except for bit-preserving sign operations.
inline double evaluate_scalar_float(RawOp op, FloatFormat format, double a, double b, double c) {
    switch (op) {
    case RawOp::FloatSqrt:
        // Binary64 square root of a narrower value rounds correctly to its format (2p + 2 rule).
        return round_to_format(std::sqrt(a), format);
    case RawOp::FloatFma:
        switch (format) {
        case FloatFormat::Binary16:
        case FloatFormat::BFloat16:
            return fma_in_format(a, b, c, format);
        case FloatFormat::Binary32:
            return static_cast<double>(
                std::fmaf(static_cast<float>(a), static_cast<float>(b), static_cast<float>(c)));
        case FloatFormat::Binary64:
            break;
        }
        return std::fma(a, b, c);
    case RawOp::FloatFloor:
        return std::floor(a);
    case RawOp::FloatCeil:
        return std::ceil(a);
    case RawOp::FloatTrunc:
        return std::trunc(a);
    case RawOp::FloatRound:
        return std::round(a);
    case RawOp::FloatRoundEven:
        return std::isfinite(a) ? round_even(a) : a + a;
    case RawOp::FloatAbs:
        return std::fabs(a);
    case RawOp::FloatCopySign:
        return std::copysign(a, b);
    case RawOp::FloatMinimum:
    case RawOp::FloatMaximum:
        return minimum_maximum(a, b, op == RawOp::FloatMinimum);
    case RawOp::FloatMinimumNumber:
    case RawOp::FloatMaximumNumber: {
        bool minimum = op == RawOp::FloatMinimumNumber;
        if (std::isnan(a)) {
            return std::isnan(b) ? propagate_nan(a, b) : b;
        }
        return std::isnan(b) ? a : minimum_maximum(a, b, minimum);
    }
    default:
        return 0;
    }
}
template <class Types, class Instruction, class TypeId, class Value, class Trap>
Value evaluate_scalar_binary(const Types& types, const Instruction& in, TypeId type,
                             const Value& lhs, const Value& rhs, Trap trap) {
    using Kind = decltype(types[type].kind);
    Value out;
    auto op = in.binary;
    if (types.floating(type)) {
        double a = lhs.floating, b = rhs.floating;
        bool arithmetic = op == Binary::Add || op == Binary::Subtract || op == Binary::Multiply ||
                          op == Binary::Divide;
        if (arithmetic && (std::isnan(a) || std::isnan(b))) {
            out.floating = propagate_nan(a, b);
            return out;
        }
        switch (op) {
        case Binary::Add:
            out.floating = a + b;
            break;
        case Binary::Subtract:
            out.floating = a - b;
            break;
        case Binary::Multiply:
            out.floating = a * b;
            break;
        case Binary::Divide:
            out.floating = a / b;
            break;
        case Binary::Equal:
            out.integer = a == b;
            break;
        case Binary::NotEqual:
            out.integer = a != b;
            break;
        case Binary::Less:
            out.integer = a < b;
            break;
        case Binary::LessEqual:
            out.integer = a <= b;
            break;
        case Binary::Greater:
            out.integer = a > b;
            break;
        case Binary::GreaterEqual:
            out.integer = a >= b;
            break;
        default:
            trap(in.span, "unsupported floating operation");
        }
        if (arithmetic && std::isnan(out.floating)) {
            out.floating = propagate_nan(a, b);
        }
        // Binary64 results of narrower operands round once more to their format: exact for
        // these operations, since binary64 has more than twice their precision plus two bits.
        if (arithmetic) {
            out.floating = round_to_format(out.floating, float_format_of(types, type));
        }
        return out;
    }
    auto scalar = types.numeric(type);
    if (types[type].kind == Kind::Bool) {
        scalar.bits = 1;
        scalar.is_signed = false;
    }
    auto a = lhs.integer & scalar_mask(scalar.bits), b = rhs.integer & scalar_mask(scalar.bits);
    auto sa = scalar_signed_value(a, scalar.bits), sb = scalar_signed_value(b, scalar.bits);
    bool overflow = false;
    switch (op) {
    case Binary::Add:
    case Binary::Subtract:
    case Binary::Multiply:
        if (scalar.is_signed) {
            int64_t result = 0;
            if (op == Binary::Add) {
                overflow = __builtin_add_overflow(sa, sb, &result);
            }
            if (op == Binary::Subtract) {
                overflow = __builtin_sub_overflow(sa, sb, &result);
            }
            if (op == Binary::Multiply) {
                overflow = __builtin_mul_overflow(sa, sb, &result);
            }
            out.integer = std::bit_cast<uint64_t>(result);
            if (scalar.bits < 64) {
                int64_t bound = int64_t{1} << (scalar.bits - 1);
                overflow = overflow || result < -bound || result >= bound;
            }
        } else {
            if (op == Binary::Add) {
                overflow = __builtin_add_overflow(a, b, &out.integer);
            }
            if (op == Binary::Subtract) {
                overflow = __builtin_sub_overflow(a, b, &out.integer);
            }
            if (op == Binary::Multiply) {
                overflow = __builtin_mul_overflow(a, b, &out.integer);
            }
            overflow = overflow || out.integer > scalar_mask(scalar.bits);
        }
        if (overflow && in.checked) {
            trap(in.span, "integer overflow");
        }
        break;
    case Binary::Divide:
    case Binary::Remainder:
        if (!b) {
            trap(in.span, "division by zero");
        }
        if (scalar.is_signed) {
            auto minimum = scalar_signed_value(uint64_t{1} << (scalar.bits - 1), scalar.bits);
            if (sa == minimum && sb == -1) {
                trap(in.span, "integer division overflow");
            }
            out.integer = std::bit_cast<uint64_t>(op == Binary::Divide ? sa / sb : sa % sb);
        } else {
            out.integer = op == Binary::Divide ? a / b : a % b;
        }
        break;
    case Binary::Equal:
        out.integer = a == b;
        break;
    case Binary::NotEqual:
        out.integer = a != b;
        break;
    case Binary::Less:
        out.integer = scalar.is_signed ? sa < sb : a < b;
        break;
    case Binary::LessEqual:
        out.integer = scalar.is_signed ? sa <= sb : a <= b;
        break;
    case Binary::Greater:
        out.integer = scalar.is_signed ? sa > sb : a > b;
        break;
    case Binary::GreaterEqual:
        out.integer = scalar.is_signed ? sa >= sb : a >= b;
        break;
    case Binary::BitAnd:
        out.integer = a & b;
        break;
    case Binary::BitOr:
        out.integer = a | b;
        break;
    case Binary::BitXor:
        out.integer = a ^ b;
        break;
    case Binary::ShiftLeft:
    case Binary::ShiftRight:
        if (b >= scalar.bits) {
            trap(in.span, "invalid shift count");
        }
        if (op == Binary::ShiftLeft) {
            out.integer = a << b;
        } else {
            out.integer = scalar.is_signed ? std::bit_cast<uint64_t>(sa >> b) : a >> b;
        }
        break;
    }
    out.integer &= scalar_mask(scalar.bits);
    return out;
}
template <class Types, class Instruction, class TypeId, class Value, class Trap>
Value evaluate_scalar_cast(const Types& types, const Instruction& in, TypeId from, TypeId to,
                           const Value& value, Trap trap) {
    using Kind = decltype(types[from].kind);
    Value result;
    auto source = types.numeric(from), target = types.numeric(to);
    if (!in.checked && types.integer(from) && types.integer(to)) {
        uint64_t raw = value.integer & scalar_mask(source.bits);
        uint64_t extended =
            source.is_signed ? std::bit_cast<uint64_t>(scalar_signed_value(raw, source.bits)) : raw;
        result.integer = extended & scalar_mask(target.bits);
        return result;
    }
    if ((types.integer(from) || types[from].kind == Kind::Char) &&
        (types.integer(to) || types[to].kind == Kind::Char)) {
        uint64_t raw = value.integer & scalar_mask(source.bits);
        int64_t signed_raw = scalar_signed_value(raw, source.bits);
        bool negative = source.is_signed && signed_raw < 0;
        if (types[to].kind == Kind::Char && (negative || !is_unicode_scalar(raw))) {
            trap(in.span, "Char conversion requires a Unicode scalar");
        }
        uint64_t maximum =
            target.is_signed ? scalar_mask(target.bits - 1) : scalar_mask(target.bits);
        if (negative) {
            int64_t minimum = scalar_signed_value(uint64_t{1} << (target.bits - 1), target.bits);
            if (!target.is_signed || signed_raw < minimum) {
                trap(in.span, "numeric conversion out of range");
            }
            result.integer = std::bit_cast<uint64_t>(signed_raw) & scalar_mask(target.bits);
        } else {
            if (raw > maximum) {
                trap(in.span, "numeric conversion out of range");
            }
            result.integer = raw;
        }
        return result;
    }
    if (types.floating(to)) {
        // One rounding into the target format: integers convert directly (never through a
        // wider intermediate, which would round twice), and NaN casts quieten as on arm64.
        auto format = float_format_of(types, to);
        bool single = format == FloatFormat::Binary32;
        if (types.floating(from)) {
            double number = std::isnan(value.floating) ? quiet_nan(value.floating) : value.floating;
            result.floating = round_to_format(number, format);
        } else if (narrow_float(format)) {
            int64_t number = scalar_signed_value(value.integer, source.bits);
            bool negative = source.is_signed && number < 0;
            uint64_t magnitude = negative ? uint64_t{0} - std::bit_cast<uint64_t>(number)
                                          : value.integer & scalar_mask(source.bits);
            result.floating = round_integer_to_format(magnitude, negative, format);
        } else if (source.is_signed) {
            int64_t number = scalar_signed_value(value.integer, source.bits);
            result.floating = single ? static_cast<double>(static_cast<float>(number))
                                     : static_cast<double>(number);
        } else {
            uint64_t number = value.integer & scalar_mask(source.bits);
            result.floating = single ? static_cast<double>(static_cast<float>(number))
                                     : static_cast<double>(number);
        }
        return result;
    }
    // Float to integer: the value truncated toward zero must fit (-0.5 becomes 0, 255.5 becomes
    // 255). The bounds are powers of two, exact in binary64.
    double number = value.floating;
    double lower = target.is_signed ? -std::ldexp(1.0, target.bits - 1) : 0;
    double upper = std::ldexp(1.0, target.bits - (target.is_signed ? 1 : 0));
    if (!std::isfinite(number) || std::trunc(number) < lower || number >= upper) {
        trap(in.span, "numeric conversion out of range");
    }
    result.integer = target.is_signed ? std::bit_cast<uint64_t>(static_cast<int64_t>(number))
                                      : static_cast<uint64_t>(number);
    result.integer &= scalar_mask(target.bits);
    return result;
}
}
#endif
