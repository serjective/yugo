// Baseline x86-64 has SSE2 but no fused multiply-add, rounding or half-conversion
// instructions. LLVM's libcalls use these helpers in both hosted and libc-free builds.
// Baseline Wasm uses the same fused multiply-add and nearest-away rounding.
// Integer significands keep round-to-nearest-even independent of the host FP mode.
#if defined(__x86_64__) || defined(__i386__) || defined(__wasm32__)
#include <stdint.h>
namespace {
using Wide = __uint128_t;
unsigned top(Wide value) {
    auto high = static_cast<uint64_t>(value >> 64);
    return high ? 127u - static_cast<unsigned>(__builtin_clzll(high))
                : 63u - static_cast<unsigned>(__builtin_clzll(static_cast<uint64_t>(value)));
}
Wide shift_jam(Wide value, unsigned shift) {
    if (!shift) {
        return value;
    }
    if (shift >= 128) {
        return value != 0;
    }
    return (value >> shift) | ((value << (128 - shift)) != 0);
}
Wide round_shift(Wide value, int shift) {
    if (shift <= 0) {
        return value << -shift;
    }
    if (shift > 128) {
        return 0;
    }
    Wide half = Wide(1) << (shift - 1);
    if (shift == 128) {
        return value > half;
    }
    auto result = value >> shift;
    auto remainder = value & ((half << 1) - 1);
    return result + (remainder > half || (remainder == half && (result & 1)));
}
template <unsigned Fraction, unsigned Exponent> struct Format {
    static constexpr unsigned fraction_bits = Fraction;
    static constexpr unsigned bias = (1u << (Exponent - 1)) - 1;
    static constexpr uint64_t infinity = ((uint64_t(1) << Exponent) - 1) << Fraction;
    static constexpr uint64_t fraction = (uint64_t(1) << Fraction) - 1;
    static constexpr uint64_t sign = uint64_t(1) << (Fraction + Exponent);
    static constexpr uint64_t quiet = uint64_t(1) << (Fraction - 1);
    struct Number {
        uint64_t significand;
        int power;
    };
    static Number decode(uint64_t bits) {
        auto exponent = static_cast<unsigned>((bits & infinity) >> Fraction);
        return {(bits & fraction) | (exponent ? uint64_t(1) << Fraction : 0),
                static_cast<int>(exponent ? exponent : 1) - static_cast<int>(bias + Fraction)};
    }
    static uint64_t encode(bool negative, Wide significand, int power) {
        uint64_t signed_bit = negative ? sign : 0;
        if (!significand) {
            return signed_bit;
        }
        int exponent = static_cast<int>(top(significand)) + power;
        int quantum =
            (exponent < 1 - static_cast<int>(bias) ? 1 - static_cast<int>(bias) : exponent) -
            static_cast<int>(Fraction);
        auto rounded = round_shift(significand, quantum - power);
        if (rounded >= (Wide(1) << (Fraction + 1))) {
            rounded >>= 1;
            ++exponent;
        }
        if (exponent > static_cast<int>(bias)) {
            return signed_bit | infinity;
        }
        auto encoded_exponent =
            rounded >= (Wide(1) << Fraction)
                ? static_cast<uint64_t>(exponent + bias > 0 ? exponent + bias : 1)
                : 0;
        return signed_bit | (encoded_exponent << Fraction) |
               (static_cast<uint64_t>(rounded) & fraction);
    }
    static uint64_t fused(uint64_t x, uint64_t y, uint64_t z) {
        auto ax = x & ~sign, ay = y & ~sign, az = z & ~sign;
        uint64_t operands[] = {x, y, z};
        for (auto bits : operands) {
            if ((bits & ~sign) > infinity) {
                return bits | quiet;
            }
        }
        bool product_sign = ((x ^ y) & sign) != 0;
        if ((ax == infinity && !ay) || (ay == infinity && !ax)) {
            return infinity | quiet;
        }
        if (ax == infinity || ay == infinity) {
            if (az == infinity && product_sign != ((z & sign) != 0)) {
                return infinity | quiet;
            }
            return (product_sign ? sign : 0) | infinity;
        }
        if (az == infinity) {
            return z;
        }
        auto a = decode(x), b = decode(y), c = decode(z);
        Wide product = Wide(a.significand) * b.significand;
        if (!product) {
            return az ? z : ((product_sign && (z & sign)) ? sign : 0);
        }
        int product_power = a.power + b.power;
        if (!c.significand) {
            return encode(product_sign, product, product_power);
        }
        unsigned product_shift = 126 - top(product), addend_shift = 126 - top(c.significand);
        product <<= product_shift;
        Wide addend = Wide(c.significand) << addend_shift;
        product_power -= static_cast<int>(product_shift);
        int addend_power = c.power - static_cast<int>(addend_shift);
        int power = product_power > addend_power ? product_power : addend_power;
        product = shift_jam(product, static_cast<unsigned>(power - product_power));
        addend = shift_jam(addend, static_cast<unsigned>(power - addend_power));
        if (product_sign == ((z & sign) != 0)) {
            return encode(product_sign, product + addend, power);
        }
        if (product == addend) {
            return 0; // Exact cancellation rounds to positive zero.
        }
        return product >= addend ? encode(product_sign, product - addend, power)
                                 : encode(!product_sign, addend - product, power);
    }
    // mode: toward zero, down, up, nearest away, nearest even.
    static uint64_t integral(uint64_t bits, unsigned mode) {
        auto absolute = bits & ~sign;
        if (absolute >= infinity) {
            return absolute > infinity ? bits | quiet : bits;
        }
        int exponent = static_cast<int>(absolute >> Fraction) - static_cast<int>(bias);
        if (exponent >= static_cast<int>(Fraction) || !absolute) {
            return bits;
        }
        if (exponent < 0) {
            bool up = (mode == 1 && (bits & sign)) || (mode == 2 && !(bits & sign)) ||
                      (mode == 3 && absolute >= (uint64_t(bias - 1) << Fraction)) ||
                      (mode == 4 && absolute > (uint64_t(bias - 1) << Fraction));
            return (bits & sign) | (up ? uint64_t(bias) << Fraction : 0);
        }
        auto unit = uint64_t(1) << (Fraction - exponent);
        auto remainder = bits & (unit - 1);
        auto truncated = bits & ~(unit - 1);
        bool up = remainder && ((mode == 1 && (bits & sign)) || (mode == 2 && !(bits & sign)) ||
                                (mode == 3 && remainder >= unit / 2) ||
                                (mode == 4 && (remainder > unit / 2 ||
                                               (remainder == unit / 2 && (truncated & unit)))));
        return truncated + (up ? unit : 0);
    }
};
using Double = Format<52, 11>;
using Single = Format<23, 8>;
#if !defined(__wasm32__)
using Half = Format<10, 5>;
using Brain = Format<7, 8>;
template <class To, class From> uint64_t convert(uint64_t bits) {
    if ((bits & ~From::sign) >= From::infinity) {
        uint64_t payload = bits & From::fraction;
        if constexpr (To::fraction_bits > From::fraction_bits) {
            payload <<= To::fraction_bits - From::fraction_bits;
        } else {
            payload >>= From::fraction_bits - To::fraction_bits;
        }
        return ((bits & From::sign) ? To::sign : 0) | To::infinity |
               ((bits & From::fraction) ? payload | To::quiet : 0);
    }
    auto value = From::decode(bits);
    return To::encode((bits & From::sign) != 0, value.significand, value.power);
}
#endif
} // namespace
extern "C" {
#if defined(__wasm32__)
// Leave the names fma and round available for the module's own imports and exports.
double fma(double, double, double) __asm__("__yugo_wasm_fma");
float fmaf(float, float, float) __asm__("__yugo_wasm_fmaf");
double round(double) __asm__("__yugo_wasm_round");
float roundf(float) __asm__("__yugo_wasm_roundf");
#else
uint16_t _yugo_rt_u64_to_bf16(uint64_t x) {
    return static_cast<uint16_t>(Brain::encode(false, x, 0));
}
uint16_t _yugo_rt_i64_to_bf16(int64_t x) {
    auto magnitude = static_cast<uint64_t>(x);
    return static_cast<uint16_t>(Brain::encode(x < 0, x < 0 ? -magnitude : magnitude, 0));
}
#endif
double fma(double x, double y, double z) {
    return __builtin_bit_cast(double, Double::fused(__builtin_bit_cast(uint64_t, x),
                                                    __builtin_bit_cast(uint64_t, y),
                                                    __builtin_bit_cast(uint64_t, z)));
}
float fmaf(float x, float y, float z) {
    return __builtin_bit_cast(
        float, static_cast<uint32_t>(Single::fused(__builtin_bit_cast(uint32_t, x),
                                                   __builtin_bit_cast(uint32_t, y),
                                                   __builtin_bit_cast(uint32_t, z))));
}
#define YUGO_ROUND(name, mode)                                                                     \
    double name(double x) {                                                                        \
        return __builtin_bit_cast(double,                                                          \
                                  Double::integral(__builtin_bit_cast(uint64_t, x), mode));        \
    }                                                                                              \
    float name##f(float x) {                                                                       \
        return __builtin_bit_cast(float, static_cast<uint32_t>(Single::integral(                   \
                                             __builtin_bit_cast(uint32_t, x), mode)));             \
    }
YUGO_ROUND(round, 3)
#if !defined(__wasm32__)
YUGO_ROUND(trunc, 0)
YUGO_ROUND(floor, 1)
YUGO_ROUND(ceil, 2)
YUGO_ROUND(roundeven, 4)
// Without SSE2 Clang has no native half types on i386. LLVM passes
// these helper arguments in stack slots and returns their bits in AX.
#if defined(__i386__) && !defined(__SSE2__)
using HalfABI = uint16_t;
using BrainABI = uint16_t;
#else
using HalfABI = _Float16;
using BrainABI = __bf16;
#endif
HalfABI __truncsfhf2(float x) {
    return __builtin_bit_cast(
        HalfABI, static_cast<uint16_t>(convert<Half, Single>(__builtin_bit_cast(uint32_t, x))));
}
HalfABI __truncdfhf2(double x) {
    return __builtin_bit_cast(
        HalfABI, static_cast<uint16_t>(convert<Half, Double>(__builtin_bit_cast(uint64_t, x))));
}
float __extendhfsf2(HalfABI x) {
    return __builtin_bit_cast(
        float, static_cast<uint32_t>(convert<Single, Half>(__builtin_bit_cast(uint16_t, x))));
}
double __extendhfdf2(HalfABI x) {
    return __builtin_bit_cast(double, convert<Double, Half>(__builtin_bit_cast(uint16_t, x)));
}
BrainABI __truncsfbf2(float x) {
    return __builtin_bit_cast(
        BrainABI, static_cast<uint16_t>(convert<Brain, Single>(__builtin_bit_cast(uint32_t, x))));
}
BrainABI __truncdfbf2(double x) {
    return __builtin_bit_cast(
        BrainABI, static_cast<uint16_t>(convert<Brain, Double>(__builtin_bit_cast(uint64_t, x))));
}
float __extendbfsf2(BrainABI x) {
    return __builtin_bit_cast(
        float, static_cast<uint32_t>(convert<Single, Brain>(__builtin_bit_cast(uint16_t, x))));
}
double __extendbfdf2(BrainABI x) {
    return __builtin_bit_cast(double, convert<Double, Brain>(__builtin_bit_cast(uint16_t, x)));
}
#endif
#undef YUGO_ROUND
}
#endif
