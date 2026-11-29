#ifndef YUGO_CFG_SCALAR_H
#define YUGO_CFG_SCALAR_H
#include <algorithm>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace yugo::cfg {
// Binary32 values live in doubles in the interpreter and constant evaluation. These keep every
// bit: a NaN's payload, and whether it signals, survives the round trip, which float <-> double
// conversions by the host do not guarantee. Values other than NaN round to nearest even.
inline double binary32_to_double(uint32_t bits) {
    if ((bits & 0x7fffffffu) > 0x7f800000u) {
        uint64_t sign = uint64_t{bits >> 31} << 63;
        return std::bit_cast<double>(sign | (uint64_t{0x7ff} << 52) |
                                     (uint64_t{bits & 0x7fffffu} << 29));
    }
    return static_cast<double>(std::bit_cast<float>(bits));
}
inline uint32_t double_to_binary32(double value) {
    uint64_t bits = std::bit_cast<uint64_t>(value);
    if (std::isnan(value)) {
        uint32_t payload = static_cast<uint32_t>((bits >> 29) & 0x7fffffu);
        return static_cast<uint32_t>(bits >> 63) << 31 | 0x7f800000u |
               (payload ? payload : 0x400000u);
    }
    return std::bit_cast<uint32_t>(static_cast<float>(value));
}
inline double round_binary32(double value) {
    return binary32_to_double(double_to_binary32(value));
}
enum class FloatFormat : uint8_t { Binary16, BFloat16, Binary32, Binary64 };
struct FloatLayout {
    unsigned bits, precision;
    int emin, emax; // emax is also the exponent bias
};
constexpr FloatLayout float_layout(FloatFormat format) {
    switch (format) {
    case FloatFormat::Binary16:
        return {16, 11, -14, 15};
    case FloatFormat::BFloat16:
        return {16, 8, -126, 127};
    case FloatFormat::Binary32:
        return {32, 24, -126, 127};
    case FloatFormat::Binary64:
        break;
    }
    return {64, 53, -1022, 1023};
}
constexpr std::optional<FloatFormat> float_format(unsigned bits, unsigned precision) {
    if (bits == 16 && precision == 11) {
        return FloatFormat::Binary16;
    }
    if (bits == 16 && precision == 8) {
        return FloatFormat::BFloat16;
    }
    if (bits == 32 && precision == 24) {
        return FloatFormat::Binary32;
    }
    if (bits == 64 && precision == 53) {
        return FloatFormat::Binary64;
    }
    return std::nullopt;
}
template <class Types, class TypeId> FloatFormat float_format_of(const Types& types, TypeId type) {
    auto scalar = types.numeric(type);
    return float_format(scalar.bits, scalar.precision).value_or(FloatFormat::Binary64);
}
constexpr bool narrow_float(FloatFormat format) {
    return format == FloatFormat::Binary16 || format == FloatFormat::BFloat16;
}

struct Rounded16 {
    uint16_t bits = 0;
    bool exact = true, midpoint = false;
};
inline Rounded16 round_significand(uint64_t sig, int exp2, FloatFormat format) {
    auto layout = float_layout(format);
    int m = static_cast<int>(layout.precision) - 1;
    int top = 63 - std::countl_zero(sig);
    int e = top + exp2;
    // Bits of sig below the result's quantum: 2^(emin - m) for subnormals, else 2^(e - m).
    int shift = e < layout.emin ? (layout.emin - m) - exp2 : top - m;
    Rounded16 result;
    uint64_t q = 0;
    if (shift <= 0) {
        q = sig << -shift;
    } else if (shift > 64) {
        result.exact = false;
    } else {
        uint64_t remainder = shift == 64 ? sig : sig & ((uint64_t{1} << shift) - 1);
        uint64_t half = uint64_t{1} << (shift - 1);
        q = shift == 64 ? 0 : sig >> shift;
        result.exact = remainder == 0;
        result.midpoint = remainder == half;
        if (remainder > half || (remainder == half && (q & 1))) {
            ++q;
        }
    }
    // q includes the implicit bit for normal results, so a carry raises the exponent; a
    // subnormal q of 2^m is the smallest normal number.
    uint64_t bits = e < layout.emin ? q : (uint64_t(e + layout.emax - 1) << m) + q;
    uint64_t infinity = ((uint64_t{1} << (15 - m)) - 1) << m;
    if (bits >= infinity) {
        bits = infinity;
        result.exact = false;
    }
    result.bits = static_cast<uint16_t>(bits);
    return result;
}
// A double rounded once to a 16-bit format, as its bit pattern. A NaN keeps the sign and the
// top of its payload (quiet if that would be empty), like double_to_binary32.
inline Rounded16 narrow16(double value, FloatFormat format) {
    int m = static_cast<int>(float_layout(format).precision) - 1;
    uint64_t bits = std::bit_cast<uint64_t>(value);
    auto sign = static_cast<uint16_t>((bits >> 63) << 15);
    uint64_t exponent = (bits >> 52) & 0x7ff, fraction = bits & ((uint64_t{1} << 52) - 1);
    auto infinity = static_cast<uint16_t>(((1u << (15 - m)) - 1) << m);
    Rounded16 result;
    if (exponent == 0x7ff) {
        auto payload = static_cast<uint16_t>(fraction >> (52 - m));
        if (fraction && !payload) {
            payload = static_cast<uint16_t>(1u << (m - 1));
        }
        result.bits = sign | infinity | payload;
        return result;
    }
    if (exponent == 0 && fraction == 0) {
        result.bits = sign;
        return result;
    }
    result = exponent
                 ? round_significand(fraction | (uint64_t{1} << 52), int(exponent) - 1075, format)
                 : round_significand(fraction, -1074, format);
    result.bits |= sign;
    return result;
}
// A 16-bit pattern as a double, exactly; a NaN's payload goes to the top of binary64's.
inline double widen16(uint16_t bits, FloatFormat format) {
    auto layout = float_layout(format);
    int m = static_cast<int>(layout.precision) - 1;
    unsigned exponent = (bits >> m) & ((1u << (15 - m)) - 1);
    uint64_t fraction = bits & ((1u << m) - 1);
    bool negative = bits & 0x8000;
    if (exponent == (1u << (15 - m)) - 1) {
        return std::bit_cast<double>((uint64_t{negative} << 63) | (uint64_t{0x7ff} << 52) |
                                     (fraction << (52 - m)));
    }
    double value = exponent ? std::ldexp(double(fraction + (uint64_t{1} << m)),
                                         int(exponent) - layout.emax - m)
                            : std::ldexp(double(fraction), layout.emin - m);
    return negative ? -value : value;
}
// `value` rounded once to the format, as a double: the canonical form of the format's values
// in the interpreter and constant evaluation (NaN payloads as narrowing keeps them).
inline double round_to_format(double value, FloatFormat format) {
    switch (format) {
    case FloatFormat::Binary16:
    case FloatFormat::BFloat16:
        return widen16(narrow16(value, format).bits, format);
    case FloatFormat::Binary32:
        return binary32_to_double(double_to_binary32(value));
    case FloatFormat::Binary64:
        break;
    }
    return value;
}
// A value's bit pattern in its format and back, keeping every bit (NaN payloads and signalling
// NaNs included): FloatBits and FloatFromBits.
inline uint64_t float_to_bits(double value, FloatFormat format) {
    switch (format) {
    case FloatFormat::Binary16:
    case FloatFormat::BFloat16:
        return narrow16(value, format).bits;
    case FloatFormat::Binary32:
        return double_to_binary32(value);
    case FloatFormat::Binary64:
        break;
    }
    return std::bit_cast<uint64_t>(value);
}
inline double float_from_bits(uint64_t bits, FloatFormat format) {
    switch (format) {
    case FloatFormat::Binary16:
    case FloatFormat::BFloat16:
        return widen16(static_cast<uint16_t>(bits), format);
    case FloatFormat::Binary32:
        return binary32_to_double(static_cast<uint32_t>(bits));
    case FloatFormat::Binary64:
        break;
    }
    return std::bit_cast<double>(bits);
}
// An integer rounded once to a 16-bit format (the wider formats convert with the host).
inline double round_integer_to_format(uint64_t magnitude, bool negative, FloatFormat format) {
    if (magnitude == 0) {
        return negative ? -0.0 : 0.0;
    }
    auto rounded = round_significand(magnitude, 0, format);
    double value = widen16(rounded.bits, format);
    return negative ? -value : value;
}
// Whether an integer magnitude converts to the format exactly: few enough significant bits,
// and finite (f16's largest finite value is 65504).
constexpr bool integer_exact_in_format(uint64_t magnitude, FloatFormat format) {
    if (magnitude == 0) {
        return true;
    }
    auto layout = float_layout(format);
    int top = 63 - std::countl_zero(magnitude);
    return top - std::countr_zero(magnitude) < static_cast<int>(layout.precision) &&
           top <= layout.emax;
}
// The product is exact in binary64. Rounding the sum to odd before rounding to
// 16 bits avoids double rounding because 53 >= precision + 2.
inline double fma_in_format(double x, double y, double z, FloatFormat format) {
    for (double v : {x, y, z}) {
        if (std::isnan(v)) {
            return std::bit_cast<double>(std::bit_cast<uint64_t>(v) | (uint64_t{1} << 51));
        }
    }
    double product = x * y;
    double sum = product + z;
    if (std::isnan(sum) || std::isinf(sum)) {
        return std::isnan(sum) ? std::bit_cast<double>(uint64_t{0x7ff8000000000000}) : sum;
    }
    double back = sum - product;
    double error = (product - (sum - back)) + (z - back);
    uint64_t bits = std::bit_cast<uint64_t>(sum);
    if (error != 0 && !(bits & 1)) {
        bits = (error > 0) == (sum > 0) ? bits + 1 : bits - 1;
    }
    return round_to_format(std::bit_cast<double>(bits), format);
}
// Compares the decimal number in `text` (digits, optional fraction and exponent, no sign or
// separators) with the positive finite double `value` exactly: -1, 0 or 1. Used only where a
// literal's binary64 rounding lands exactly on a 16-bit midpoint.
inline int compare_decimal(std::string_view text, double value) {
    std::vector<uint32_t> digits_value{0}; // little-endian base 2^32
    auto multiply_add = [](std::vector<uint32_t>& n, uint32_t factor, uint32_t addend) {
        uint64_t carry = addend;
        for (auto& limb : n) {
            uint64_t product = uint64_t{limb} * factor + carry;
            limb = static_cast<uint32_t>(product);
            carry = product >> 32;
        }
        if (carry) {
            n.push_back(static_cast<uint32_t>(carry));
        }
    };
    long exponent10 = 0;
    bool fraction = false;
    size_t at = 0;
    for (; at < text.size() && text[at] != 'e' && text[at] != 'E'; ++at) {
        if (text[at] == '.') {
            fraction = true;
            continue;
        }
        multiply_add(digits_value, 10, static_cast<uint32_t>(text[at] - '0'));
        exponent10 -= fraction;
    }
    if (at < text.size()) {
        bool negative = text[at + 1] == '-';
        long written = 0;
        for (size_t k = at + 1 + (text[at + 1] == '-' || text[at + 1] == '+'); k < text.size();
             ++k) {
            written = std::min(written * 10 + (text[k] - '0'), 100000L);
        }
        exponent10 += negative ? -written : written;
    }
    if (exponent10 > 5000 || exponent10 < -5000) {
        return 0; // Not reachable from a midpoint of a 16-bit format.
    }
    int exponent2 = 0;
    double mantissa = std::frexp(value, &exponent2);
    uint64_t m = static_cast<uint64_t>(std::ldexp(mantissa, 53));
    exponent2 -= 53;
    // text = D 5^k 2^k, value = M 2^e: put the powers of five and two on one side each.
    std::vector<uint32_t> left = digits_value;
    std::vector<uint32_t> right{static_cast<uint32_t>(m), static_cast<uint32_t>(m >> 32)};
    for (long k = 0; k < (exponent10 < 0 ? -exponent10 : exponent10); ++k) {
        multiply_add(exponent10 > 0 ? left : right, 5, 0);
    }
    long shift = exponent10 - exponent2; // left * 2^shift vs right
    for (; shift > 0; --shift) {
        multiply_add(left, 2, 0);
    }
    for (; shift < 0; ++shift) {
        multiply_add(right, 2, 0);
    }
    auto trim = [](std::vector<uint32_t>& n) {
        while (n.size() > 1 && n.back() == 0) {
            n.pop_back();
        }
    };
    trim(left);
    trim(right);
    if (left.size() != right.size()) {
        return left.size() < right.size() ? -1 : 1;
    }
    for (size_t k = left.size(); k-- > 0;) {
        if (left[k] != right[k]) {
            return left[k] < right[k] ? -1 : 1;
        }
    }
    return 0;
}
inline bool signalling_nan(double value) {
    return std::isnan(value) && !(std::bit_cast<uint64_t>(value) & (uint64_t{1} << 51));
}
inline double quiet_nan(double value) {
    return std::bit_cast<double>(std::bit_cast<uint64_t>(value) | (uint64_t{1} << 51));
}
// The NaN an operation returns, whatever the host: the first NaN operand, quietened (as
// measured on Apple arm64, and as LLVM folds constants); an invalid operation on numbers
// (inf - inf, 0 / 0, 0 * inf) gives the positive default NaN.
inline double propagate_nan(double a, double b) {
    if (std::isnan(a)) {
        return quiet_nan(a);
    }
    if (std::isnan(b)) {
        return quiet_nan(b);
    }
    return std::bit_cast<double>(uint64_t{0x7ff8000000000000});
}
// A decimal floating-point literal as written (digits with `_` separators, optional fraction
// and exponent, no sign) rounded once, to nearest even, to the format. False when the text is
// malformed or the value rounds to infinity; a value too small for the format rounds to zero.
// The 16-bit formats round the binary64 value, unless that is exactly a midpoint of the format
// (the only case where rounding twice can differ): the exact text then decides.
inline bool parse_float_literal(std::string_view source, bool single, double& value);
inline bool parse_float_literal(std::string_view source, FloatFormat format, double& value) {
    if (!narrow_float(format)) {
        return parse_float_literal(source, format == FloatFormat::Binary32, value);
    }
    double wide = 0;
    if (!parse_float_literal(source, false, wide)) {
        // Out of binary64's range is out of every 16-bit format's.
        return false;
    }
    auto rounded = narrow16(wide, format);
    if (rounded.midpoint && wide != 0) {
        std::string digits;
        for (char c : source) {
            if (c != '_') {
                digits.push_back(c);
            }
        }
        int order = compare_decimal(digits, wide);
        if (order != 0) {
            double toward = order > 0 ? INFINITY : 0.0;
            rounded = narrow16(std::nextafter(wide, toward), format);
        }
    }
    value = widen16(rounded.bits, format);
    return std::isfinite(value);
}
inline bool parse_float_literal(std::string_view source, bool single, double& value) {
    std::string digits;
    for (char c : source) {
        if (c != '_') {
            digits.push_back(c);
        }
    }
    std::string_view text = digits;
    const char* begin = text.data();
    const char* end = begin + text.size();
    std::errc error{};
    if (single) {
        float result = 0;
        auto parsed = std::from_chars(begin, end, result, std::chars_format::general);
        if (parsed.ptr != end) {
            return false;
        }
        error = parsed.ec;
        value = result;
    } else {
        double result = 0;
        auto parsed = std::from_chars(begin, end, result, std::chars_format::general);
        if (parsed.ptr != end) {
            return false;
        }
        error = parsed.ec;
        value = result;
    }
    if (error == std::errc::result_out_of_range) {
        // Libraries differ in what they store. The value's decimal magnitude tells overflow
        // from underflow: the position of its first nonzero digit plus the exponent.
        auto exponent_at = text.find_first_of("eE");
        auto digits = text.substr(0, exponent_at);
        long magnitude = 0;
        auto point = digits.find('.');
        auto whole = digits.substr(0, point);
        auto first = whole.find_first_not_of('0');
        if (first != std::string_view::npos) {
            magnitude = static_cast<long>(whole.size() - first);
        } else if (point != std::string_view::npos) {
            auto fraction = digits.substr(point + 1);
            auto nonzero = fraction.find_first_not_of('0');
            magnitude = nonzero == std::string_view::npos ? 0 : -static_cast<long>(nonzero);
        }
        if (exponent_at != std::string_view::npos) {
            long exponent = 0;
            auto field = text.substr(exponent_at + 1);
            bool negative = !field.empty() && field[0] == '-';
            if (!field.empty() && (field[0] == '-' || field[0] == '+')) {
                field.remove_prefix(1);
            }
            for (char c : field) {
                exponent = std::min(exponent * 10 + (c - '0'), 100000L);
            }
            magnitude += negative ? -exponent : exponent;
        }
        if (magnitude > 0) {
            return false;
        }
        value = 0;
        return true;
    }
    return error == std::errc{} && std::isfinite(value);
}

template <class Types, class TypeId>
bool scalar_cast_allowed(const Types& types, TypeId from, TypeId to) {
    if (!types.valid(from) || !types.valid(to)) {
        return false;
    }
    using Kind = decltype(types[from].kind);
    bool from_char = types[from].kind == Kind::Char;
    bool to_char = types[to].kind == Kind::Char;
    if (from_char || to_char) {
        return (from_char || types.integer(from)) && (to_char || types.integer(to));
    }
    return (types.integer(from) || types.floating(from)) &&
           (types.integer(to) || types.floating(to));
}
}
#endif
