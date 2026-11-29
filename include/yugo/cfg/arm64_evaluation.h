#ifndef YUGO_CFG_ARM64_EVALUATION_H
#define YUGO_CFG_ARM64_EVALUATION_H
#include <array>
#include <cstdint>
#include <span>

// Integers and floats are bit patterns. Estimates use round-to-nearest, no flush-to-zero,
// propagated NaN payloads and FPCR.AH == 0.
namespace yugo::cfg::arm64 {
// CRC32B/H/W/X (IEEE polynomial) and CRC32CB/H/W/X (Castagnoli): the reflected update of
// `crc` with the low `bytes` bytes of `data`, least significant first, without the
// conventional pre and post inversion.
inline uint32_t crc32(uint32_t crc, uint64_t data, unsigned bytes, bool castagnoli) {
    const uint32_t polynomial = castagnoli ? 0x82F63B78u : 0xEDB88320u;
    for (unsigned byte = 0; byte < bytes; ++byte) {
        crc ^= static_cast<uint32_t>((data >> (8 * byte)) & 0xFF);
        for (int bit = 0; bit < 8; ++bit) {
            crc = (crc >> 1) ^ (polynomial & (0u - (crc & 1u)));
        }
    }
    return crc;
}
inline int64_t sign_extend(uint64_t value, unsigned bits) {
    auto shift = 64 - bits;
    return static_cast<int64_t>(value << shift) >> shift;
}
// SDOT, UDOT and USDOT: each 32-bit lane of `acc` adds the four products of its byte
// group; `a_signed`/`b_signed` give the bytes' interpretation. Addition wraps.
inline void dot(std::span<uint64_t> acc, std::span<const uint64_t> a, std::span<const uint64_t> b,
                bool a_signed, bool b_signed) {
    for (size_t lane = 0; lane < acc.size(); ++lane) {
        uint32_t sum = static_cast<uint32_t>(acc[lane]);
        for (size_t k = 0; k < 4; ++k) {
            auto x = a_signed ? sign_extend(a[4 * lane + k], 8) : int64_t(a[4 * lane + k] & 0xFF);
            auto y = b_signed ? sign_extend(b[4 * lane + k], 8) : int64_t(b[4 * lane + k] & 0xFF);
            sum += static_cast<uint32_t>(x * y);
        }
        acc[lane] = sum;
    }
}
// SMMLA, UMMLA and USMMLA: acc (2 x 2, row-major) += a (2 x 8) * b (2 x 8) transposed.
inline void matrix_multiply_accumulate(std::span<uint64_t> acc, std::span<const uint64_t> a,
                                       std::span<const uint64_t> b, bool a_signed,
                                       bool b_signed) {
    for (size_t i = 0; i < 2; ++i) {
        for (size_t j = 0; j < 2; ++j) {
            uint32_t sum = static_cast<uint32_t>(acc[2 * i + j]);
            for (size_t k = 0; k < 8; ++k) {
                auto x = a_signed ? sign_extend(a[8 * i + k], 8) : int64_t(a[8 * i + k] & 0xFF);
                auto y = b_signed ? sign_extend(b[8 * j + k], 8) : int64_t(b[8 * j + k] & 0xFF);
                sum += static_cast<uint32_t>(x * y);
            }
            acc[2 * i + j] = sum;
        }
    }
}
// TBL: an index of 16 or more selects zero; TBX keeps the fallback's byte instead.
inline uint64_t table_lookup(std::span<const uint64_t> table, uint64_t index, uint64_t fallback) {
    index &= 0xFF;
    return index < table.size() ? table[index] & 0xFF : fallback & 0xFF;
}
// SQRDMULH on `bits`-wide signed lanes: the high half of 2ab, rounded, saturated.
inline uint64_t rounding_doubling_high_multiply(uint64_t a, uint64_t b, unsigned bits) {
    __int128 product = static_cast<__int128>(sign_extend(a, bits)) * sign_extend(b, bits) * 2 +
                       (static_cast<__int128>(1) << (bits - 1));
    __int128 result = product >> bits;
    __int128 maximum = (static_cast<__int128>(1) << (bits - 1)) - 1;
    if (result > maximum) {
        result = maximum;
    }
    auto mask = bits == 64 ? ~uint64_t{0} : (uint64_t{1} << bits) - 1;
    return static_cast<uint64_t>(result) & mask;
}

// FRECPE and FRSQRTE for binary32 (`double_precision` false) and binary64 patterns.
struct FloatLayout {
    unsigned fraction_bits, exponent_bits;
    uint64_t sign_bit() const {
        return uint64_t{1} << (fraction_bits + exponent_bits);
    }
    uint64_t exponent_mask() const {
        return (uint64_t{1} << exponent_bits) - 1;
    }
    uint64_t fraction_mask() const {
        return (uint64_t{1} << fraction_bits) - 1;
    }
};
inline FloatLayout float_layout(bool double_precision) {
    return double_precision ? FloatLayout{52, 11} : FloatLayout{23, 8};
}
// FPProcessNaN with FPCR.DN == 0: a signaling NaN is quieted, its payload kept.
inline uint64_t quiet_nan(uint64_t bits, FloatLayout layout) {
    return bits | (uint64_t{1} << (layout.fraction_bits - 1));
}
inline uint64_t recip_estimate_fraction(uint64_t scaled) {
    auto a = scaled * 2 + 1;
    auto b = (uint64_t{1} << 19) / a;
    return (b + 1) / 2;
}
inline uint64_t reciprocal_estimate(uint64_t bits, bool double_precision) {
    auto layout = float_layout(double_precision);
    uint64_t sign = bits & layout.sign_bit();
    int64_t exponent = static_cast<int64_t>((bits >> layout.fraction_bits) & layout.exponent_mask());
    uint64_t operand_fraction = bits & layout.fraction_mask();
    uint64_t infinity = layout.exponent_mask() << layout.fraction_bits;
    if (exponent == static_cast<int64_t>(layout.exponent_mask())) {
        return operand_fraction ? quiet_nan(bits, layout) : sign;
    }
    if (exponent == 0 && operand_fraction == 0) {
        return sign | infinity;
    }
    // Below 2^-128 (binary32) or 2^-1024 (binary64) the result overflows: infinity when
    // rounding to nearest. Those are the subnormals whose top two fraction bits are zero.
    if (exponent == 0 && !(operand_fraction >> (layout.fraction_bits - 2))) {
        return sign | infinity;
    }
    uint64_t fraction = operand_fraction << (52 - layout.fraction_bits);
    if (exponent == 0) {
        if (!((fraction >> 51) & 1)) {
            exponent = -1;
            fraction = (fraction << 2) & ((uint64_t{1} << 52) - 1);
        } else {
            fraction = (fraction << 1) & ((uint64_t{1} << 52) - 1);
        }
    }
    uint64_t scaled = (uint64_t{1} << 8) | (fraction >> 44);
    int64_t bias_sum = double_precision ? 2045 : 253;
    int64_t result_exponent = bias_sum - exponent;
    uint64_t estimate = recip_estimate_fraction(scaled);
    fraction = (estimate & 0xFF) << 44;
    if (result_exponent == 0) {
        fraction = (uint64_t{1} << 51) | (fraction >> 1);
    } else if (result_exponent == -1) {
        fraction = (uint64_t{1} << 50) | (fraction >> 2);
        result_exponent = 0;
    }
    return sign | (static_cast<uint64_t>(result_exponent) << layout.fraction_bits) |
           (fraction >> (52 - layout.fraction_bits));
}
inline uint64_t recip_sqrt_estimate_fraction(uint64_t a) {
    if (a < 256) {
        a = a * 2 + 1;
    } else {
        a = (a >> 1) << 1;
        a = (a + 1) * 2;
    }
    uint64_t b = 512;
    while (a * (b + 1) * (b + 1) < (uint64_t{1} << 28)) {
        ++b;
    }
    return (b + 1) / 2;
}
inline uint64_t reciprocal_sqrt_estimate(uint64_t bits, bool double_precision) {
    auto layout = float_layout(double_precision);
    uint64_t sign = bits & layout.sign_bit();
    int64_t exponent = static_cast<int64_t>((bits >> layout.fraction_bits) & layout.exponent_mask());
    uint64_t operand_fraction = bits & layout.fraction_mask();
    uint64_t infinity = layout.exponent_mask() << layout.fraction_bits;
    uint64_t default_nan = infinity | (uint64_t{1} << (layout.fraction_bits - 1));
    if (exponent == static_cast<int64_t>(layout.exponent_mask()) && operand_fraction) {
        return quiet_nan(bits, layout);
    }
    if (exponent == 0 && operand_fraction == 0) {
        return sign | infinity;
    }
    if (sign) {
        return default_nan;
    }
    if (exponent == static_cast<int64_t>(layout.exponent_mask())) {
        return 0;
    }
    uint64_t fraction = operand_fraction << (52 - layout.fraction_bits);
    if (exponent == 0) {
        while (!((fraction >> 51) & 1)) {
            fraction = (fraction << 1) & ((uint64_t{1} << 52) - 1);
            --exponent;
        }
        fraction = (fraction << 1) & ((uint64_t{1} << 52) - 1);
    }
    // An even exponent scales into [0.5, 1) ('1':fraction), an odd one into [0.25, 0.5)
    // ('01':fraction), so 1.0 (odd biased exponent) estimates 255/256.
    uint64_t scaled = (exponent & 1) == 0 ? (uint64_t{1} << 8) | (fraction >> 44)
                                          : (uint64_t{1} << 7) | (fraction >> 45);
    int64_t numerator = double_precision ? 3068 : 380;
    // DIV rounds toward negative infinity; the dividend is positive here.
    int64_t result_exponent = (numerator - exponent) / 2;
    uint64_t estimate = recip_sqrt_estimate_fraction(scaled);
    return (static_cast<uint64_t>(result_exponent) << layout.fraction_bits) |
           ((estimate & 0xFF) << (layout.fraction_bits - 8));
}

// AESE, AESD, AESMC and AESIMC on a 16-byte state (byte i is row i % 4, column i / 4).
struct AesTables {
    std::array<uint8_t, 256> sbox{}, inverse{};
};
inline uint8_t gf_multiply(uint8_t a, uint8_t b) {
    uint8_t product = 0;
    while (b) {
        if (b & 1) {
            product ^= a;
        }
        a = static_cast<uint8_t>((a << 1) ^ ((a & 0x80) ? 0x1B : 0));
        b >>= 1;
    }
    return product;
}
inline const AesTables& aes_tables() {
    static const AesTables tables = [] {
        AesTables t;
        for (unsigned x = 0; x < 256; ++x) {
            uint8_t inverse = 0;
            for (unsigned y = 1; x && y < 256; ++y) {
                if (gf_multiply(static_cast<uint8_t>(x), static_cast<uint8_t>(y)) == 1) {
                    inverse = static_cast<uint8_t>(y);
                    break;
                }
            }
            auto rotate = [](uint8_t v, int n) {
                return static_cast<uint8_t>((v << n) | (v >> (8 - n)));
            };
            auto value = static_cast<uint8_t>(inverse ^ rotate(inverse, 1) ^ rotate(inverse, 2) ^
                                              rotate(inverse, 3) ^ rotate(inverse, 4) ^ 0x63);
            t.sbox[x] = value;
            t.inverse[value] = static_cast<uint8_t>(x);
        }
        return t;
    }();
    return tables;
}
using AesState = std::array<uint8_t, 16>;
inline AesState aes_round(const AesState& state, const AesState& key, bool decrypt) {
    const auto& tables = aes_tables();
    AesState mixed{}, result{};
    for (size_t i = 0; i < 16; ++i) {
        mixed[i] = state[i] ^ key[i];
    }
    for (size_t row = 0; row < 4; ++row) {
        for (size_t column = 0; column < 4; ++column) {
            auto source = decrypt ? (column + 4 - row) % 4 : (column + row) % 4;
            auto byte = mixed[row + 4 * source];
            result[row + 4 * column] = decrypt ? tables.inverse[byte] : tables.sbox[byte];
        }
    }
    return result;
}
inline AesState aes_mix_columns(const AesState& state, bool inverse) {
    static constexpr uint8_t forward[4] = {2, 3, 1, 1};
    static constexpr uint8_t backward[4] = {14, 11, 13, 9};
    const auto* row_coefficients = inverse ? backward : forward;
    AesState result{};
    for (size_t column = 0; column < 4; ++column) {
        for (size_t row = 0; row < 4; ++row) {
            uint8_t sum = 0;
            for (size_t k = 0; k < 4; ++k) {
                sum ^= gf_multiply(row_coefficients[(k + 4 - row) % 4], state[k + 4 * column]);
            }
            result[row + 4 * column] = sum;
        }
    }
    return result;
}
// PMULL (64 x 64): the 128-bit carry-less product as (low, high).
inline std::array<uint64_t, 2> polynomial_multiply(uint64_t a, uint64_t b) {
    std::array<uint64_t, 2> product{};
    for (unsigned bit = 0; bit < 64; ++bit) {
        if ((b >> bit) & 1) {
            product[0] ^= a << bit;
            if (bit) {
                product[1] ^= a >> (64 - bit);
            }
        }
    }
    return product;
}
}
#endif
