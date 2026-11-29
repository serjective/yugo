#ifndef YUGO_FLOAT_TEXT_H
#define YUGO_FLOAT_TEXT_H
#include "yugo/float_tables.h"
#include <stdint.h>

namespace yugo::float_text {
enum Width : unsigned { Binary16 = 0, BFloat16 = 1, Binary32 = 2, Binary64 = 3 };
struct Decimal {
    uint64_t digits;
    int exponent;
};
inline int pow5_bits(int e) {
    return ((e * 1217359) >> 19) + 1;
}
inline int log10_pow2(int e) {
    return (e * 78913) >> 18;
}
inline int log10_pow5(int e) {
    return (e * 732923) >> 20;
}
inline int pow5_factor(uint64_t value) {
    int count = 0;
    while (value % 5 == 0) {
        value /= 5;
        ++count;
    }
    return count;
}
inline bool multiple_of_pow5(uint64_t value, int power) {
    return pow5_factor(value) >= power;
}
inline bool multiple_of_pow2(uint64_t value, int power) {
    return (value & ((uint64_t(1) << power) - 1)) == 0;
}
// (m * (high * 2^64 + low)) >> shift, for 64 < shift < 128.
inline uint64_t multiply_shift64(uint64_t m, const uint64_t* factor, int shift) {
    unsigned __int128 low = static_cast<unsigned __int128>(m) * factor[0];
    unsigned __int128 high = static_cast<unsigned __int128>(m) * factor[1];
    unsigned __int128 sum = (low >> 64) + high;
    return static_cast<uint64_t>(sum >> (shift - 64));
}
// (m * factor) >> shift for a 32-bit m and 64-bit factor, 32 < shift < 96.
inline uint64_t multiply_shift32(uint64_t m, uint64_t factor, int shift) {
    uint64_t low = m * (factor & 0xFFFFFFFFu);
    uint64_t high = m * (factor >> 32);
    uint64_t sum = (low >> 32) + high;
    return (sum >> (shift - 32)) & 0xFFFFFFFFu;
}
inline Decimal shortest64(uint64_t ieee_mantissa, int ieee_exponent) {
    int e2;
    uint64_t m2;
    if (ieee_exponent == 0) {
        e2 = 1 - 1023 - 52 - 2;
        m2 = ieee_mantissa;
    } else {
        e2 = ieee_exponent - 1023 - 52 - 2;
        m2 = (uint64_t(1) << 52) | ieee_mantissa;
    }
    bool accept_bounds = (m2 & 1) == 0;
    uint64_t mv = m2 * 4;
    uint64_t mm_shift = ieee_mantissa != 0 || ieee_exponent <= 1 ? 1 : 0;
    uint64_t vr, vp, vm;
    int e10;
    bool vm_trailing_zeros = false, vr_trailing_zeros = false;
    if (e2 >= 0) {
        int q = log10_pow2(e2) - (e2 > 3 ? 1 : 0);
        e10 = q;
        int k = 125 + pow5_bits(q) - 1;
        int shift = -e2 + q + k;
        const uint64_t* factor = double_pow5_inv_split[q];
        vr = multiply_shift64(m2 * 4, factor, shift);
        vp = multiply_shift64(m2 * 4 + 2, factor, shift);
        vm = multiply_shift64(m2 * 4 - 1 - mm_shift, factor, shift);
        if (q <= 21) {
            if (mv % 5 == 0) {
                vr_trailing_zeros = multiple_of_pow5(mv, q);
            } else if (accept_bounds) {
                vm_trailing_zeros = multiple_of_pow5(mv - 1 - mm_shift, q);
            } else if (multiple_of_pow5(mv + 2, q)) {
                --vp;
            }
        }
    } else {
        int q = log10_pow5(-e2) - (-e2 > 1 ? 1 : 0);
        e10 = q + e2;
        int i = -e2 - q;
        int k = pow5_bits(i) - 125;
        int shift = q - k;
        const uint64_t* factor = double_pow5_split[i];
        vr = multiply_shift64(m2 * 4, factor, shift);
        vp = multiply_shift64(m2 * 4 + 2, factor, shift);
        vm = multiply_shift64(m2 * 4 - 1 - mm_shift, factor, shift);
        if (q <= 1) {
            vr_trailing_zeros = true;
            if (accept_bounds) {
                vm_trailing_zeros = mm_shift == 1;
            } else {
                --vp;
            }
        } else if (q < 63) {
            vr_trailing_zeros = multiple_of_pow2(mv, q);
        }
    }
    int removed = 0;
    uint64_t last_removed = 0, output;
    if (vm_trailing_zeros || vr_trailing_zeros) {
        while (vp / 10 > vm / 10) {
            vm_trailing_zeros = vm_trailing_zeros && vm % 10 == 0;
            vr_trailing_zeros = vr_trailing_zeros && last_removed == 0;
            last_removed = vr % 10;
            vr /= 10;
            vp /= 10;
            vm /= 10;
            ++removed;
        }
        if (vm_trailing_zeros) {
            while (vm % 10 == 0) {
                vr_trailing_zeros = vr_trailing_zeros && last_removed == 0;
                last_removed = vr % 10;
                vr /= 10;
                vp /= 10;
                vm /= 10;
                ++removed;
            }
        }
        if (vr_trailing_zeros && last_removed == 5 && vr % 2 == 0) {
            last_removed = 4;
        }
        output = vr;
        if ((vr == vm && (!accept_bounds || !vm_trailing_zeros)) || last_removed >= 5) {
            ++output;
        }
    } else {
        bool round_up = false;
        if (vp / 100 > vm / 100) {
            round_up = vr % 100 >= 50;
            vr /= 100;
            vp /= 100;
            vm /= 100;
            removed += 2;
        }
        while (vp / 10 > vm / 10) {
            round_up = vr % 10 >= 5;
            vr /= 10;
            vp /= 10;
            vm /= 10;
            ++removed;
        }
        output = vr;
        if (vr == vm || round_up) {
            ++output;
        }
    }
    return {output, e10 + removed};
}
inline Decimal shortest32(uint64_t ieee_mantissa, int ieee_exponent, int mantissa_bits, int bias) {
    int e2;
    uint64_t m2;
    if (ieee_exponent == 0) {
        e2 = 1 - bias - mantissa_bits - 2;
        m2 = ieee_mantissa;
    } else {
        e2 = ieee_exponent - bias - mantissa_bits - 2;
        m2 = (uint64_t(1) << mantissa_bits) | ieee_mantissa;
    }
    bool accept_bounds = (m2 & 1) == 0;
    uint64_t mv = m2 * 4, mp = m2 * 4 + 2;
    uint64_t mm_shift = ieee_mantissa != 0 || ieee_exponent <= 1 ? 1 : 0;
    uint64_t mm = m2 * 4 - 1 - mm_shift;
    uint64_t vr, vp, vm, last_removed = 0;
    int e10;
    bool vm_trailing_zeros = false, vr_trailing_zeros = false;
    if (e2 >= 0) {
        int q = log10_pow2(e2);
        e10 = q;
        int k = 59 + pow5_bits(q) - 1;
        int i = -e2 + q + k;
        uint64_t factor = float_pow5_inv_split[q];
        vr = multiply_shift32(mv, factor, i);
        vp = multiply_shift32(mp, factor, i);
        vm = multiply_shift32(mm, factor, i);
        if (q != 0 && (vp - 1) / 10 <= vm / 10) {
            // One removed digit is needed even when the loop below does not run.
            int l = 59 + pow5_bits(q - 1) - 1;
            last_removed = multiply_shift32(mv, float_pow5_inv_split[q - 1], -e2 + q - 1 + l) % 10;
        }
        if (q <= 9) {
            if (mv % 5 == 0) {
                vr_trailing_zeros = multiple_of_pow5(mv, q);
            } else if (accept_bounds) {
                vm_trailing_zeros = multiple_of_pow5(mm, q);
            } else if (multiple_of_pow5(mp, q)) {
                --vp;
            }
        }
    } else {
        int q = log10_pow5(-e2);
        e10 = q + e2;
        int i = -e2 - q;
        int k = pow5_bits(i) - 61;
        int j = q - k;
        uint64_t factor = float_pow5_split[i];
        vr = multiply_shift32(mv, factor, j);
        vp = multiply_shift32(mp, factor, j);
        vm = multiply_shift32(mm, factor, j);
        // A single-digit vr still needs its next digit because the shortening loop stops immediately.
        if (q != 0 && ((vp - 1) / 10 <= vm / 10 || vr < 10)) {
            j = q - 1 - (pow5_bits(i + 1) - 61);
            last_removed = multiply_shift32(mv, float_pow5_split[i + 1], j) % 10;
        }
        if (q <= 1) {
            vr_trailing_zeros = true;
            if (accept_bounds) {
                vm_trailing_zeros = mm_shift == 1;
            } else {
                --vp;
            }
        } else if (q < 31) {
            vr_trailing_zeros = multiple_of_pow2(mv, q - 1);
        }
    }
    int removed = 0;
    uint64_t output;
    if (vm_trailing_zeros || vr_trailing_zeros) {
        while (vp / 10 > vm / 10) {
            vm_trailing_zeros = vm_trailing_zeros && vm % 10 == 0;
            vr_trailing_zeros = vr_trailing_zeros && last_removed == 0;
            last_removed = vr % 10;
            vr /= 10;
            vp /= 10;
            vm /= 10;
            ++removed;
        }
        if (vm_trailing_zeros) {
            while (vm % 10 == 0) {
                vr_trailing_zeros = vr_trailing_zeros && last_removed == 0;
                last_removed = vr % 10;
                vr /= 10;
                vp /= 10;
                vm /= 10;
                ++removed;
            }
        }
        if (vr_trailing_zeros && last_removed == 5 && vr % 2 == 0) {
            last_removed = 4;
        }
        output = vr;
        if ((vr == vm && (!accept_bounds || !vm_trailing_zeros)) || last_removed >= 5) {
            ++output;
        }
    } else {
        // A single digit stays: removing another could only give the next power of ten, of the
        // same length but farther away (bf16's smallest subnormal is 9e-41, not 1e-40).
        while (vp / 10 > vm / 10 && vr >= 10) {
            last_removed = vr % 10;
            vr /= 10;
            vp /= 10;
            vm /= 10;
            ++removed;
        }
        output = vr;
        if (vr == vm || last_removed >= 5) {
            ++output;
        }
        // A kept 9 that rounds up is the next power of ten, written with one digit.
        if (output == 10) {
            output = 1;
            ++removed;
        }
    }
    return {output, e10 + removed};
}
inline unsigned decimal_text(bool negative, Decimal decimal, char* text) {
    char reversed[20];
    unsigned count = 0;
    uint64_t remaining = decimal.digits;
    while (remaining > 0 || count == 0) {
        reversed[count++] = static_cast<char>('0' + remaining % 10);
        remaining /= 10;
    }
    char digits[20];
    for (unsigned i = 0; i < count; ++i) {
        digits[i] = reversed[count - 1 - i];
    }
    unsigned used = 0;
    if (negative) {
        text[used++] = '-';
    }
    int point = static_cast<int>(count) + decimal.exponent;
    if (point > 0 && point <= 21) {
        for (unsigned i = 0; i < count; ++i) {
            if (static_cast<int>(i) == point) {
                text[used++] = '.';
            }
            text[used++] = digits[i];
        }
        if (point >= static_cast<int>(count)) {
            for (int i = 0; i < point - static_cast<int>(count); ++i) {
                text[used++] = '0';
            }
            text[used++] = '.';
            text[used++] = '0';
        }
    } else if (point <= 0 && point > -6) {
        text[used++] = '0';
        text[used++] = '.';
        for (int i = 0; i < -point; ++i) {
            text[used++] = '0';
        }
        for (unsigned i = 0; i < count; ++i) {
            text[used++] = digits[i];
        }
    } else {
        text[used++] = digits[0];
        if (count > 1) {
            text[used++] = '.';
            for (unsigned i = 1; i < count; ++i) {
                text[used++] = digits[i];
            }
        }
        text[used++] = 'e';
        int exponent = point - 1;
        if (exponent < 0) {
            text[used++] = '-';
            exponent = -exponent;
        }
        char scratch[4];
        unsigned length = 0;
        while (exponent > 0 || length == 0) {
            scratch[length++] = static_cast<char>('0' + exponent % 10);
            exponent /= 10;
        }
        for (unsigned i = 0; i < length; ++i) {
            text[used++] = scratch[length - 1 - i];
        }
    }
    return used;
}
// The text of a float of `width` with IEEE bit pattern `bits`; returns its length. The caller
// provides at least 48 bytes.
inline unsigned format(uint64_t bits, unsigned width, char* text) {
    unsigned mantissa_bits = width == Binary64   ? 52
                             : width == Binary32 ? 23
                             : width == Binary16 ? 10
                                                 : 7;
    unsigned exponent_bits = width == Binary64 ? 11 : width == Binary16 ? 5 : 8;
    unsigned sign_bit = mantissa_bits + exponent_bits;
    bool negative = (bits >> sign_bit) & 1;
    uint64_t mantissa = bits & ((uint64_t(1) << mantissa_bits) - 1);
    int exponent = static_cast<int>((bits >> mantissa_bits) & ((uint64_t(1) << exponent_bits) - 1));
    auto copy = [&](const char* word) {
        unsigned used = 0;
        while (word[used]) {
            text[used] = word[used];
            ++used;
        }
        return used;
    };
    if (exponent == (1 << exponent_bits) - 1) {
        return copy(mantissa ? "nan" : negative ? "-inf" : "inf");
    }
    if (exponent == 0 && mantissa == 0) {
        return copy(negative ? "-0.0" : "0.0");
    }
    if (width == Binary64) {
        return decimal_text(negative, shortest64(mantissa, exponent), text);
    }
    int bias = width == Binary16 ? 15 : 127;
    return decimal_text(
        negative, shortest32(mantissa, exponent, static_cast<int>(mantissa_bits), bias), text);
}
}
#endif
