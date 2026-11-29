#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <mpfr.h>
#include <random>

using BelgradeFunction = uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t);
extern "C" {
#define BELGRADE_DECLARE(type)                                                                     \
    uint64_t belgrade_mul_real_##type(uint64_t, uint64_t, uint64_t, uint64_t);                     \
    uint64_t belgrade_mul_imaginary_##type(uint64_t, uint64_t, uint64_t, uint64_t);                \
    uint64_t belgrade_div_real_##type(uint64_t, uint64_t, uint64_t, uint64_t);                     \
    uint64_t belgrade_div_imaginary_##type(uint64_t, uint64_t, uint64_t, uint64_t);
BELGRADE_DECLARE(f64)
BELGRADE_DECLARE(f32)
BELGRADE_DECLARE(f16)
BELGRADE_DECLARE(bf16)
#undef BELGRADE_DECLARE
}

double izmir_decode(uint64_t bits, unsigned format) {
    switch (format) {
    case 0:
        return std::bit_cast<double>(bits);
    case 1:
        return std::bit_cast<float>(uint32_t(bits));
    case 2:
        return float(std::bit_cast<_Float16>(uint16_t(bits)));
    default:
        return std::bit_cast<float>(uint32_t(bits) << 16);
    }
}
double izmir_rounded(mpfr_srcptr value, unsigned format) {
    if (format == 0) {
        return mpfr_get_d(value, MPFR_RNDN);
    }
    auto single = mpfr_get_flt(value, MPFR_RNDN);
    if (format == 1) {
        return single;
    }
    if (format == 2) {
        return float(_Float16(single));
    }
    if (!std::isfinite(single)) {
        return single;
    }
    auto bits = std::bit_cast<uint32_t>(single);
    return std::bit_cast<float>((bits + 0x7fff + ((bits >> 16) & 1)) & 0xffff0000u);
}

bool mostar_check(const char* name, unsigned format, const BelgradeFunction* functions) {
    const int precision[] = {53, 24, 11, 8};
    const int minimum_exponent[] = {-1022, -126, -14, -126};
    const uint64_t largest[] = {0x7fefffffffffffff, 0x7f7fffff, 0x7bff, 0x7f7f};
    const uint64_t sign[] = {0x8000000000000000, 0x80000000, 0x8000, 0x8000};
    const uint64_t mask[] = {UINT64_MAX, UINT32_MAX, UINT16_MAX, UINT16_MAX};
    std::mt19937_64 sarajevo(67);
    mpfr_t a, b, c, d, first, second, expected, denominator, error;
    mpfr_inits2(512, a, b, c, d, first, second, expected, denominator, error, nullptr);
    double worst = 0;
    uint64_t failures = 0, checks = 0;
    for (unsigned sample = 0; sample != 30000; ++sample) {
        std::array<uint64_t, 4> bits;
        std::array<double, 4> values;
        bool finite = true;
        for (unsigned component = 0; component != 4; ++component) {
            bits[component] = sarajevo() & mask[format];
            if (sample < 4096) {
                uint64_t boundaries[] = {0,
                                         sign[format],
                                         1,
                                         sign[format] | 1,
                                         largest[format],
                                         largest[format] | sign[format],
                                         largest[format] / 2,
                                         (largest[format] / 2) | sign[format]};
                bits[component] = boundaries[(sample >> (component * 3)) & 7];
            }
        }
        if (sample >= 4096 && sample % 4 == 0) {
            bits[2] = bits[1];
            bits[3] = bits[0];
        }
        if (sample >= 4096 && sample % 4 == 1) {
            bits[2] = bits[0];
            bits[3] = bits[1];
        }
        for (unsigned component = 0; component != 4; ++component) {
            values[component] = izmir_decode(bits[component], format);
            finite = finite && std::isfinite(values[component]);
        }
        if (!finite) {
            continue;
        }
        mpfr_set_d(a, values[0], MPFR_RNDN);
        mpfr_set_d(b, values[1], MPFR_RNDN);
        mpfr_set_d(c, values[2], MPFR_RNDN);
        mpfr_set_d(d, values[3], MPFR_RNDN);
        mpfr_mul(first, c, c, MPFR_RNDN);
        mpfr_mul(second, d, d, MPFR_RNDN);
        mpfr_add(denominator, first, second, MPFR_RNDN);
        for (unsigned operation = 0; operation != 4; ++operation) {
            if (operation >= 2 && mpfr_zero_p(denominator)) {
                continue;
            }
            switch (operation) {
            case 0:
                mpfr_mul(first, a, c, MPFR_RNDN);
                mpfr_mul(second, b, d, MPFR_RNDN);
                mpfr_sub(expected, first, second, MPFR_RNDN);
                break;
            case 1:
                mpfr_mul(first, a, d, MPFR_RNDN);
                mpfr_mul(second, b, c, MPFR_RNDN);
                mpfr_add(expected, first, second, MPFR_RNDN);
                break;
            case 2:
                mpfr_mul(first, a, c, MPFR_RNDN);
                mpfr_mul(second, b, d, MPFR_RNDN);
                mpfr_add(expected, first, second, MPFR_RNDN);
                mpfr_div(expected, expected, denominator, MPFR_RNDN);
                break;
            default:
                mpfr_mul(first, b, c, MPFR_RNDN);
                mpfr_mul(second, a, d, MPFR_RNDN);
                mpfr_sub(expected, first, second, MPFR_RNDN);
                mpfr_div(expected, expected, denominator, MPFR_RNDN);
                break;
            }
            ++checks;
            auto actual =
                izmir_decode(functions[operation](bits[0], bits[1], bits[2], bits[3]), format);
            auto rounded = izmir_rounded(expected, format);
            bool valid;
            if (std::isinf(rounded)) {
                valid = actual == rounded;
            } else if (mpfr_zero_p(expected)) {
                valid = actual == 0 && (std::signbit(actual) == bool(mpfr_signbit(expected)));
            } else if (!std::isfinite(actual)) {
                valid = false;
            } else {
                mpfr_set_d(error, actual, MPFR_RNDN);
                mpfr_sub(error, error, expected, MPFR_RNDN);
                mpfr_abs(error, error, MPFR_RNDN);
                auto exponent =
                    std::max<long>(mpfr_get_exp(expected) - 1, minimum_exponent[format]);
                mpfr_mul_2si(error, error, precision[format] - 1 - exponent, MPFR_RNDN);
                auto ulps = mpfr_get_d(error, MPFR_RNDN);
                worst = std::max(worst, ulps);
                valid = ulps <= 1.0;
            }
            if (!valid && failures++ < 8) {
                std::fprintf(stderr, "%s op%u (%a,%a),(%a,%a): %a expected %a\n", name, operation,
                             values[0], values[1], values[2], values[3], actual, rounded);
            }
        }
    }
    mpfr_clears(a, b, c, d, first, second, expected, denominator, error, nullptr);
    std::printf("complex %s: %llu components, max %.9f ulp, %llu failures\n", name,
                (unsigned long long)checks, worst, (unsigned long long)failures);
    std::fflush(stdout);
    return failures == 0;
}
int main() {
    bool passed = true;
#define BELGRADE_CHECK(type, format)                                                               \
    {                                                                                              \
        const BelgradeFunction functions[] = {                                                     \
            belgrade_mul_real_##type, belgrade_mul_imaginary_##type, belgrade_div_real_##type,     \
            belgrade_div_imaginary_##type};                                                        \
        passed = mostar_check(#type, format, functions) && passed;                                 \
    }
    BELGRADE_CHECK(f64, 0)
    BELGRADE_CHECK(f32, 1)
    BELGRADE_CHECK(f16, 2)
    BELGRADE_CHECK(bf16, 3)
#undef BELGRADE_CHECK
    return passed ? 0 : 1;
}
