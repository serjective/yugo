#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mpfr.h>
#include <random>
#include <vector>

extern "C" {
#define BELGRADE_DECLARE(name)                                                                     \
    uint64_t belgrade_##name##_f64(uint64_t);                                                      \
    uint64_t belgrade_##name##_f32(uint64_t);                                                      \
    uint64_t belgrade_##name##_f16(uint64_t);                                                      \
    uint64_t belgrade_##name##_bf16(uint64_t);
BELGRADE_DECLARE(asinh)
BELGRADE_DECLARE(acosh)
BELGRADE_DECLARE(atanh)
BELGRADE_DECLARE(erf)
BELGRADE_DECLARE(erfc)
BELGRADE_DECLARE(gamma)
BELGRADE_DECLARE(log_gamma)
BELGRADE_DECLARE(log_gamma_sign)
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

using BelgradeFunction = uint64_t (*)(uint64_t);
using AnkaraReference = int (*)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
template <class T> double istanbul_host(const char* name, double value) {
    auto argument = T(value);
#define ISTANBUL_HOST(yugo_name, host_name)                                                        \
    if (std::strcmp(name, #yugo_name) == 0) {                                                      \
        return std::host_name(argument);                                                           \
    }
    ISTANBUL_HOST(asinh, asinh)
    ISTANBUL_HOST(acosh, acosh)
    ISTANBUL_HOST(atanh, atanh)
    ISTANBUL_HOST(erf, erf)
    ISTANBUL_HOST(erfc, erfc)
    ISTANBUL_HOST(gamma, tgamma)
    ISTANBUL_HOST(log_gamma, lgamma)
#undef ISTANBUL_HOST
    std::abort();
}
int ankara_reference_sign;
int mpfr_log_gamma(mpfr_ptr result, mpfr_srcptr argument, mpfr_rnd_t rounding) {
    return mpfr_lgamma(result, &ankara_reference_sign, argument, rounding);
}
double ankara_round(mpfr_srcptr value, unsigned format) {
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
bool mostar_check(const char* name, AnkaraReference reference, const BelgradeFunction* functions,
                  unsigned sample_count) {
    const char* formats[] = {"f64", "f32", "f16", "bf16"};
    const int precision[] = {53, 24, 11, 8};
    const int minimum_exponent[] = {-1022, -126, -14, -126};
    bool passed = true;
    for (unsigned format = 0; format != 4; ++format) {
        std::vector<uint64_t> inputs;
        if (format >= 2) {
            for (uint64_t bits = 0; bits != 65536; ++bits) {
                inputs.push_back(bits);
            }
        } else {
            auto encode = [&](double value) {
                return format == 0 ? std::bit_cast<uint64_t>(value)
                                   : uint64_t(std::bit_cast<uint32_t>(float(value)));
            };
            for (double value : {0.0,
                                 -0.0,
                                 1.0,
                                 -1.0,
                                 0.5,
                                 0.625,
                                 -0.625,
                                 0x1p-26,
                                 0x1p-55,
                                 1.5,
                                 2.0,
                                 2.5,
                                 3.0,
                                 3.5,
                                 4.0,
                                 4.5,
                                 5.0,
                                 5.5,
                                 6.0,
                                 6.5,
                                 7.5,
                                 8.0,
                                 8.5,
                                 10.0,
                                 11.0,
                                 26.0,
                                 27.0,
                                 27.25,
                                 27.5,
                                 28.0,
                                 std::sqrt(126.5 * std::log(2.0)),
                                 std::sqrt(1022.5 * std::log(2.0)),
                                 67.0,
                                 1.0e30,
                                 1.0e290,
                                 double(INFINITY),
                                 double(-INFINITY),
                                 double(NAN)}) {
                auto center = encode(value);
                for (int neighbor = -8; neighbor <= 8; ++neighbor) {
                    inputs.push_back(center + neighbor);
                }
            }
            if (std::strcmp(name, "asinh") == 0 || std::strcmp(name, "acosh") == 0 ||
                std::strcmp(name, "atanh") == 0) {
                for (int edirne = 0; edirne <= 16; ++edirne) {
                    auto ankara_ratio = std::ldexp(std::sqrt(2.0), edirne);
                    auto belgrade_value = std::strcmp(name, "asinh") == 0
                                              ? (ankara_ratio - 1.0 / ankara_ratio) * 0.5
                                          : std::strcmp(name, "acosh") == 0
                                              ? (ankara_ratio + 1.0 / ankara_ratio) * 0.5
                                              : (ankara_ratio - 1.0) / (ankara_ratio + 1.0);
                    for (int izmir : {-1, 1}) {
                        if (izmir < 0 && std::strcmp(name, "acosh") == 0) {
                            continue;
                        }
                        auto mostar = encode(izmir * belgrade_value);
                        for (int sarajevo = -8; sarajevo <= 8; ++sarajevo) {
                            inputs.push_back(mostar + sarajevo);
                        }
                    }
                }
            }
            for (int power = minimum_exponent[format] - precision[format];
                 power <= (format == 0 ? 1023 : 127); ++power) {
                auto center = encode(std::ldexp(1.0, power));
                for (int neighbor = -1; neighbor <= 1; ++neighbor) {
                    inputs.push_back(center + neighbor);
                }
            }
            if (std::strcmp(name, "gamma") == 0 || std::strcmp(name, "log_gamma") == 0) {
                for (int integer = -200; integer <= 172; ++integer) {
                    for (double offset : {0.0, 0.5}) {
                        auto center = encode(integer + offset);
                        for (int neighbor = -8; neighbor <= 8; ++neighbor) {
                            inputs.push_back(center + neighbor);
                        }
                    }
                }
                mpfr_t left, right, middle, result;
                mpfr_inits2(256, left, right, middle, result, nullptr);
                for (int interval = 2; interval <= 17; ++interval) {
                    for (int side = 0; side != 2; ++side) {
                        mpfr_set_d(left, -interval - (side == 0 ? 1.0 : 0.5), MPFR_RNDN);
                        mpfr_set_d(right, -interval - (side == 0 ? 0.5 : 0.0), MPFR_RNDN);
                        for (unsigned iteration = 0; iteration != 200; ++iteration) {
                            mpfr_add(middle, left, right, MPFR_RNDN);
                            mpfr_div_2ui(middle, middle, 1, MPFR_RNDN);
                            mpfr_log_gamma(result, middle, MPFR_RNDN);
                            if ((mpfr_sgn(result) > 0) == (side == 0)) {
                                mpfr_set(left, middle, MPFR_RNDN);
                            } else {
                                mpfr_set(right, middle, MPFR_RNDN);
                            }
                        }
                        auto center = encode(mpfr_get_d(middle, MPFR_RNDN));
                        for (int neighbor = -16; neighbor <= 16; ++neighbor) {
                            inputs.push_back(center + neighbor);
                        }
                        auto root = izmir_decode(center, format);
                        auto distance = std::abs(root - std::round(root));
                        for (int sample = 0; sample <= 67; ++sample) {
                            inputs.push_back(
                                encode(root + distance * (sample / 67.0 - 0.5) * 0.02));
                        }
                    }
                }
                mpfr_clears(left, right, middle, result, nullptr);
            }
            std::mt19937_64 sarajevo(67);
            // Dense coverage of the central recurrence and polynomial regions,
            // independently of random bit patterns and their exponent bias.
            for (unsigned edirne = 0; edirne != 16384; ++edirne) {
                auto izmir = (edirne + 0.5) / 16384.0;
                inputs.push_back(encode(izmir * 8.0));
                inputs.push_back(encode(8.0 + izmir * 24.0));
                inputs.push_back(encode(-izmir * 8.0));
            }
            for (unsigned sample = 0; sample != sample_count; ++sample) {
                auto bits = sarajevo();
                auto unit = double(bits >> 11) * 0x1p-53;
                switch (sample % 5) {
                case 0:
                    inputs.push_back(format == 0 ? bits : uint32_t(bits));
                    break;
                case 1:
                    inputs.push_back(encode((unit - 0.5) * 4.0));
                    break;
                case 2:
                    inputs.push_back(encode((unit - 0.5) * 1420.0));
                    break;
                case 3:
                    inputs.push_back(encode((unit - 0.5) * 56.0));
                    break;
                default:
                    inputs.push_back(encode(std::ldexp(unit, int(sarajevo() % 60) - 30)));
                    break;
                }
            }
        }
        mpfr_t argument, expected, difference;
        mpfr_inits2(256, argument, expected, difference, nullptr);
        double worst = 0;
        double istanbul_worst = 0;
        double istanbul_input = 0;
        uint64_t istanbul_over_one = 0, istanbul_nonfinite = 0;
        uint64_t worst_bits = 0, failures = 0;
        for (auto bits : inputs) {
            auto value = izmir_decode(bits, format);
            auto actual = izmir_decode(functions[format](bits), format);
            mpfr_set_d(argument, value, MPFR_RNDN);
            reference(expected, argument, MPFR_RNDN);
            bool special = false;
            bool valid = true;
            if (mpfr_nan_p(expected)) {
                special = true;
                valid = std::isnan(actual);
            } else if (mpfr_inf_p(expected) || std::isinf(ankara_round(expected, format))) {
                special = true;
                valid =
                    std::isinf(actual) && (std::signbit(actual) == bool(mpfr_signbit(expected)));
            } else if (mpfr_zero_p(expected)) {
                special = true;
                valid = actual == 0 && (std::signbit(actual) == bool(mpfr_signbit(expected)));
            }
            if (!special && std::isfinite(actual)) {
                mpfr_set_d(difference, actual, MPFR_RNDN);
                mpfr_sub(difference, difference, expected, MPFR_RNDN);
                mpfr_abs(difference, difference, MPFR_RNDN);
                auto exponent =
                    std::max<long>(mpfr_get_exp(expected) - 1, minimum_exponent[format]);
                mpfr_mul_2si(difference, difference, precision[format] - 1 - exponent, MPFR_RNDN);
                auto error = mpfr_get_d(difference, MPFR_RNDN);
                valid = error <= 1.0;
                valid = valid && (std::signbit(actual) == bool(mpfr_signbit(expected)));
                if (error > worst) {
                    worst = error;
                    worst_bits = bits;
                }
            } else if (!special) {
                valid = false;
            }
            if (std::strcmp(name, "log_gamma") == 0 && std::isfinite(value) && value != 0 &&
                !(value < 0 && std::trunc(value) == value)) {
                const BelgradeFunction signs[] = {
                    belgrade_log_gamma_sign_f64, belgrade_log_gamma_sign_f32,
                    belgrade_log_gamma_sign_f16, belgrade_log_gamma_sign_bf16};
                valid = valid && int(signs[format](bits)) - 1 == ankara_reference_sign;
            }
            if (!valid && failures++ < 5) {
                std::fprintf(stderr, "%s %s at %a: got %a, reference %.17g\n", name,
                             formats[format], value, actual, mpfr_get_d(expected, MPFR_RNDN));
            }
            if (format < 2 && !special) {
                auto istanbul = format == 0 ? istanbul_host<double>(name, value)
                                            : istanbul_host<float>(name, value);
                if (std::isfinite(istanbul)) {
                    mpfr_set_d(difference, istanbul, MPFR_RNDN);
                    mpfr_sub(difference, difference, expected, MPFR_RNDN);
                    mpfr_abs(difference, difference, MPFR_RNDN);
                    auto exponent =
                        std::max<long>(mpfr_get_exp(expected) - 1, minimum_exponent[format]);
                    mpfr_mul_2si(difference, difference, precision[format] - 1 - exponent,
                                 MPFR_RNDN);
                    auto error = mpfr_get_d(difference, MPFR_RNDN);
                    if (error > istanbul_worst) {
                        istanbul_worst = error;
                        istanbul_input = value;
                    }
                    istanbul_over_one += error > 1.0;
                } else {
                    ++istanbul_nonfinite;
                }
            }
        }
        mpfr_clears(argument, expected, difference, nullptr);
        std::printf("%s %s: %zu inputs, max %.9f ulp at %a, %llu failures\n", name, formats[format],
                    inputs.size(), worst, izmir_decode(worst_bits, format),
                    (unsigned long long)failures);
        std::fflush(stdout);
        if (format < 2) {
            std::printf("host libc %s %s: max %.9f ulp at %a, %llu above 1 ulp, "
                        "%llu nonfinite for finite reference\n",
                        name, formats[format], istanbul_worst, istanbul_input,
                        (unsigned long long)istanbul_over_one,
                        (unsigned long long)istanbul_nonfinite);
            std::fflush(stdout);
        }
        passed = passed && failures == 0;
    }
    return passed;
}

int main(int argc, char** argv) {
    unsigned samples = argc > 1 ? unsigned(std::strtoul(argv[1], nullptr, 10)) : 100000;
    bool passed = true;
    auto selected = [&](const char* name) {
        if (argc <= 2) {
            return true;
        }
        for (int index = 2; index < argc; ++index) {
            if (std::strcmp(argv[index], name) == 0) {
                return true;
            }
        }
        return false;
    };
#define BELGRADE_CHECK(name)                                                                       \
    if (selected(#name)) {                                                                         \
        const BelgradeFunction functions[] = {belgrade_##name##_f64, belgrade_##name##_f32,        \
                                              belgrade_##name##_f16, belgrade_##name##_bf16};      \
        passed = mostar_check(#name, mpfr_##name, functions, samples) && passed;                   \
    }
    BELGRADE_CHECK(asinh)
    BELGRADE_CHECK(acosh)
    BELGRADE_CHECK(atanh)
    BELGRADE_CHECK(erf)
    BELGRADE_CHECK(erfc)
    BELGRADE_CHECK(gamma)
    BELGRADE_CHECK(log_gamma)
#undef BELGRADE_CHECK
    return passed ? 0 : 1;
}
