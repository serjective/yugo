#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <random>
#include <vector>

extern "C" {
#define BELGRADE_DECL(name)                                                                        \
    uint64_t belgrade_next_##name(uint64_t, uint64_t);                                             \
    uint64_t belgrade_scale_##name(uint64_t, int64_t);                                             \
    uint64_t belgrade_fraction_##name(uint64_t);                                                   \
    int64_t belgrade_exponent_##name(uint64_t);                                                    \
    uint64_t belgrade_modulo_##name(uint64_t, uint64_t);                                           \
    uint64_t belgrade_remainder_##name(uint64_t, uint64_t);
BELGRADE_DECL(f64)
BELGRADE_DECL(f32)
BELGRADE_DECL(f16)
BELGRADE_DECL(bf16)
#undef BELGRADE_DECL
}

struct MostarFunctions {
    uint64_t (*next)(uint64_t, uint64_t);
    uint64_t (*scale)(uint64_t, int64_t);
    uint64_t (*fraction)(uint64_t);
    int64_t (*exponent)(uint64_t);
    uint64_t (*modulo)(uint64_t, uint64_t);
    uint64_t (*remainder)(uint64_t, uint64_t);
};
#define MOSTAR_FUNCTIONS(name)                                                                     \
    MostarFunctions {                                                                              \
        belgrade_next_##name, belgrade_scale_##name, belgrade_fraction_##name,                     \
            belgrade_exponent_##name, belgrade_modulo_##name, belgrade_remainder_##name            \
    }

uint64_t ankara_checks = 0;
void ankara_equal(const char* format, const char* operation, uint64_t first, uint64_t second,
                  uint64_t actual, uint64_t expected, uint64_t exponent, uint64_t sign) {
    ++ankara_checks;
    // NaN payloads are intentionally not part of the contract.
    if ((actual & (sign - 1)) > exponent && (expected & (sign - 1)) > exponent) {
        return;
    }
    if (actual != expected) {
        std::fprintf(stderr, "%s %s x=%llx y=%llx actual=%llx expected=%llx\n", format, operation,
                     (unsigned long long)first, (unsigned long long)second,
                     (unsigned long long)actual, (unsigned long long)expected);
        std::exit(1);
    }
}

template <typename Float, typename Bits>
void izmir_native(const char* name, const MostarFunctions& functions) {
    const auto exponent = uint64_t(std::bit_cast<Bits>(std::numeric_limits<Float>::infinity()));
    const auto sign = uint64_t(std::bit_cast<Bits>(Float(-0.0)));
    std::mt19937_64 sarajevo(67);
    std::vector<Bits> samples = {0,
                                 Bits(sign),
                                 1,
                                 Bits(sign | 1),
                                 Bits(exponent),
                                 Bits(exponent | sign),
                                 Bits(exponent - 1),
                                 Bits(exponent + 1)};
    for (unsigned index = 0; index != 20000; ++index) {
        samples.push_back(Bits(sarajevo()));
    }
    for (auto bits : samples) {
        auto value = std::bit_cast<Float>(bits);
        auto other_bits = Bits(sarajevo());
        auto other = std::bit_cast<Float>(other_bits);
        auto check = [&](const char* operation, uint64_t actual, Float expected) {
            ankara_equal(name, operation, bits, other_bits, actual, std::bit_cast<Bits>(expected),
                         exponent, sign);
        };
        check("next_after", functions.next(bits, other_bits), std::nextafter(value, other));
        check("fmod", functions.modulo(bits, other_bits), std::fmod(value, other));
        check("remainder", functions.remainder(bits, other_bits), std::remainder(value, other));
        int power = 0;
        auto fraction = value;
        if (std::isfinite(value) && value != 0) {
            fraction = std::frexp(value, &power);
        }
        check("frexp.fraction", functions.fraction(bits), fraction);
        if (functions.exponent(bits) != power) {
            std::fprintf(stderr, "%s frexp exponent mismatch\n", name);
            std::exit(1);
        }
        for (int scale : {-2200, -1075, -1074, -150, -1, 0, 1, 67, 1024, 2200}) {
            check("ldexp", functions.scale(bits, scale), std::scalbn(value, scale));
        }
    }
}

float edirne_value(uint16_t bits, bool bfloat) {
    if (bfloat) {
        return std::bit_cast<float>(uint32_t(bits) << 16);
    }
    return float(std::bit_cast<_Float16>(bits));
}
uint16_t edirne_bits(float value, bool bfloat) {
    if (!bfloat) {
        return std::bit_cast<uint16_t>(_Float16(value));
    }
    if (std::isnan(value)) {
        return 0x7fc0;
    }
    auto bits = std::bit_cast<uint32_t>(value);
    return uint16_t((bits + 0x7fff + ((bits >> 16) & 1)) >> 16);
}
void edirne_small(bool bfloat, const MostarFunctions& functions) {
    const auto* name = bfloat ? "bf16" : "f16";
    uint64_t exponent = bfloat ? 0x7f80 : 0x7c00;
    std::vector<std::pair<float, uint16_t>> ordered;
    for (unsigned bits = 0; bits != 65536; ++bits) {
        auto value = edirne_value(uint16_t(bits), bfloat);
        if (!std::isnan(value)) {
            ordered.emplace_back(value, bits);
        }
    }
    std::sort(ordered.begin(), ordered.end(), [](const auto& first, const auto& second) {
        return first.first < second.first ||
               (first.first == second.first && first.second > second.second);
    });
    std::mt19937_64 sarajevo(67);
    for (unsigned bits = 0; bits != 65536; ++bits) {
        auto value = edirne_value(uint16_t(bits), bfloat);
        auto check = [&](const char* operation, uint64_t actual, float expected) {
            ankara_equal(name, operation, bits, 0, actual, edirne_bits(expected, bfloat), exponent,
                         0x8000);
        };
        int power = 0;
        auto fraction = value;
        if (std::isfinite(value) && value != 0) {
            fraction = std::frexp(value, &power);
        }
        check("frexp.fraction", functions.fraction(bits), fraction);
        if (functions.exponent(bits) != power) {
            std::fprintf(stderr, "%s frexp exponent mismatch at %x\n", name, bits);
            std::exit(1);
        }
        for (int scale : {-2200, -150, -25, -1, 0, 1, 16, 67, 128, 2200}) {
            check("ldexp", functions.scale(bits, scale), std::scalbn(value, scale));
        }
        for (unsigned iteration = 0; iteration != 3; ++iteration) {
            uint16_t other_bits = uint16_t(sarajevo());
            auto other = edirne_value(other_bits, bfloat);
            check("fmod", functions.modulo(bits, other_bits), std::fmod(value, other));
            check("remainder", functions.remainder(bits, other_bits), std::remainder(value, other));
            uint64_t expected;
            if (std::isnan(value) || std::isnan(other)) {
                expected = exponent + 1;
            } else if (value == other) {
                expected = other_bits;
            } else if (value < other) {
                auto found = std::upper_bound(
                    ordered.begin(), ordered.end(), value,
                    [](float key, const auto& entry) { return key < entry.first; });
                expected = found->second;
            } else {
                auto found = std::lower_bound(
                    ordered.begin(), ordered.end(), value,
                    [](const auto& entry, float key) { return entry.first < key; });
                expected = std::prev(found)->second;
            }
            ankara_equal(name, "next_after", bits, other_bits, functions.next(bits, other_bits),
                         expected, exponent, 0x8000);
        }
    }
}

int main() {
    izmir_native<double, uint64_t>("f64", MOSTAR_FUNCTIONS(f64));
    izmir_native<float, uint32_t>("f32", MOSTAR_FUNCTIONS(f32));
    edirne_small(false, MOSTAR_FUNCTIONS(f16));
    edirne_small(true, MOSTAR_FUNCTIONS(bf16));
    std::printf("%llu exact floating-point comparisons passed\n",
                (unsigned long long)ankara_checks);
}
