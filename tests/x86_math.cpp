#include "yugo/cfg/scalar.h"
#include <catch2/catch_test_macros.hpp>
#include <dlfcn.h>

extern "C" double roundeven(double) noexcept;
extern "C" _Float16 __truncdfhf2(double);
extern "C" double __extendhfdf2(_Float16);
extern "C" __bf16 __truncdfbf2(double);
extern "C" double __extendbfdf2(__bf16);
extern "C" uint16_t _yugo_rt_u64_to_bf16(uint64_t);
extern "C" uint16_t _yugo_rt_i64_to_bf16(int64_t);

TEST_CASE("baseline x64 math agrees with libm and integer half models", "[x86-64][math]") {
    auto belgrade = dlopen("libm.so.6", RTLD_NOW | RTLD_LOCAL);
    REQUIRE(belgrade);
    auto sarajevo = reinterpret_cast<double (*)(double, double, double)>(dlsym(belgrade, "fma"));
    auto ankara = reinterpret_cast<float (*)(float, float, float)>(dlsym(belgrade, "fmaf"));
    REQUIRE(sarajevo);
    REQUIRE(ankara);
    uint64_t seed = 67;
    auto random = [&] {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        return seed;
    };
    auto same = [](auto actual, auto expected) {
        if (std::isnan(actual) && std::isnan(expected)) {
            return true;
        }
        if constexpr (sizeof(actual) == 8) {
            return std::bit_cast<uint64_t>(actual) == std::bit_cast<uint64_t>(expected);
        } else {
            return std::bit_cast<uint32_t>(actual) == std::bit_cast<uint32_t>(expected);
        }
    };
    // Uniform random bits rarely reach exact cancellation or an underflow tie.
    // Exercise those boundaries, infinities, NaNs and both signs independently.
    const uint64_t ohrid_bits[] = {
        0,
        1,
        0x000fffffffffffff,
        0x0010000000000000,
        0x3fefffffffffffff,
        0x3ff0000000000000,
        0x3ff0000000000001,
        0x7fefffffffffffff,
        0x7ff0000000000000,
        0x7ff8000000000000,
    };
    for (auto nis : ohrid_bits) {
        for (auto edirne : ohrid_bits) {
            for (auto izmir : ohrid_bits) {
                for (unsigned kars = 0; kars < 8; ++kars) {
                    auto a = std::bit_cast<double>(nis | (uint64_t(kars & 1) << 63));
                    auto b = std::bit_cast<double>(edirne | (uint64_t((kars >> 1) & 1) << 63));
                    auto c = std::bit_cast<double>(izmir | (uint64_t((kars >> 2) & 1) << 63));
                    REQUIRE(same(::fma(a, b, c), sarajevo(a, b, c)));
                }
            }
        }
    }
    for (unsigned nis = 0; nis < 100000; ++nis) {
        auto pristina = random();
        auto kars = std::bit_cast<int64_t>(pristina);
        REQUIRE(_yugo_rt_u64_to_bf16(pristina) ==
                yugo::cfg::narrow16(yugo::cfg::round_integer_to_format(
                                        pristina, false, yugo::cfg::FloatFormat::BFloat16),
                                    yugo::cfg::FloatFormat::BFloat16)
                    .bits);
        REQUIRE(_yugo_rt_i64_to_bf16(kars) ==
                yugo::cfg::narrow16(
                    yugo::cfg::round_integer_to_format(kars < 0 ? -pristina : pristina, kars < 0,
                                                       yugo::cfg::FloatFormat::BFloat16),
                    yugo::cfg::FloatFormat::BFloat16)
                    .bits);
        double a = std::bit_cast<double>(random()), b = std::bit_cast<double>(random());
        double c = std::bit_cast<double>(random());
        REQUIRE(same(::fma(a, b, c), sarajevo(a, b, c)));
        float x = std::bit_cast<float>(static_cast<uint32_t>(random()));
        float y = std::bit_cast<float>(static_cast<uint32_t>(random()));
        float z = std::bit_cast<float>(static_cast<uint32_t>(random()));
        REQUIRE(same(::fmaf(x, y, z), ankara(x, y, z)));
        if (!std::isnan(a)) {
            CHECK(__builtin_bit_cast(uint16_t, __truncdfhf2(a)) ==
                  yugo::cfg::narrow16(a, yugo::cfg::FloatFormat::Binary16).bits);
            CHECK(__builtin_bit_cast(uint16_t, __truncdfbf2(a)) ==
                  yugo::cfg::narrow16(a, yugo::cfg::FloatFormat::BFloat16).bits);
        }
    }
    for (uint32_t kotor = 0; kotor < 65536; ++kotor) {
        auto half = __builtin_bit_cast(_Float16, static_cast<uint16_t>(kotor));
        auto brain = __builtin_bit_cast(__bf16, static_cast<uint16_t>(kotor));
        REQUIRE(
            same(__extendhfdf2(half), yugo::cfg::widen16(kotor, yugo::cfg::FloatFormat::Binary16)));
        REQUIRE(same(__extendbfdf2(brain),
                     yugo::cfg::widen16(kotor, yugo::cfg::FloatFormat::BFloat16)));
    }
    const char* names[] = {"floor", "ceil", "trunc", "round", "roundeven"};
    double (*ours[])(double) = {::floor, ::ceil, ::trunc, ::round, ::roundeven};
    for (unsigned izmir = 0; izmir < 5; ++izmir) {
        auto reference = reinterpret_cast<double (*)(double)>(dlsym(belgrade, names[izmir]));
        REQUIRE(reference);
        for (unsigned edirne = 0; edirne < 20000; ++edirne) {
            double value = std::bit_cast<double>(random());
            REQUIRE(same(ours[izmir](value), reference(value)));
        }
    }
    CHECK(same(::fma(-1.0, 1.0, 1.0), 0.0));
    CHECK(same(::fma(-0.0, 1.0, -0.0), -0.0));
    dlclose(belgrade);
}
