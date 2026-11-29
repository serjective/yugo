// Limb m contains the bits of 2/pi with weights 2^-(BITS*m - 1) through
// 2^-(BITS*m + BITS - 2); the first limb includes two integer bits.
#include <mpfr.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>
#include <string>

namespace {
void show(const char* name, mpfr_srcptr c, bool single, int bits) {
    mpfr_t hi, lo, rest;
    mpfr_inits2(512, hi, lo, rest, nullptr);
    int precision = single ? 24 : 53;
    auto print = [&](const char* label, mpfr_srcptr v) {
        if (single) {
            float f = mpfr_get_flt(v, MPFR_RNDN);
            printf("  %-6s %.9g  // %a\n", label, double(f), double(f));
        } else {
            double d = mpfr_get_d(v, MPFR_RNDN);
            printf("  %-6s %.17g  // %a\n", label, d, d);
        }
    };
    printf("%s (%s):\n", name, single ? "f32" : "f64");
    mpfr_set(hi, c, MPFR_RNDN);
    mpfr_prec_round(hi, bits > 0 ? bits : precision, MPFR_RNDN);
    mpfr_sub(lo, c, hi, MPFR_RNDN);
    mpfr_prec_round(lo, precision, MPFR_RNDN);
    mpfr_sub(rest, c, hi, MPFR_RNDN);
    mpfr_sub(rest, rest, lo, MPFR_RNDN);
    print(bits > 0 ? "hi(cw)" : "hi", hi);
    print("lo", lo);
    printf("  rest   %.3e (2^%.1f relative)\n", mpfr_get_d(rest, MPFR_RNDN),
           std::log2(std::fabs(mpfr_get_d(rest, MPFR_RNDN) / mpfr_get_d(c, MPFR_RNDN))));
    mpfr_clears(hi, lo, rest, nullptr);
}
} // namespace

int main(int argc, char** argv) {
    if (argc > 1 && std::string(argv[1]) == "split") {
        bool single = argc > 2 && std::string(argv[2]) == "f32";
        int count = argc > 3 ? atoi(argv[3]) : 3;
        mpfr_t rest, part;
        mpfr_inits2(1024, rest, part, nullptr);
        mpfr_const_pi(rest, MPFR_RNDN);
        mpfr_div_2ui(rest, rest, 1, MPFR_RNDN);
        for (int i = 0; i < count; ++i) {
            mpfr_set(part, rest, MPFR_RNDN);
            mpfr_prec_round(part, single ? 24 : 53, MPFR_RNDN);
            if (single) {
                float f = mpfr_get_flt(part, MPFR_RNDN);
                printf("pi/2 part %d: %.9g  // %a\n", i + 1, double(f), double(f));
            } else {
                double d = mpfr_get_d(part, MPFR_RNDN);
                printf("pi/2 part %d: %.17g  // %a\n", i + 1, d, d);
            }
            mpfr_sub(rest, rest, part, MPFR_RNDN);
        }
        printf("residual: %.3e\n", mpfr_get_d(rest, MPFR_RNDN));
        mpfr_clears(rest, part, nullptr);
        return 0;
    }
    if (argc > 4 && std::string(argv[1]) == "limbs") {
        int width = atoi(argv[2]), first = atoi(argv[3]), last = atoi(argv[4]);
        mpfr_t v;
        mpfr_init2(v, 4096);
        for (int m = first; m <= last; ++m) {
            mpfr_const_pi(v, MPFR_RNDN);
            mpfr_ui_div(v, 2, v, MPFR_RNDN);
            long exponent = long(width) * m + width - 2;
            if (exponent >= 0) {
                mpfr_mul_2ui(v, v, exponent, MPFR_RNDN);
            } else {
                mpfr_div_2ui(v, v, -exponent, MPFR_RNDN);
            }
            mpfr_floor(v, v);
            mpfr_fmod_ui(v, v, 1ul << width, MPFR_RNDN);
            printf("limb %d: %lu\n", m, mpfr_get_ui(v, MPFR_RNDN));
        }
        mpfr_clear(v);
        return 0;
    }
    int bits = argc > 1 ? atoi(argv[1]) : 0;
    mpfr_t c, t;
    mpfr_inits2(512, c, t, nullptr);
    struct Entry {
        const char* name;
        void (*make)(mpfr_ptr);
    };
    Entry entries[] = {
        {"ln2", [](mpfr_ptr v) { mpfr_const_log2(v, MPFR_RNDN); }},
        {"log2(e)", [](mpfr_ptr v) {
             mpfr_const_log2(v, MPFR_RNDN);
             mpfr_ui_div(v, 1, v, MPFR_RNDN);
         }},
        {"ln10", [](mpfr_ptr v) {
             mpfr_set_ui(v, 10, MPFR_RNDN);
             mpfr_log(v, v, MPFR_RNDN);
         }},
        {"log10(e)", [](mpfr_ptr v) {
             mpfr_set_ui(v, 10, MPFR_RNDN);
             mpfr_log(v, v, MPFR_RNDN);
             mpfr_ui_div(v, 1, v, MPFR_RNDN);
         }},
        {"log10(2)", [](mpfr_ptr v) {
             mpfr_set_ui(v, 2, MPFR_RNDN);
             mpfr_log10(v, v, MPFR_RNDN);
         }},
        {"log2(10)", [](mpfr_ptr v) {
             mpfr_set_ui(v, 10, MPFR_RNDN);
             mpfr_log2(v, v, MPFR_RNDN);
         }},
        {"pi", [](mpfr_ptr v) { mpfr_const_pi(v, MPFR_RNDN); }},
        {"pi/2", [](mpfr_ptr v) {
             mpfr_const_pi(v, MPFR_RNDN);
             mpfr_div_2ui(v, v, 1, MPFR_RNDN);
         }},
        {"pi/4", [](mpfr_ptr v) {
             mpfr_const_pi(v, MPFR_RNDN);
             mpfr_div_2ui(v, v, 2, MPFR_RNDN);
         }},
        {"2/pi", [](mpfr_ptr v) {
             mpfr_const_pi(v, MPFR_RNDN);
             mpfr_ui_div(v, 2, v, MPFR_RNDN);
         }},
    };
    for (bool single : {true, false}) {
        for (const auto& entry : entries) {
            entry.make(c);
            show(entry.name, c, single, bits);
        }
    }
    mpfr_clears(c, t, nullptr);
    return 0;
}
