#include <cmath>
#include <iomanip>
#include <iostream>
#include <mpfr.h>
#include <sstream>
#include <string>
#include <vector>

#include "scalar_polynomial.hpp"

struct Value {
    mpfr_t value;
    Value() {
        mpfr_init2(value, 512);
    }
    Value(const Value& other) : Value() {
        mpfr_set(value, other.value, MPFR_RNDN);
    }
    ~Value() {
        mpfr_clear(value);
    }
};
std::string split(mpfr_srcptr value, bool single) {
    Value high, low;
    double first = single ? double(mpfr_get_flt(value, MPFR_RNDN)) : mpfr_get_d(value, MPFR_RNDN);
    mpfr_set_d(high.value, first, MPFR_RNDN);
    mpfr_sub(low.value, value, high.value, MPFR_RNDN);
    double second =
        single ? double(mpfr_get_flt(low.value, MPFR_RNDN)) : mpfr_get_d(low.value, MPFR_RNDN);
    std::ostringstream result;
    result << std::scientific << std::setprecision(single ? 9 : 17) << first << ", " << second;
    return result.str();
}
void polynomial(const std::string& name, const std::vector<Value>& coefficients, bool single,
                double radius = 0.0, double scale = 0.0) {
    const auto width = single ? "32" : "64";
    // Single-word tails lose at most the x^k-attenuated error. Keep 8/12 guard bits
    // and a 32*n error margin; radius zero preserves cancellation-sensitive roots.
    unsigned cutoff = coefficients.size();
    long double tail = 0;
    const auto limit = std::ldexp(scale, single ? -8 : -12) / (32 * coefficients.size());
    if (radius > 0) {
        for (int index = int(coefficients.size()) - 1; index >= 0; --index) {
            tail += std::abs(mpfr_get_ld(coefficients[index].value, MPFR_RNDN)) *
                    std::pow((long double)radius, index);
            if (tail > limit) {
                break;
            }
            cutoff = index;
        }
    }
    std::cout << "const func " << name << width << "<L>(_ x: f" << width << ", _ x_low: f" << width
              << ") -> (f" << width << ", f" << width << ") {\n"
              << "    let (square, square_low) = multiply_double" << width
              << "<Lazy>(x, x_low, x, x_low)\n"
              << "    let (power, power_low) = multiply_double" << width
              << "<Lazy>(square, square_low, square, square_low)\n";
    for (unsigned lane = 0; lane != 4; ++lane) {
        const unsigned last = lane + (coefficients.size() - 1 - lane) / 4 * 4;
        int index = int(last) - 4;
        if (last >= cutoff) {
            auto high = [&](unsigned i) {
                auto pair = split(coefficients[i].value, single);
                return pair.substr(0, pair.find(','));
            };
            std::cout << "    " << (index >= int(cutoff) ? "var" : "let") << " tail" << lane
                      << ": f" << width << " = " << high(last) << "\n";
            for (; index >= int(cutoff); index -= 4) {
                std::cout << "    tail" << lane << " = core.fma(tail" << lane << ", power, "
                          << high(index) << ")\n";
            }
            std::cout << "    " << (index >= 0 ? "var" : "let") << " part" << lane << ": (f"
                      << width << ", f" << width << ") = (tail" << lane << ", 0.0)\n";
        } else {
            std::cout << "    " << (index >= 0 ? "var" : "let") << " part" << lane << ": (f"
                      << width << ", f" << width << ") = ("
                      << split(coefficients[last].value, single) << ")\n";
        }
        for (; index >= 0; index -= 4) {
            std::cout << "    part" << lane << " = gamma_horner" << width << "<Lazy>(part" << lane
                      << ", power, power_low, " << split(coefficients[index].value, single)
                      << ")\n";
        }
    }
    std::cout << "    var value = part3\n";
    for (int lane = 2; lane >= 0; --lane) {
        std::cout << "    let (high" << lane << ", low" << lane << ") = part" << lane << "\n"
                  << "    value = gamma_horner" << width << "<Lazy>(value, x, x_low, high" << lane
                  << ", low" << lane << ")\n";
    }
    std::cout << "    let (high, low) = value\n    return two_sum" << width
              << "<Lazy>(high, low)\n}\n\n";
}
// Interpolate near independently located negative roots to avoid cancellation
// in log|Gamma|. The radius stays below 1/128 of the distance to a pole.
void root_polynomials(bool single) {
    struct Root {
        double center;
        int radius_exponent;
        std::string name;
    };
    std::vector<Root> roots;
    const auto width = single ? "32" : "64";
    // Include the center exactly so truncation cannot perturb its tiny value.
    const unsigned degree = single ? 6 : 12;
    Value left, right, middle, result, center, radius, temporary;
    int sign;
    for (int interval = 2; interval <= 17; ++interval) {
        for (int side = 0; side != 2; ++side) {
            mpfr_set_d(left.value, -interval - (side == 0 ? 1.0 : 0.5), MPFR_RNDN);
            mpfr_set_d(right.value, -interval - (side == 0 ? 0.5 : 0.0), MPFR_RNDN);
            for (unsigned iteration = 0; iteration != 400; ++iteration) {
                mpfr_add(middle.value, left.value, right.value, MPFR_RNDN);
                mpfr_div_2ui(middle.value, middle.value, 1, MPFR_RNDN);
                mpfr_lgamma(result.value, &sign, middle.value, MPFR_RNDN);
                if ((mpfr_sgn(result.value) > 0) == (side == 0)) {
                    mpfr_set(left.value, middle.value, MPFR_RNDN);
                } else {
                    mpfr_set(right.value, middle.value, MPFR_RNDN);
                }
            }
            double rounded = single ? double(mpfr_get_flt(middle.value, MPFR_RNDN))
                                    : mpfr_get_d(middle.value, MPFR_RNDN);
            double distance = std::abs(rounded - std::round(rounded));
            if (distance == 0) {
                continue;
            }
            int exponent;
            std::frexp(distance, &exponent);
            exponent -= 8;
            mpfr_set_d(center.value, rounded, MPFR_RNDN);
            mpfr_set_ui_2exp(radius.value, 1, exponent, MPFR_RNDN);
            std::vector<Value> nodes(degree + 1), differences(degree + 1);
            for (unsigned index = 0; index <= degree; ++index) {
                mpfr_set_si(nodes[index].value, int(index) - int(degree / 2), MPFR_RNDN);
                mpfr_div_ui(nodes[index].value, nodes[index].value, degree / 2, MPFR_RNDN);
                mpfr_mul(temporary.value, nodes[index].value, radius.value, MPFR_RNDN);
                mpfr_add(temporary.value, temporary.value, center.value, MPFR_RNDN);
                mpfr_lgamma(differences[index].value, &sign, temporary.value, MPFR_RNDN);
            }
            for (unsigned order = 1; order <= degree; ++order) {
                for (unsigned index = degree; index >= order; --index) {
                    mpfr_sub(differences[index].value, differences[index].value,
                             differences[index - 1].value, MPFR_RNDN);
                    mpfr_sub(temporary.value, nodes[index].value, nodes[index - order].value,
                             MPFR_RNDN);
                    mpfr_div(differences[index].value, differences[index].value, temporary.value,
                             MPFR_RNDN);
                }
            }
            std::vector<Value> coefficients(1);
            mpfr_set(coefficients[0].value, differences[degree].value, MPFR_RNDN);
            for (int index = int(degree) - 1; index >= 0; --index) {
                std::vector<Value> next(coefficients.size() + 1);
                for (auto& value : next) {
                    mpfr_set_zero(value.value, 1);
                }
                for (unsigned power = 0; power < coefficients.size(); ++power) {
                    mpfr_mul(temporary.value, coefficients[power].value, nodes[index].value,
                             MPFR_RNDN);
                    mpfr_sub(next[power].value, next[power].value, temporary.value, MPFR_RNDN);
                    mpfr_add(next[power + 1].value, next[power + 1].value,
                             coefficients[power].value, MPFR_RNDN);
                }
                mpfr_add(next[0].value, next[0].value, differences[index].value, MPFR_RNDN);
                coefficients = std::move(next);
            }
            auto name = "gamma_root_" + std::to_string(interval) + "_" + std::to_string(side) + "_";
            polynomial(name, coefficients, single);
            roots.push_back({rounded, exponent, name});
        }
    }
    std::cout << "const func gamma_root_log" << width << "<L>(_ x: f" << width << ") -> (Bool, f"
              << width << ", f" << width << ") {\n";
    for (const auto& root : roots) {
        std::cout << std::scientific << std::setprecision(single ? 9 : 17) << "    if core.abs(x - "
                  << root.center << ") <= " << std::ldexp(1.0, root.radius_exponent) << " {\n"
                  << "        let (high, low) = " << root.name << width << "<Lazy>(core.ldexp(x - "
                  << root.center << ", " << -root.radius_exponent << "), 0.0)\n"
                  << "        return (true, high, low)\n    }\n";
    }
    std::cout << "    return (false, 0.0, 0.0)\n}\n\n";
}
int main() {
    std::cout << "// Generated by scripts/generators/generate_gamma_coefficients.py; do not edit.\n"
              << "// 512-bit MPFR series/interpolation coefficients; compensated leading "
                 "terms.\nimport core\n\n";
    Value pi, temporary, euler, factorial, constant;
    mpfr_const_pi(pi.value, MPFR_RNDN);
    mpfr_const_euler(euler.value, MPFR_RNDN);
    for (bool single : {true, false}) {
        const auto width = single ? "32" : "64";
        mpfr_mul_ui(temporary.value, pi.value, 2, MPFR_RNDN);
        mpfr_log(constant.value, temporary.value, MPFR_RNDN);
        mpfr_div_ui(constant.value, constant.value, 2, MPFR_RNDN);
        std::cout << "const func gamma_log_sqrt_tau" << width << "<L>() -> (f" << width << ", f"
                  << width << ") { return (" << split(constant.value, single) << ") }\n";
        std::vector<Value> base(single ? 28 : 60);
        mpfr_ui_sub(base[0].value, 1, euler.value, MPFR_RNDN);
        for (unsigned index = 1; index < base.size(); ++index) {
            unsigned degree = index + 1;
            mpfr_zeta_ui(base[index].value, degree, MPFR_RNDN);
            mpfr_sub_ui(base[index].value, base[index].value, 1, MPFR_RNDN);
            mpfr_div_ui(base[index].value, base[index].value, degree, MPFR_RNDN);
            if (degree % 2) {
                mpfr_neg(base[index].value, base[index].value, MPFR_RNDN);
            }
        }
        polynomial("gamma_base", base, single, 0.5, 0.1);
        // Factoring the exact zeros preserves relative accuracy near one and two.
        for (unsigned root = 1; root <= 2; ++root) {
            auto coefficients = scalar_polynomial::interpolate(
                root, 0.5, root == 1 ? (single ? 16 : 34) : (single ? 12 : 24),
                [root](mpfr_ptr result, mpfr_srcptr input) {
                    Value denominator;
                    mpfr_sub_ui(denominator.value, input, root, MPFR_RNDN);
                    mpfr_lngamma(result, input, MPFR_RNDN);
                    mpfr_div(result, result, denominator.value, MPFR_RNDN);
                });
            scalar_polynomial::emit("log_gamma_root_" + std::to_string(root) + "_", "gamma",
                                    coefficients, single, 3);
        }
        for (unsigned interval = 0; interval < 2; ++interval) {
            auto coefficients = scalar_polynomial::interpolate(
                interval == 0 ? 3.5 : 6.5, interval == 0 ? 1.0 : 2.0, single ? 12 : 24,
                [](mpfr_ptr result, mpfr_srcptr input) { mpfr_lngamma(result, input, MPFR_RNDN); });
            scalar_polynomial::emit("log_gamma_interval_" + std::to_string(interval) + "_", "gamma",
                                    coefficients, single, 3);
        }
        // Gamma(2+z) from exp(log Gamma(2+z)). For a power series exp(L),
        // n*c[n] = sum(k*l[k]*c[n-k]); all arithmetic here is at 512 bits.
        std::vector<Value> gamma_values(single ? 18 : 34);
        mpfr_set_ui(gamma_values[0].value, 1, MPFR_RNDN);
        for (unsigned degree = 1; degree < gamma_values.size(); ++degree) {
            mpfr_set_zero(gamma_values[degree].value, 1);
            for (unsigned term = 1; term <= degree; ++term) {
                mpfr_mul(temporary.value, base[term - 1].value, gamma_values[degree - term].value,
                         MPFR_RNDN);
                mpfr_mul_ui(temporary.value, temporary.value, term, MPFR_RNDN);
                mpfr_add(gamma_values[degree].value, gamma_values[degree].value, temporary.value,
                         MPFR_RNDN);
            }
            mpfr_div_ui(gamma_values[degree].value, gamma_values[degree].value, degree, MPFR_RNDN);
        }
        scalar_polynomial::emit("gamma_value", "gamma", gamma_values, single, 3);
        std::vector<Value> sinc(single ? 11 : 20);
        for (unsigned index = 0; index < sinc.size(); ++index) {
            mpfr_pow_ui(sinc[index].value, pi.value, 2 * index, MPFR_RNDN);
            mpfr_fac_ui(factorial.value, 2 * index + 1, MPFR_RNDN);
            mpfr_div(sinc[index].value, sinc[index].value, factorial.value, MPFR_RNDN);
            if (index % 2) {
                mpfr_neg(sinc[index].value, sinc[index].value, MPFR_RNDN);
            }
        }
        polynomial("gamma_sinc", sinc, single, 0.25, 0.5);
        std::vector<Value> stirling(single ? 10 : 20);
        for (unsigned index = 0; index < stirling.size(); ++index) {
            unsigned degree = 2 * index + 2;
            mpfr_mul_ui(temporary.value, pi.value, 2, MPFR_RNDN);
            mpfr_pow_ui(temporary.value, temporary.value, degree, MPFR_RNDN);
            mpfr_zeta_ui(stirling[index].value, degree, MPFR_RNDN);
            mpfr_fac_ui(factorial.value, degree - 2, MPFR_RNDN);
            mpfr_mul(stirling[index].value, stirling[index].value, factorial.value, MPFR_RNDN);
            mpfr_mul_ui(stirling[index].value, stirling[index].value, 2, MPFR_RNDN);
            mpfr_div(stirling[index].value, stirling[index].value, temporary.value, MPFR_RNDN);
            if (index % 2) {
                mpfr_neg(stirling[index].value, stirling[index].value, MPFR_RNDN);
            }
        }
        polynomial("gamma_stirling", stirling, single, 1.0 / 64, 0.08);
        std::vector<Value> scalar_stirling(stirling.begin(), stirling.begin() + (single ? 4 : 10));
        scalar_polynomial::emit("log_gamma_stirling", "gamma", scalar_stirling, single, 0);
        root_polynomials(single);
    }
}
