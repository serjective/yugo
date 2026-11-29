#pragma once

#include <iomanip>
#include <iostream>
#include <mpfr.h>
#include <sstream>
#include <string>
#include <vector>

namespace scalar_polynomial {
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

template <class Function>
std::vector<Value> interpolate(double center, double radius, unsigned count, Function function) {
    std::vector<Value> nodes(count), differences(count);
    Value pi, argument, temporary;
    mpfr_const_pi(pi.value, MPFR_RNDN);
    for (unsigned i = 0; i < count; ++i) {
        mpfr_mul_ui(argument.value, pi.value, 2 * i + 1, MPFR_RNDN);
        mpfr_div_ui(argument.value, argument.value, 2 * count, MPFR_RNDN);
        mpfr_cos(nodes[i].value, argument.value, MPFR_RNDN);
        mpfr_mul_d(nodes[i].value, nodes[i].value, radius, MPFR_RNDN);
        mpfr_add_d(argument.value, nodes[i].value, center, MPFR_RNDN);
        function(differences[i].value, argument.value);
    }
    for (unsigned order = 1; order < count; ++order) {
        for (unsigned i = count - 1; i >= order; --i) {
            mpfr_sub(differences[i].value, differences[i].value, differences[i - 1].value,
                     MPFR_RNDN);
            mpfr_sub(temporary.value, nodes[i].value, nodes[i - order].value, MPFR_RNDN);
            mpfr_div(differences[i].value, differences[i].value, temporary.value, MPFR_RNDN);
        }
    }
    std::vector<Value> coefficients(1);
    mpfr_set(coefficients[0].value, differences.back().value, MPFR_RNDN);
    for (int i = int(count) - 2; i >= 0; --i) {
        std::vector<Value> next(coefficients.size() + 1);
        for (auto& coefficient : next) {
            mpfr_set_zero(coefficient.value, 1);
        }
        for (unsigned j = 0; j < coefficients.size(); ++j) {
            mpfr_mul(temporary.value, coefficients[j].value, nodes[i].value, MPFR_RNDN);
            mpfr_sub(next[j].value, next[j].value, temporary.value, MPFR_RNDN);
            mpfr_add(next[j + 1].value, next[j + 1].value, coefficients[j].value, MPFR_RNDN);
        }
        mpfr_add(next[0].value, next[0].value, differences[i].value, MPFR_RNDN);
        coefficients.swap(next);
    }
    return coefficients;
}

inline std::string word(mpfr_srcptr value, bool single) {
    std::ostringstream output;
    output << std::scientific << std::setprecision(single ? 9 : 17)
           << (single ? double(mpfr_get_flt(value, MPFR_RNDN)) : mpfr_get_d(value, MPFR_RNDN));
    return output.str();
}

// Leading-term compensation suffices for scalar results, but not consumers
// requiring full two-word accuracy such as exponential/reflection kernels.
template <class Coefficient>
void emit(const std::string& name, const std::string& family,
          const std::vector<Coefficient>& coefficients, bool single, unsigned compensated = 2) {
    const auto width = single ? "32" : "64";
    std::cout << "const func " << name << width << "<L>(_ x: f" << width << ", _ x_low: f" << width
              << ") -> (f" << width << ", f" << width << ") {\n";
    if (coefficients.size() - compensated >= 8) {
        // Independent residue classes shorten the ordinary tail's dependency
        // chain. Only the leading terms need the input's low word.
        std::cout << "    let square = x * x\n    let power = square * square\n";
        for (unsigned lane = 0; lane < 4; ++lane) {
            unsigned first = compensated + lane;
            unsigned last = first + (coefficients.size() - 1 - first) / 4 * 4;
            std::cout << "    " << (last == first ? "let" : "var") << " lane" << lane << ": f"
                      << width << " = " << word(coefficients[last].value, single) << "\n";
            for (int i = int(last) - 4; i >= int(first); i -= 4) {
                std::cout << "    lane" << lane << " = core.fma(lane" << lane << ", power, "
                          << word(coefficients[i].value, single) << ")\n";
            }
        }
        std::cout << "    var tail = lane3\n";
        for (int lane = 2; lane >= 0; --lane) {
            std::cout << "    tail = core.fma(tail, x, lane" << lane << ")\n";
        }
    } else {
        std::cout << "    var tail: f" << width << " = " << word(coefficients.back().value, single)
                  << "\n";
        for (int i = int(coefficients.size()) - 2; i >= int(compensated); --i) {
            std::cout << "    tail = core.fma(tail, x, " << word(coefficients[i].value, single)
                      << ")\n";
        }
    }
    std::cout << "    " << (compensated ? "var" : "let") << " value: (f" << width << ", f" << width
              << ") = (tail, 0.0)\n";
    Value high, low;
    for (int i = int(compensated) - 1; i >= 0; --i) {
        double first = single ? double(mpfr_get_flt(coefficients[i].value, MPFR_RNDN))
                              : mpfr_get_d(coefficients[i].value, MPFR_RNDN);
        mpfr_set_d(high.value, first, MPFR_RNDN);
        mpfr_sub(low.value, coefficients[i].value, high.value, MPFR_RNDN);
        std::cout << "    value = " << family << "_horner" << width << "<Lazy>(value, x, x_low, "
                  << word(high.value, single) << ", " << word(low.value, single) << ")\n";
    }
    std::cout << "    return value\n}\n\n";
}
}
