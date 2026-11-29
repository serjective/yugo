#include <mpfr.h>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <string>
#include <vector>

namespace {
constexpr mpfr_prec_t precision = 256;

// A minimal RAII wrapper.
struct Real {
    mpfr_t v;
    Real() { mpfr_init2(v, precision); mpfr_set_zero(v, 1); }
    Real(double d) { mpfr_init2(v, precision); mpfr_set_d(v, d, MPFR_RNDN); }
    Real(const Real& o) { mpfr_init2(v, precision); mpfr_set(v, o.v, MPFR_RNDN); }
    Real& operator=(const Real& o) { mpfr_set(v, o.v, MPFR_RNDN); return *this; }
    ~Real() { mpfr_clear(v); }
    double d() const { return mpfr_get_d(v, MPFR_RNDN); }
};
Real operator+(const Real& a, const Real& b) { Real r; mpfr_add(r.v, a.v, b.v, MPFR_RNDN); return r; }
Real operator-(const Real& a, const Real& b) { Real r; mpfr_sub(r.v, a.v, b.v, MPFR_RNDN); return r; }
Real operator*(const Real& a, const Real& b) { Real r; mpfr_mul(r.v, a.v, b.v, MPFR_RNDN); return r; }
Real operator/(const Real& a, const Real& b) { Real r; mpfr_div(r.v, a.v, b.v, MPFR_RNDN); return r; }
Real abs(const Real& a) { Real r; mpfr_abs(r.v, a.v, MPFR_RNDN); return r; }
Real power(const Real& a, int n) { Real r; mpfr_pow_si(r.v, a.v, n, MPFR_RNDN); return r; }
bool less(const Real& a, const Real& b) { return mpfr_less_p(a.v, b.v); }

using Target = std::function<Real(const Real&)>;
Real apply(int (*f)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t), const Real& x) {
    Real r;
    f(r.v, x.v, MPFR_RNDN);
    return r;
}
Real quotient(const Real& numerator, const Real& x, int power_of_x, const Real& limit) {
    if (abs(x).d() < 1e-30) {
        return limit;
    }
    return numerator / power(x, power_of_x);
}
std::map<std::string, Target> targets() {
    std::map<std::string, Target> t;
    t["exp"] = [](const Real& x) { return apply(mpfr_exp, x); };
    t["exp2"] = [](const Real& x) { return apply(mpfr_exp2, x); };
    t["sin"] = [](const Real& x) { return apply(mpfr_sin, x); };
    t["cos"] = [](const Real& x) { return apply(mpfr_cos, x); };
    t["tan"] = [](const Real& x) { return apply(mpfr_tan, x); };
    t["atan"] = [](const Real& x) { return apply(mpfr_atan, x); };
    t["log2"] = [](const Real& x) { return apply(mpfr_log2, x); };
    t["cbrt"] = [](const Real& x) { return apply(mpfr_cbrt, x); };
    t["expm1q"] = [](const Real& x) { return quotient(apply(mpfr_expm1, x) - x, x, 2, Real(1) / Real(2)); };
    t["log1pq"] = [](const Real& x) {
        return quotient(apply(mpfr_log1p, x) - x + x * x / Real(2), x, 3, Real(1) / Real(3));
    };
    t["sinq"] = [](const Real& x) { return quotient(apply(mpfr_sin, x) - x, x, 3, Real(-1) / Real(6)); };
    t["cosq"] = [](const Real& x) {
        return quotient(apply(mpfr_cos, x) - Real(1) + x * x / Real(2), x, 4, Real(1) / Real(24));
    };
    t["tanq"] = [](const Real& x) { return quotient(apply(mpfr_tan, x) - x, x, 3, Real(1) / Real(3)); };
    t["atanq"] = [](const Real& x) { return quotient(apply(mpfr_atan, x) - x, x, 3, Real(-1) / Real(3)); };
    t["atanq5"] = [](const Real& x) {
        return quotient(apply(mpfr_atan, x) - x + power(x, 3) / Real(3), x, 5, Real(1) / Real(5));
    };
    t["tanq5"] = [](const Real& x) {
        return quotient(apply(mpfr_tan, x) - x - power(x, 3) / Real(3), x, 5, Real(2) / Real(15));
    };
    t["asinq"] = [](const Real& x) { return quotient(apply(mpfr_asin, x) - x, x, 3, Real(1) / Real(6)); };
    t["atanhq"] = [](const Real& x) { return quotient(apply(mpfr_atanh, x) - x, x, 3, Real(1) / Real(3)); };
    t["atanhq7"] = [](const Real& x) {
        return quotient(apply(mpfr_atanh, x) - x - power(x, 3) / Real(3) - power(x, 5) / Real(5), x, 7,
                        Real(1) / Real(7));
    };
    t["tanhq"] = [](const Real& x) { return quotient(apply(mpfr_tanh, x) - x, x, 3, Real(-1) / Real(3)); };
    t["log2q"] = [](const Real& x) {
        Real ln2;
        mpfr_const_log2(ln2.v, MPFR_RNDN);
        Real l = apply(mpfr_log1p, x) / ln2;
        return quotient(l - x / ln2, x, 2, Real(-1) / (Real(2) * ln2));
    };
    t["exp2q"] = [](const Real& x) {
        Real ln2;
        mpfr_const_log2(ln2.v, MPFR_RNDN);
        Real e = apply(mpfr_exp2, x) - Real(1) - x * ln2;
        return quotient(e, x, 2, ln2 * ln2 / Real(2));
    };
    return t;
}

struct Problem {
    Target target;
    Real low, high;
    int first = 0, step = 1;
    std::vector<int> free;              // Indices fitted (others fixed).
    std::vector<Real> fixed;            // Values of all coefficients (fixed ones meaningful).
    std::vector<bool> is_fixed;
    bool relative = true;
};
Real basis(const Problem& p, int j, const Real& x) {
    return power(x, p.first + j * p.step);
}
Real polynomial(const Problem& p, const std::vector<Real>& c, const Real& x) {
    Real sum;
    for (size_t j = 0; j < c.size(); ++j) {
        sum = sum + c[j] * basis(p, int(j), x);
    }
    return sum;
}
Real weight(const Problem& p, const Real& x) {
    if (!p.relative) {
        return Real(1);
    }
    Real t = p.target(x);
    return Real(1) / abs(t);
}
Real error_at(const Problem& p, const std::vector<Real>& c, const Real& x) {
    return weight(p, x) * (p.target(x) - polynomial(p, c, x));
}
// Solves a dense linear system in place (Gaussian elimination with partial pivoting).
std::vector<Real> solve(std::vector<std::vector<Real>> a, std::vector<Real> b) {
    size_t n = b.size();
    for (size_t col = 0; col < n; ++col) {
        size_t pivot = col;
        for (size_t r = col + 1; r < n; ++r) {
            if (less(abs(a[pivot][col]), abs(a[r][col]))) pivot = r;
        }
        std::swap(a[col], a[pivot]);
        std::swap(b[col], b[pivot]);
        for (size_t r = col + 1; r < n; ++r) {
            Real factor = a[r][col] / a[col][col];
            for (size_t k = col; k < n; ++k) a[r][k] = a[r][k] - factor * a[col][k];
            b[r] = b[r] - factor * b[col];
        }
    }
    std::vector<Real> x(n);
    for (size_t i = n; i-- > 0;) {
        Real sum = b[i];
        for (size_t k = i + 1; k < n; ++k) sum = sum - a[i][k] * x[k];
        x[i] = sum / a[i][i];
    }
    return x;
}
// One Remez fit of the free coefficients; returns the levelled error.
double remez(Problem& p, std::vector<Real>& c, bool quiet) {
    size_t m = p.free.size();
    // Reference: Chebyshev extrema of the interval.
    std::vector<Real> points(m + 1);
    for (size_t i = 0; i <= m; ++i) {
        double t = std::cos(M_PI * double(m - i) / double(m));
        points[i] = (p.low + p.high) / Real(2) + (p.high - p.low) / Real(2) * Real(t);
    }
    double levelled = 0;
    for (int iteration = 0; iteration < 60; ++iteration) {
        // Solve sum_free c_j w(x_i) b_j(x_i) + (-1)^i E = w(x_i) (t(x_i) - fixed part).
        std::vector<std::vector<Real>> a(m + 1, std::vector<Real>(m + 1));
        std::vector<Real> rhs(m + 1);
        for (size_t i = 0; i <= m; ++i) {
            Real w = weight(p, points[i]);
            Real fixed_part;
            for (size_t j = 0; j < c.size(); ++j) {
                if (p.is_fixed[j]) fixed_part = fixed_part + p.fixed[j] * basis(p, int(j), points[i]);
            }
            for (size_t k = 0; k < m; ++k) a[i][k] = w * basis(p, p.free[k], points[i]);
            a[i][m] = Real(i % 2 ? -1.0 : 1.0);
            rhs[i] = w * (p.target(points[i]) - fixed_part);
        }
        auto solution = solve(a, rhs);
        for (size_t k = 0; k < m; ++k) c[p.free[k]] = solution[k];
        for (size_t j = 0; j < c.size(); ++j) if (p.is_fixed[j]) c[j] = p.fixed[j];
        levelled = std::fabs(solution[m].d());
        // New reference: the extrema of the error, one per sign alternation, on a dense grid.
        const int samples = 4000;
        std::vector<Real> xs(samples + 1);
        std::vector<double> es(samples + 1);
        for (int s = 0; s <= samples; ++s) {
            xs[s] = p.low + (p.high - p.low) * Real(double(s) / samples);
            es[s] = error_at(p, c, xs[s]).d();
        }
        std::vector<int> extrema;
        int start = 0;
        while (start <= samples) {
            int end = start;
            bool positive = es[start] >= 0;
            while (end + 1 <= samples && (es[end + 1] >= 0) == positive) ++end;
            int best = start;
            for (int s = start; s <= end; ++s) if (std::fabs(es[s]) > std::fabs(es[best])) best = s;
            extrema.push_back(best);
            start = end + 1;
        }
        // Keep m + 1 alternating extrema with the largest errors.
        while (extrema.size() > m + 1) {
            // Drop the smaller end.
            if (std::fabs(es[extrema.front()]) < std::fabs(es[extrema.back()])) {
                extrema.erase(extrema.begin());
            } else {
                extrema.pop_back();
            }
        }
        if (extrema.size() < m + 1) {
            if (!quiet) fprintf(stderr, "remez: only %zu alternations\n", extrema.size());
            break;
        }
        // Refine each extremum by golden-section search between its neighbours on the grid.
        double worst = 0;
        for (size_t i = 0; i <= m; ++i) {
            int s = extrema[i];
            Real lo = xs[std::max(0, s - 1)], hi = xs[std::min(samples, s + 1)];
            bool maximize = es[s] >= 0;
            for (int k = 0; k < 60; ++k) {
                Real third = (hi - lo) / Real(3);
                Real a1 = lo + third, a2 = hi - third;
                double e1 = error_at(p, c, a1).d(), e2 = error_at(p, c, a2).d();
                if ((maximize && e1 < e2) || (!maximize && e1 > e2)) lo = a1; else hi = a2;
            }
            points[i] = (lo + hi) / Real(2);
            worst = std::max(worst, std::fabs(error_at(p, c, points[i]).d()));
        }
        if (!quiet) fprintf(stderr, "  iteration %d: levelled %.6e, worst %.6e\n", iteration, levelled, worst);
        if (worst <= levelled * 1.0001) break;
    }
    return levelled;
}
// Round x to binary32 or binary64.
Real round_to(const Real& x, bool single) {
    if (single) return Real(double(float(x.d())));
    return Real(x.d());
}
double max_error(const Problem& p, const std::vector<Real>& c) {
    double worst = 0;
    const int samples = 20000;
    for (int s = 0; s <= samples; ++s) {
        Real x = p.low + (p.high - p.low) * Real(double(s) / samples);
        worst = std::max(worst, std::fabs(error_at(p, c, x).d()));
    }
    return worst;
}
} // namespace

int main(int argc, char** argv) {
    if (argc < 9) {
        fprintf(stderr, "usage: remez FUNCTION LOW HIGH FIRST STEP COUNT FORMAT relative|absolute [fix=K:VALUE ...]\n");
        return 2;
    }
    auto all = targets();
    auto found = all.find(argv[1]);
    if (found == all.end()) {
        fprintf(stderr, "unknown function %s\n", argv[1]);
        return 2;
    }
    Problem p;
    p.target = found->second;
    mpfr_set_str(p.low.v, argv[2], 10, MPFR_RNDN);
    mpfr_set_str(p.high.v, argv[3], 10, MPFR_RNDN);
    p.first = atoi(argv[4]);
    p.step = atoi(argv[5]);
    int count = atoi(argv[6]);
    bool single = std::string(argv[7]) == "f32";
    p.relative = std::string(argv[8]) == "relative";
    p.fixed.assign(count, Real());
    p.is_fixed.assign(count, false);
    for (int i = 9; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg.rfind("fix=", 0) == 0) {
            auto colon = arg.find(':');
            int k = atoi(arg.substr(4, colon - 4).c_str());
            mpfr_set_str(p.fixed[k].v, arg.substr(colon + 1).c_str(), 10, MPFR_RNDN);
            p.is_fixed[k] = true;
        }
    }
    std::vector<Real> c(count);
    auto refresh_free = [&] {
        p.free.clear();
        for (int j = 0; j < count; ++j) if (!p.is_fixed[j]) p.free.push_back(j);
    };
    refresh_free();
    remez(p, c, false);
    // Measured on a grid: the levelled error is only meaningful once the exchange converges.
    double exact = max_error(p, c);
    printf("# %s on [%s, %s], x^(%d + %d j), %d terms, %s error\n", argv[1], argv[2], argv[3],
           p.first, p.step, count, p.relative ? "relative" : "absolute");
    printf("# minimax error (exact coefficients): %.6e = 2^%.2f\n", exact, std::log2(exact));
    // Round the highest free coefficient, refit the rest, repeat.
    for (int j = count - 1; j >= 0; --j) {
        if (p.is_fixed[j]) continue;
        p.fixed[j] = round_to(c[j], single);
        p.is_fixed[j] = true;
        refresh_free();
        if (!p.free.empty()) remez(p, c, true);
        for (int k = 0; k < count; ++k) if (p.is_fixed[k]) c[k] = p.fixed[k];
    }
    double rounded = max_error(p, c);
    printf("# rounded coefficients error: %.6e = 2^%.2f\n", rounded, std::log2(rounded));
    for (int j = 0; j < count; ++j) {
        double v = c[j].d();
        if (single) {
            float f = float(v);
            uint32_t bits;
            memcpy(&bits, &f, 4);
            printf("c%d (x^%d) = %.9g  // 0x%08x\n", j, p.first + j * p.step, double(f), bits);
        } else {
            uint64_t bits;
            memcpy(&bits, &v, 8);
            printf("c%d (x^%d) = %.17g  // 0x%016llx\n", j, p.first + j * p.step, v, (unsigned long long)bits);
        }
    }
    return 0;
}
