#include "concurrency_support.h"
#include <bit>
#include <cmath>
#include <regex>
#include <sstream>

using namespace yugo;
using concurrency_test::compile;

TEST_CASE("float literals and conversions round once", "[math]") {
    // 1.000000059604644775390625000001 lies just above the midpoint of 1 and the next f32: one
    // rounding gives 0x3f800001; rounding to f64 first gives the midpoint and then 1.0. 2^62 +
    // 2^38 + 1 converts to 2^62 + 2^39 in one rounding, but to 2^62 through a binary64 value.
    concurrency_test::execute(R"(import core
func generic<T: core.Floating>() -> T {
    return 1.000000059604644775390625000001
}
const ohrid: f32 = 1.000000059604644775390625000001
const nis: f32 = f32(4611686293305294849)
func main() -> Int {
    let mostar: f32 = 1.000000059604644775390625000001
    print(core.bit_pattern32(mostar))
    print(core.bit_pattern32(generic<f32>()))
    print(core.bit_pattern32(ohrid))
    let big: Int = 4611686293305294849
    print(core.bit_pattern32(f32(big)))
    print(core.bit_pattern32(nis))
    let huge: UInt = 18446744073709551615
    print(core.bit_pattern32(f32(huge)))
    print(core.bit_pattern(f64(big)))
    let edge: f32 = 3.4028235677973366e38
    print(core.bit_pattern32(edge))
    let tiny: f32 = 1e-50
    print(core.bit_pattern32(tiny))
    return 67
}
)",
                              {67, "1065353217\n1065353217\n1065353217\n1585446913\n1585446913\n"
                                   "1602224128\n4886405595965423616\n2139095039\n0\n"});
}

TEST_CASE("NaN bits survive copies; operations return quiet NaNs", "[math]") {
    // Loads, stores and calls keep a NaN bit for bit, signalling ones included. An operation
    // on a NaN, or an invalid one (0 / 0), returns a quiet NaN whose payload is unspecified:
    // LLVM's folding and arm64 hardware choose different operands.
    concurrency_test::execute(
        R"(import core
func pass(_ x: f32) -> f32 { return x }
func quietNaN(_ x: f32) -> Bool { return core.bit_pattern32(x) & 2143289344 == 2143289344 }
func main() -> Int {
    let signalling = core.f32_from_bits(2139095041)
    print(core.bit_pattern32(pass(signalling)))
    let quiet = core.f32_from_bits(2143289345)
    let other = core.f32_from_bits(2139095042)
    print(quietNaN(quiet + other))
    print(quietNaN(other * quiet))
    print(quietNaN(quiet - core.f32_from_bits(4290772994)))
    let zero: f32 = 0.0
    print(quietNaN(zero / zero))
    let wide = core.f64_from_bits(9218868437227405313)
    print(core.bit_pattern(wide))
    print(quietNaN(f32(wide)))
    return 67
}
)",
        {67, "2139095041\ntrue\ntrue\ntrue\ntrue\n9218868437227405313\ntrue\n"});
}

TEST_CASE("float literals that round to infinity are E0204", "[math][diagnostics]") {
    struct Case {
        std::string source, message;
    };
    std::vector<Case> cases{
        {"let kotor: f32 = 1e39", "floating-point literal is outside the range of 'f32'"},
        {"let kotor: f64 = 1e309", "floating-point literal is outside the range of 'f64'"},
        {"let kotor: f32 = 340282356779733661637539395458142568448.0",
         "floating-point literal is outside the range of 'f32'"},
    };
    for (const auto& kotor : cases) {
        auto c = compile("func main() {\n    " + kotor.source + "\n    let _ = kotor\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(!c->diagnostics.all().empty());
        const auto& d = c->diagnostics.all()[0];
        CHECK(d.code == "E0204");
        CHECK(d.message.starts_with(kotor.message));
        CHECK(kotor.source.ends_with(std::string(c->sources.text(d.span))));
    }
    auto generic = R"(import core
func izmit<T: core.Floating>() -> T { return 1e39 }
func main() {
    let _ = izmit<f64>()
    INSTANCE
}
)";
    auto wide = compile(std::regex_replace(std::string(generic), std::regex("INSTANCE"), ""));
    INFO(wide->diagnostics.render_text(wide->sources));
    CHECK(wide->ok());
    auto narrow = compile(
        std::regex_replace(std::string(generic), std::regex("INSTANCE"), "let _ = izmit<f32>()"));
    INFO(narrow->diagnostics.render_text(narrow->sources));
    REQUIRE(!narrow->diagnostics.all().empty());
    const auto& d = narrow->diagnostics.all()[0];
    CHECK(d.code == "E0204");
    CHECK(d.message.find("when 'T' is 'f32'") != std::string::npos);
    REQUIRE(!d.labels.empty());
    CHECK(d.labels[0].message == "requested by this instantiation");
    CHECK(compile("func main() {\n    let kotor: f32 = 1e-60\n    let _ = kotor\n}\n")->ok());
}

namespace {
template <typename F> F ieee_minimum(F a, F b, bool minimum) {
    if (std::isnan(a) || std::isnan(b)) {
        return a + b;
    }
    if (a == b) {
        return std::signbit(a) == minimum ? a : b;
    }
    return (a < b) == minimum ? a : b;
}
template <typename F> F ieee_number(F a, F b, bool minimum) {
    if (std::isnan(a)) {
        return std::isnan(b) ? a + b : b;
    }
    return std::isnan(b) ? a : ieee_minimum(a, b, minimum);
}
template <typename F> std::string shown(F value) {
    if (std::isnan(value)) {
        return "18446744073709551615";
    }
    if constexpr (sizeof(F) == 4) {
        return std::to_string(std::bit_cast<uint32_t>(value));
    } else {
        return std::to_string(std::bit_cast<uint64_t>(value));
    }
}
template <typename F> struct Format;
template <> struct Format<float> {
    static constexpr const char* name = "f32";
    static constexpr const char* from = "core.f32_from_bits";
};
template <> struct Format<double> {
    static constexpr const char* name = "f64";
    static constexpr const char* from = "core.f64_from_bits";
};
template <typename F> std::string literal(F value) {
    std::string text = std::string(Format<F>::from) + "(";
    if constexpr (sizeof(F) == 4) {
        return text + std::to_string(std::bit_cast<uint32_t>(value)) + ")";
    } else {
        return text + std::to_string(std::bit_cast<uint64_t>(value)) + ")";
    }
}
template <typename F>
void exact_cases(std::ostringstream& source, std::ostringstream& constants,
                 std::ostringstream& expected, size_t& index) {
    using limits = std::numeric_limits<F>;
    std::vector<F> patterns{F(0),
                            -F(0),
                            F(1),
                            F(-1),
                            F(0.5),
                            F(-0.5),
                            F(1.5),
                            F(2.5),
                            F(-2.5),
                            std::nextafter(F(0.5), F(0)),
                            limits::denorm_min(),
                            -limits::denorm_min(),
                            std::nextafter(limits::min(), F(0)),
                            limits::min(),
                            -limits::min(),
                            limits::max(),
                            limits::infinity(),
                            -limits::infinity(),
                            limits::quiet_NaN(),
                            F(0.1),
                            F(-1e-30),
                            F(3.1415927),
                            std::ldexp(F(1), limits::digits - 1) - F(0.5),
                            std::ldexp(F(1), limits::digits),
                            std::nextafter(F(2), F(3))};
    auto value = [&](F x) { return literal(x); };
    auto emit = [&](const std::string& expression, const std::string& expect, bool constant) {
        auto name = "kotor" + std::to_string(index++);
        if (constant) {
            constants << "const " << name << ": " << Format<F>::name << " = " << expression << "\n";
            source << "    show(" << name << ")\n";
        } else {
            source << "    show(" << expression << ")\n";
        }
        expected << expect << "\n";
    };
    struct Unary {
        const char* name;
        F (*reference)(F);
    };
    const Unary unary[] = {
        {"sqrt", [](F x) { return std::sqrt(x); }},
        {"floor", [](F x) { return std::floor(x); }},
        {"ceil", [](F x) { return std::ceil(x); }},
        {"trunc", [](F x) { return std::trunc(x); }},
        {"round", [](F x) { return std::round(x); }},
        {"round_even", [](F x) { return std::nearbyint(x); }},
        {"abs", [](F x) { return std::fabs(x); }},
    };
    for (const auto& op : unary) {
        for (F x : patterns) {
            for (bool constant : {false, true}) {
                emit(std::string("core.") + op.name + "(" + value(x) + ")", shown(op.reference(x)),
                     constant);
            }
        }
    }
    std::vector<F> pairs{F(0),
                         -F(0),
                         F(1),
                         F(-2.5),
                         limits::denorm_min(),
                         -limits::min(),
                         limits::infinity(),
                         -limits::infinity(),
                         limits::quiet_NaN()};
    for (F a : pairs) {
        for (F b : pairs) {
            emit("core.copy_sign(" + value(a) + ", " + value(b) + ")", shown(std::copysign(a, b)),
                 false);
            emit("core.minimum(" + value(a) + ", " + value(b) + ")",
                 shown(ieee_minimum(a, b, true)), false);
            emit("core.maximum(" + value(a) + ", " + value(b) + ")",
                 shown(ieee_minimum(a, b, false)), false);
            emit("core.minimum_number(" + value(a) + ", " + value(b) + ")",
                 shown(ieee_number(a, b, true)), false);
            emit("core.maximum_number(" + value(a) + ", " + value(b) + ")",
                 shown(ieee_number(a, b, false)), false);
        }
    }
    std::vector<F> triples{F(0.1),        F(-3),  limits::min(), F(1) + limits::epsilon(),
                           limits::max(), F(-0.0)};
    for (F a : triples) {
        for (F b : triples) {
            for (F c : triples) {
                emit("core.fma(" + value(a) + ", " + value(b) + ", " + value(c) + ")",
                     shown(std::fma(a, b, c)), (index % 7) == 0);
            }
        }
    }
}
}

TEST_CASE("exact float operations match a reference everywhere", "[math]") {
    std::ostringstream source, constants, expected;
    size_t index = 0;
    exact_cases<float>(source, constants, expected, index);
    exact_cases<double>(source, constants, expected, index);
    std::string program = "import core\nfunc show(_ x: f32) {\n    if x != x { let marker: UInt = "
                          "18446744073709551615; print(marker) } else { "
                          "print(core.bit_pattern32(x)) }\n}\n";
    std::string body = source.str();
    std::string all_constants = constants.str();
    auto split = body.find("core.f64_from_bits");
    auto line = body.rfind('\n', split);
    auto wide = body.substr(line + 1);
    wide = std::regex_replace(wide, std::regex("show\\("), "showWide(");
    body = body.substr(0, line + 1) + wide;
    std::string wide_constants;
    {
        std::istringstream lines(all_constants);
        std::string text;
        std::vector<std::string> wide_names;
        while (std::getline(lines, text)) {
            if (text.find(": f64") != std::string::npos) {
                wide_names.push_back(text.substr(6, text.find(':') - 6));
            }
        }
        for (const auto& name : wide_names) {
            body = std::regex_replace(body, std::regex("show\\(" + name + "\\)"),
                                      "showWide(" + name + ")");
        }
    }
    program += "func showWide(_ x: f64) {\n    if x != x { let marker: UInt = "
               "18446744073709551615; print(marker) } else { "
               "print(core.bit_pattern(x)) }\n}\n" +
               all_constants + "func main() -> Int {\n" + body + "    return 67\n}\n";
    INFO(program.substr(0, 2000));
    concurrency_test::execute(program, {67, expected.str()});
}

TEST_CASE("float operations need floating-point types and are checked in MIR",
          "[math][diagnostics]") {
    auto integer =
        compile("import core\nfunc main() {\n    let n: Int = 67\n    let _ = core.sqrt(n)\n}\n");
    INFO(integer->diagnostics.render_text(integer->sources));
    CHECK(!integer->ok());
    auto raw =
        compile("import builtin\nfunc main() {\n    let _ = builtin.raw_float_sqrt<Int>(67)\n}\n");
    INFO(raw->diagnostics.render_text(raw->sources));
    REQUIRE(!raw->diagnostics.all().empty());
    CHECK(raw->diagnostics.all()[0].code == "E0250");
    CHECK(raw->diagnostics.all()[0].message.find("FloatingBits") != std::string::npos);
    auto c = compile("import core\nfunc main() -> Int {\n    let x: f32 = 2.0\n    return "
                     "Int(core.sqrt(x))\n}\n");
    REQUIRE(c->ok());
    bool changed = false;
    for (auto& fn : c->module.functions) {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::FloatSqrt) {
                    in.element_type = cfg::TypeOperand{mir::builtin(mir::Builtin::I64).value};
                    changed = true;
                }
            }
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    REQUIRE(!diagnostics.all().empty());
    CHECK(diagnostics.all()[0].code == "E0901");
}

TEST_CASE("generic math dispatches per format inside staged instantiations", "[math][generics]") {
    concurrency_test::execute(R"(import core
const func edirne32(_ x: f32) -> f32 { return x * 2.0 }
const func edirne64(_ x: f64) -> f64 { return x * 2.0 }
const func twice<T: core.Floating>(_ x: T) -> T {
    const if T == f64 {
        return T(edirne64(f64(x)))
    } else {
        return T(edirne32(f32(x)))
    }
}
const kotor: f32 = twice(f32(16.75))
func main() -> Int {
    let narrow: f32 = 16.75
    let wide: f64 = 17.0
    print(Int(twice(narrow)) + Int(twice(wide)))
    return Int(kotor) + Int(twice(wide))
}
)",
                              {67, "67\n"});
}

namespace {
template <typename F> std::vector<std::tuple<std::string, F, F>> exponential_specials() {
    using limits = std::numeric_limits<F>;
    F inf = limits::infinity(), nan = limits::quiet_NaN(), tiny = limits::denorm_min();
    F big = limits::max();
    std::vector<std::tuple<std::string, F, F>> cases;
    auto add = [&](const char* name, F x, F y) { cases.emplace_back(name, x, y); };
    for (const char* name : {"exp", "exp2", "expm1", "log", "log2", "log10", "log1p"}) {
        add(name, nan, nan);
    }
    add("exp", inf, inf), add("exp", -inf, F(0)), add("exp", F(0), F(1)), add("exp", -F(0), F(1));
    add("exp", big, inf), add("exp", -big, F(0)), add("exp", F(1000), inf),
        add("exp", F(-1000), F(0));
    add("exp", tiny, F(1)), add("exp", -tiny, F(1));
    add("exp2", inf, inf), add("exp2", -inf, F(0)), add("exp2", F(0), F(1)),
        add("exp2", -F(0), F(1));
    add("exp2", big, inf), add("exp2", -big, F(0));
    int lowest = limits::min_exponent - limits::digits;
    for (int k : {lowest, limits::min_exponent - 1, -1, 1, 10, limits::max_exponent - 1}) {
        add("exp2", F(k), std::ldexp(F(1), k));
    }
    add("exp2", F(limits::max_exponent), inf), add("exp2", F(lowest - 1), F(0));
    add("expm1", inf, inf), add("expm1", -inf, F(-1)), add("expm1", F(0), F(0));
    add("expm1", -F(0), -F(0)), add("expm1", F(-1000), F(-1)), add("expm1", F(1000), inf);
    add("expm1", tiny, tiny), add("expm1", -tiny, -tiny);
    for (const char* name : {"log", "log2", "log10"}) {
        add(name, inf, inf), add(name, -inf, nan), add(name, F(0), -inf), add(name, -F(0), -inf);
        add(name, F(-1), nan), add(name, -tiny, nan), add(name, F(1), F(0));
    }
    for (int k : {lowest, limits::min_exponent - 1, -1, 1, 64, limits::max_exponent - 1}) {
        add("log2", std::ldexp(F(1), k), F(k));
    }
    // Powers of ten that are exact in the format: 10^10 in binary32, 10^22 in binary64.
    F power = 1;
    for (int k = 1; k <= (sizeof(F) == 4 ? 10 : 22); ++k) {
        power *= 10;
        add("log10", power, F(k));
    }
    add("log1p", inf, inf), add("log1p", -inf, nan), add("log1p", F(-1), -inf);
    add("log1p", F(-2), nan), add("log1p", F(0), F(0)), add("log1p", -F(0), -F(0));
    add("log1p", tiny, tiny), add("log1p", -tiny, -tiny);
    return cases;
}

struct SweepFunction {
    const char* name;
    int low32, high32, low64, high64;
    bool binary = false;
};
std::string math_sweep(const std::vector<SweepFunction>& functions, int count, int constant_count) {
    std::ostringstream out;
    out << "import core\nimport math\n"
           "const func mix(_ hash: UInt, _ bits: UInt) -> UInt {\n"
           "    return (hash ^ bits) &* 1099511628211\n}\n"
           "const func next(_ state: UInt) -> UInt {\n"
           "    return state &* 6364136223846793005 &+ 1442695040888963407\n}\n";
    std::ostringstream main, constants;
    for (const auto& f : functions) {
        for (bool wide : {false, true}) {
            std::string name = std::string(f.name);
            name[0] = char(std::toupper(name[0]));
            name = "sweep" + name + (wide ? "64" : "32");
            int low = wide ? f.low64 : f.low32, width = (wide ? f.high64 : f.high32) - low;
            const char* type = wide ? "f64" : "f32";
            auto from_bits = [&](const char* state) {
                return wide ? std::string("core.f64_from_bits(") + state + ")"
                            : std::string("core.f32_from_bits(u32(") + state + " >> 32))";
            };
            out << "const func " << name << "(_ count: Int) -> UInt {\n"
                << "    var hash: UInt = 14695981039346656037\n"
                << "    var state: UInt = 67\n"
                << "    var i = 0\n"
                << "    while i < count {\n"
                << "        state = next(state)\n"
                << "        var x: " << type << " = " << from_bits("state") << "\n"
                << "        if i % 2 == 1 {\n"
                << "            x = " << type << "(state >> 11) * 1.1102230246251565e-16 * "
                << width << ".0 + " << low << ".0\n"
                << "        }\n";
            if (f.binary) {
                out << "        let other = next(state)\n"
                    << "        var w: " << type << " = " << from_bits("other") << "\n"
                    << "        if i % 4 < 2 {\n"
                    << "            w = " << type
                    << "(other >> 11) * 1.1102230246251565e-16 * 8.0 - 4.0\n"
                    << "        }\n"
                    << "        let y = math." << f.name << "(x, w)\n";
            } else {
                out << "        let y = math." << f.name << "(x)\n";
            }
            out << "        if y != y { hash = mix(hash, 1) } else { hash = mix(hash, UInt("
                << (wide ? "core.bit_pattern" : "core.bit_pattern32") << "(y))) }\n"
                << "        i += 1\n    }\n    return hash\n}\n";
            constants << "const k" << name << ": UInt = " << name << "(" << constant_count << ")\n";
            main << "    print(" << name << "(" << count << "))\n";
            main << "    print(k" << name << " == " << name << "(" << constant_count << "))\n";
        }
    }
    out << constants.str() << "func main() -> Int {\n" << main.str() << "    return 67\n}\n";
    return out.str();
}
std::string pinned(std::initializer_list<const char*> hashes) {
    std::string expected;
    for (const char* hash : hashes) {
        expected += std::string(hash) + "\ntrue\n";
    }
    return expected;
}
template <typename Cases32, typename Cases64>
void check_specials(const Cases32& narrow, const Cases64& wide) {
    std::ostringstream program, constants, expected, body;
    program
        << "import core\nimport math\n"
           "func show(_ x: f32) {\n    if x != x { let marker: UInt = 18446744073709551615; "
           "print(marker) } else { print(core.bit_pattern32(x)) }\n}\n"
           "func showWide(_ x: f64) {\n    if x != x { let marker: UInt = 18446744073709551615; "
           "print(marker) } else { print(core.bit_pattern(x)) }\n}\n";
    size_t index = 0;
    auto emit = [&](const auto& cases, const char* type, const char* show) {
        for (const auto& c : cases) {
            auto constant = "kotor" + std::to_string(index++);
            std::string call = "math." + c.name + "(" + literal(c.x) +
                               (c.binary ? ", " + literal(c.w) : std::string()) + ")";
            constants << "const " << constant << ": " << type << " = " << call << "\n";
            body << "    " << show << "(" << call << ")\n";
            body << "    " << show << "(" << constant << ")\n";
            expected << shown(c.y) << "\n" << shown(c.y) << "\n";
        }
    };
    emit(narrow, "f32", "show");
    emit(wide, "f64", "showWide");
    program << constants.str() << "func main() -> Int {\n" << body.str() << "    return 67\n}\n";
    INFO(program.str().substr(0, 2000));
    concurrency_test::execute(program.str(), {67, expected.str()});
}
template <typename F> struct Special {
    std::string name;
    F x, w, y;
    bool binary = false;
};
template <typename F>
std::vector<Special<F>> unary(const std::vector<std::tuple<std::string, F, F>>& cases) {
    std::vector<Special<F>> result;
    for (const auto& [name, x, y] : cases) {
        result.push_back({name, x, F(0), y, false});
    }
    return result;
}
template <typename F> std::vector<Special<F>> trigonometric_specials() {
    using limits = std::numeric_limits<F>;
    F inf = limits::infinity(), nan = limits::quiet_NaN();
    F quarter, half, pi, three;
    if constexpr (sizeof(F) == 4) {
        quarter = 0x1.921fb6p-1f, half = 0x1.921fb6p+0f, pi = 0x1.921fb6p+1f,
        three = 0x1.2d97c8p+1f;
    } else {
        quarter = 0x1.921fb54442d18p-1, half = 0x1.921fb54442d18p+0, pi = 0x1.921fb54442d18p+1;
        three = 0x1.2d97c7f3321d2p+1;
    }
    std::vector<Special<F>> cases;
    auto one = [&](const char* name, F x, F y) { cases.push_back({name, x, F(0), y, false}); };
    auto two = [&](F y, F x, F result) { cases.push_back({"atan2", y, x, result, true}); };
    for (const char* name : {"sin", "cos", "tan", "asin", "acos", "atan"}) {
        one(name, nan, nan);
    }
    for (const char* name : {"sin", "tan", "asin", "atan"}) {
        one(name, F(0), F(0)), one(name, -F(0), -F(0));
    }
    for (const char* name : {"sin", "cos", "tan"}) {
        one(name, inf, nan), one(name, -inf, nan);
    }
    one("cos", F(0), F(1)), one("cos", -F(0), F(1));
    one("asin", F(1), half), one("asin", F(-1), -half), one("asin", F(2), nan),
        one("asin", -inf, nan);
    one("acos", F(1), F(0)), one("acos", F(-1), pi), one("acos", F(0), half),
        one("acos", F(-2), nan);
    one("acos", inf, nan);
    one("atan", inf, half), one("atan", -inf, -half), one("atan", F(1), quarter);
    one("atan", F(-1), -quarter);
    two(nan, F(1), nan), two(F(1), nan, nan);
    two(F(0), F(0), F(0)), two(-F(0), F(0), -F(0)), two(F(0), -F(0), pi), two(-F(0), -F(0), -pi);
    two(F(0), F(-3), pi), two(-F(0), F(-3), -pi), two(F(0), F(3), F(0)), two(-F(0), F(3), -F(0));
    two(F(3), F(0), half), two(F(-3), -F(0), -half);
    two(F(3), inf, F(0)), two(F(-3), inf, -F(0)), two(F(3), -inf, pi), two(F(-3), -inf, -pi);
    two(inf, F(3), half), two(-inf, F(-3), -half), two(inf, inf, quarter), two(-inf, inf, -quarter);
    two(inf, -inf, three), two(-inf, -inf, -three), two(F(1), F(1), quarter),
        two(F(-1), F(-1), -three);
    return cases;
}

template <typename F> std::vector<Special<F>> power_specials() {
    using limits = std::numeric_limits<F>;
    F inf = limits::infinity(), nan = limits::quiet_NaN(), big = limits::max();
    std::vector<Special<F>> cases;
    auto one = [&](const char* name, F x, F y) { cases.push_back({name, x, F(0), y, false}); };
    auto two = [&](const char* name, F x, F w, F y) { cases.push_back({name, x, w, y, true}); };
    for (const char* name : {"sinh", "cosh", "tanh", "cbrt"}) {
        one(name, nan, nan);
    }
    for (const char* name : {"sinh", "tanh", "cbrt"}) {
        one(name, F(0), F(0)), one(name, -F(0), -F(0));
    }
    one("sinh", inf, inf), one("sinh", -inf, -inf), one("sinh", F(1000), inf),
        one("sinh", F(-1000), -inf);
    one("cosh", F(0), F(1)), one("cosh", -F(0), F(1)), one("cosh", -inf, inf),
        one("cosh", F(-1000), inf);
    one("tanh", inf, F(1)), one("tanh", -inf, F(-1)), one("tanh", F(100), F(1)),
        one("tanh", F(-100), F(-1));
    one("cbrt", inf, inf), one("cbrt", -inf, -inf), one("cbrt", F(8), F(2)),
        one("cbrt", F(-27), F(-3));
    one("cbrt", F(0.125), F(0.5)), one("cbrt", F(1000), F(10)),
        one("cbrt", std::ldexp(F(1), 120), std::ldexp(F(1), 40));
    one("cbrt", std::ldexp(F(1), sizeof(F) == 4 ? -147 : -1071),
        std::ldexp(F(1), sizeof(F) == 4 ? -49 : -357));
    two("hypot", inf, nan, inf), two("hypot", nan, -inf, inf), two("hypot", nan, F(1), nan);
    two("hypot", F(3), F(4), F(5)), two("hypot", F(-5), F(12), F(13)),
        two("hypot", F(0), -F(0), F(0));
    two("hypot", F(-7), F(0), F(7)), two("hypot", big, big, inf), two("hypot", big, F(1), big);
    two("pow", nan, F(0), F(1)), two("pow", inf, -F(0), F(1)), two("pow", F(1), nan, F(1));
    two("pow", F(1), -inf, F(1)), two("pow", nan, F(1), nan), two("pow", F(1.5), nan, nan);
    two("pow", F(0), F(-3), inf), two("pow", -F(0), F(-3), -inf), two("pow", -F(0), F(-2), inf);
    two("pow", -F(0), -inf, inf), two("pow", F(0), F(3), F(0)), two("pow", -F(0), F(3), -F(0));
    two("pow", -F(0), F(2), F(0)), two("pow", -F(0), F(0.5), F(0)), two("pow", F(-1), inf, F(1));
    two("pow", F(-1), -inf, F(1)), two("pow", F(0.5), -inf, inf), two("pow", F(-2), -inf, F(0));
    two("pow", F(-0.5), inf, F(0)), two("pow", F(2), inf, inf), two("pow", -inf, F(-3), -F(0));
    two("pow", -inf, F(-2), F(0)), two("pow", -inf, F(3), -inf), two("pow", -inf, F(2), inf);
    two("pow", inf, F(-1), F(0)), two("pow", inf, F(0.5), inf), two("pow", F(-2), F(0.5), nan);
    two("pow", F(-2), F(3), F(-8)), two("pow", F(-2), F(-3), F(-0.125)),
        two("pow", F(-2), F(4), F(16));
    two("pow", F(2), F(10), F(1024)), two("pow", F(9), F(0.5), F(3)),
        two("pow", F(10), F(3), F(1000));
    two("pow", F(0.25), F(-1.5), F(8)), two("pow", F(2), F(limits::max_exponent), inf);
    two("pow", F(2), F(limits::min_exponent - limits::digits), limits::denorm_min());
    two("pow", F(3), F(-10000), F(0)), two("pow", F(-3), F(10001), -inf);
    return cases;
}
}

TEST_CASE("exponentials and logarithms return exact special values", "[math]") {
    check_specials(unary(exponential_specials<float>()), unary(exponential_specials<double>()));
}

TEST_CASE("exponentials and logarithms agree bit for bit with pinned results", "[math]") {
    std::string expected;
    for (const char* hash : {"8968259461093171505", "11491126927828286849", "18292481114897698983",
                             "5656414432104225138", "11455704785799053624", "13132480583364984568",
                             "12505821538155408634", "9742943859812449866", "2493920447533264123",
                             "12914830155767144786", "11757696917034049800", "11309975663477541447",
                             "314028218433970824", "1497435826304275653"}) {
        expected += std::string(hash) + "\ntrue\n";
    }
    concurrency_test::execute(math_sweep({{"exp", -110, 95, -760, 720},
                                          {"exp2", -160, 135, -1090, 1030},
                                          {"expm1", -20, 75, -40, 45},
                                          {"log", 0, 4, 0, 4},
                                          {"log2", 0, 4, 0, 4},
                                          {"log10", 0, 4, 0, 4},
                                          {"log1p", -1, 3, -1, 3}},
                                         4096, 64),
                              {67, expected});
}

TEST_CASE("trigonometric functions return exact special values", "[math]") {
    check_specials(trigonometric_specials<float>(), trigonometric_specials<double>());
}

TEST_CASE("trigonometric functions agree bit for bit with pinned results", "[math]") {
    concurrency_test::execute(
        math_sweep({{"sin", -10, 10, -10, 10},
                    {"cos", -10, 10, -10, 10},
                    {"tan", -10, 10, -10, 10},
                    {"asin", -1, 1, -1, 1},
                    {"acos", -1, 1, -1, 1},
                    {"atan", -10, 10, -10, 10},
                    {"atan2", -4, 4, -4, 4, true}},
                   4096, 64),
        {67, pinned({"2236668630561724159", "6962371946936606019", "12076871512427183531",
                     "14534099110869133230", "7603181656744261507", "13672141184992168774",
                     "316176787348910175", "7975688051813995826", "5859568880916455597",
                     "6777651902431147540", "8822950508917604120", "9066845958430494412",
                     "7060057033870730916", "18237637915224935644"})});
}

TEST_CASE("hyperbolic and power functions return exact special values", "[math]") {
    check_specials(power_specials<float>(), power_specials<double>());
}

TEST_CASE("hyperbolic and power functions agree bit for bit with pinned results", "[math]") {
    concurrency_test::execute(
        math_sweep({{"sinh", -10, 10, -10, 10},
                    {"cosh", -10, 10, -10, 10},
                    {"tanh", -10, 10, -10, 10},
                    {"cbrt", -100, 100, -100, 100},
                    {"hypot", -4, 4, -4, 4, true},
                    {"pow", 0, 4, 0, 4, true}},
                   4096, 64),
        {67, pinned({"5238088182764991328", "10046123126810088223", "15452602234516082907",
                     "15125584465989355277", "9531619879658003210", "12686365354894728878",
                     "12967591545796809017", "15186869503084434332", "3131463834662153078",
                     "13386717493194124307", "11631455877688988373", "1145893928643120395"})});
}

namespace {
std::string sixteen_math_sweep(const std::vector<std::pair<const char*, bool>>& functions) {
    std::ostringstream out, constants, main;
    out << "import core\nimport math\n"
           "const func mix(_ hash: UInt, _ bits: UInt) -> UInt {\n"
           "    return (hash ^ bits) &* 1099511628211\n}\n";
    for (const auto& [function, binary] : functions) {
        for (std::string type : {"f16", "bf16"}) {
            std::string suffix = type == "f16" ? "F16" : "BF16";
            std::string name = std::string(function);
            name[0] = char(std::toupper(name[0]));
            name = "sweep" + name + suffix;
            out << "const func " << name << "(_ count: Int) -> UInt {\n"
                << "    var hash: UInt = 14695981039346656037\n"
                << "    var i = 0\n"
                << "    while i < count {\n"
                << "        let x = core." << type
                << "_from_bits(u16(i * 16 % 65536 + i / 4096))\n";
            if (binary) {
                out << "        let w = core." << type
                    << "_from_bits(u16((i * 40503 + 12345) % 65536))\n"
                    << "        let y = math." << function << "(x, w)\n";
            } else {
                out << "        let y = math." << function << "(x)\n";
            }
            out << "        if y != y { hash = mix(hash, 1) } else { hash = mix(hash, "
                   "UInt(core.bit_pattern_"
                << type << "(y))) }\n"
                << "        i += 1\n    }\n    return hash\n}\n";
            constants << "const k" << name << ": UInt = " << name << "(64)\n";
            main << "    print(" << name << "(4096))\n";
            main << "    print(k" << name << " == " << name << "(64))\n";
        }
    }
    out << constants.str() << "func main() -> Int {\n" << main.str() << "    return 67\n}\n";
    return out.str();
}
}

TEST_CASE("16-bit exponentials and logarithms agree bit for bit with pinned results",
          "[math][f16]") {
    concurrency_test::execute(
        sixteen_math_sweep({{"exp", false},
                            {"exp2", false},
                            {"expm1", false},
                            {"log", false},
                            {"log2", false},
                            {"log10", false},
                            {"log1p", false}}),
        {67, pinned({"3496778909106528303", "17526425645827933869", "10792536089904391714",
                     "12750027357681144694", "8242277595450215867", "613825394206456642",
                     "16364066871564683212", "14953672045276765563", "15601829053742218644",
                     "4091500868639005654", "12987134192175301225", "9716689021859331126",
                     "17602104474620675493", "9088789593660204813"})});
}

TEST_CASE("16-bit trigonometric functions agree bit for bit with pinned results", "[math][f16]") {
    concurrency_test::execute(
        sixteen_math_sweep({{"sin", false},
                            {"cos", false},
                            {"tan", false},
                            {"asin", false},
                            {"acos", false},
                            {"atan", false},
                            {"atan2", true}}),
        {67, pinned({"8522377946479698745", "14888043394872397873", "4932442181258792309",
                     "14102347900748452461", "12085465461449584241", "448049494618539369",
                     "5533958357660403641", "17099050743150849973", "18263930515469862105",
                     "3324675582935811007", "8969653302531364085", "9654705398709712793",
                     "17475683542103578615", "17621965282139610424"})});
}

TEST_CASE("16-bit hyperbolic and power functions agree bit for bit with pinned results",
          "[math][f16]") {
    concurrency_test::execute(
        sixteen_math_sweep({{"sinh", false},
                            {"cosh", false},
                            {"tanh", false},
                            {"cbrt", false},
                            {"hypot", true},
                            {"pow", true}}),
        {67, pinned({"8256875653694750245", "9051040992105547793", "10242322972130610141",
                     "2686445672640035829", "17629400254602074853", "14499534198585046937",
                     "7624055435912944369", "8780851205732793321", "4806523236950104912",
                     "14371621459586322487", "3703541640334462155", "8982098042435829556"})});
}

TEST_CASE("fast functions return the precise result off the GPU", "[math]") {
    concurrency_test::execute(R"(import core
import math
const kotor: f32 = math.fast_exp(f32(1.5))
func main() -> Int {
    let x: f32 = 1.5
    let w: f64 = 1.5
    var same = core.bit_pattern32(math.fast_exp(x)) == core.bit_pattern32(math.exp(x))
    same = same && core.bit_pattern32(math.fast_exp2(x)) == core.bit_pattern32(math.exp2(x))
    same = same && core.bit_pattern32(math.fast_log(x)) == core.bit_pattern32(math.log(x))
    same = same && core.bit_pattern32(math.fast_log2(x)) == core.bit_pattern32(math.log2(x))
    same = same && core.bit_pattern32(math.fast_sin(x)) == core.bit_pattern32(math.sin(x))
    same = same && core.bit_pattern32(math.fast_cos(x)) == core.bit_pattern32(math.cos(x))
    same = same && core.bit_pattern32(math.fast_tan(x)) == core.bit_pattern32(math.tan(x))
    same = same && core.bit_pattern32(math.fast_tanh(x)) == core.bit_pattern32(math.tanh(x))
    same = same && core.bit_pattern32(math.fast_rsqrt(x)) == core.bit_pattern32(1.0 / core.sqrt(x))
    same = same && core.bit_pattern32(math.fast_pow(x, x)) == core.bit_pattern32(math.pow(x, x))
    same = same && core.bit_pattern(math.fast_exp(w)) == core.bit_pattern(math.exp(w))
    same = same && core.bit_pattern(math.fast_pow(w, w)) == core.bit_pattern(math.pow(w, w))
    same = same && core.bit_pattern32(kotor) == core.bit_pattern32(math.exp(x))
    print(same)
    return 67
}
)",
                              {67, "true\n"});
}

TEST_CASE("@device_builtin is reserved for math and checked against its table",
          "[math][diagnostics]") {
    auto first = [](const std::string& source, const std::string& module) {
        CompileOptions options;
        options.load_module = collection_test::library;
        options.module_name = module;
        auto c = compile_for_host({{"kotor.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(!c->diagnostics.all().empty());
        return c->diagnostics.all()[0];
    };
    auto outside = first("@device_builtin(\"fast_exp\")\nfunc kotor(_ x: f32) -> f32 { return x }\n"
                         "func main() {}\n",
                         "Main");
    CHECK(outside.code == "E0102");
    CHECK(outside.message.find("reserved for the math module") != std::string::npos);
    auto unknown =
        first("@device_builtin(\"fastCbrt\")\nfunc kotor(_ x: f32) -> f32 { return x }\n", "math");
    CHECK(unknown.code == "E0102");
    CHECK(unknown.message.find("name of a device builtin") != std::string::npos);
    auto arity =
        first("@device_builtin(\"fast_pow\")\nfunc kotor(_ x: f32) -> f32 { return x }\n", "math");
    CHECK(arity.code == "E0102");
    CHECK(arity.message.find("takes 2 parameters") != std::string::npos);
    auto c = compile("import math\nfunc main() -> Int {\n    let x: f32 = 2.0\n"
                     "    return Int(math.fast_exp(x))\n}\n");
    REQUIRE(c->ok());
    bool changed = false;
    for (auto& fn : c->module.functions) {
        if (fn.device_builtin != cfg::DeviceBuiltin::None) {
            fn.parameters[0].type = mir::builtin(mir::Builtin::I64);
            changed = true;
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    REQUIRE(!diagnostics.all().empty());
    CHECK(diagnostics.all()[0].code == "E0901");
}
