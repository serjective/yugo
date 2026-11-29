#include "concurrency_support.h"
#include "yugo/cfg/scalar.h"
#include <bit>
#include <cmath>
#include <cstdio>
#include <random>
#include <regex>
#include <sstream>

using namespace yugo;
using cfg::FloatFormat;
using concurrency_test::compile;

namespace {
struct Reference {
    FloatFormat format;
    int p, emin, emax;
};
const Reference binary16{FloatFormat::Binary16, 11, -14, 15};
const Reference bfloat16{FloatFormat::BFloat16, 8, -126, 127};

double reference_round(double x, const Reference& f) {
    if (x == 0 || !std::isfinite(x)) {
        return x;
    }
    int e = std::max(std::ilogb(x), f.emin);
    double n = std::nearbyint(std::ldexp(x, f.p - 1 - e));
    double r = std::ldexp(n, e - (f.p - 1));
    double max = std::ldexp(2.0 - std::ldexp(1.0, 1 - f.p), f.emax);
    return std::fabs(r) > max ? std::copysign(INFINITY, x) : r;
}
bool reference_midpoint(double x, const Reference& f) {
    if (x == 0) {
        return false;
    }
    double t = std::fabs(std::ldexp(x, f.p - 1 - std::max(std::ilogb(x), f.emin)));
    return t - std::floor(t) == 0.5;
}
bool same(double a, double b) {
    return std::bit_cast<uint64_t>(a) == std::bit_cast<uint64_t>(b) ||
           (std::isnan(a) && std::isnan(b));
}
std::string exact_decimal(double value) {
    char text[1200];
    snprintf(text, sizeof text, "%.1100f", value);
    std::string s = text;
    while (!s.empty() && s.back() == '0') {
        s.pop_back();
    }
    if (!s.empty() && s.back() == '.') {
        s.pop_back();
    }
    return s;
}
std::string decrement_last_digit(std::string text) {
    for (size_t i = text.size(); i-- > 0;) {
        if (text[i] == '.') {
            continue;
        }
        if (text[i] != '0') {
            --text[i];
            break;
        }
        text[i] = '9';
    }
    return text;
}
}

TEST_CASE("16-bit patterns widen exactly and narrow back bit for bit", "[f16]") {
    for (const auto* f : {&binary16, &bfloat16}) {
        for (uint32_t bits = 0; bits < 65536; ++bits) {
            double wide = cfg::widen16(uint16_t(bits), f->format);
            INFO(bits);
            REQUIRE(cfg::narrow16(wide, f->format).bits == bits);
        }
    }
    CHECK(cfg::widen16(0x3c00, FloatFormat::Binary16) == 1.0);
    CHECK(cfg::widen16(0x7bff, FloatFormat::Binary16) == 65504.0);
    CHECK(cfg::widen16(0x0001, FloatFormat::Binary16) == std::ldexp(1.0, -24));
    CHECK(cfg::widen16(0x3f80, FloatFormat::BFloat16) == 1.0);
    CHECK(cfg::widen16(0x0001, FloatFormat::BFloat16) == std::ldexp(1.0, -133));
    CHECK(cfg::widen16(0x7f7f, FloatFormat::BFloat16) == std::ldexp(255.0, 120));
}

TEST_CASE("doubles round once to the 16-bit formats", "[f16]") {
    std::mt19937_64 rng(67);
    for (const auto* f : {&binary16, &bfloat16}) {
        for (uint32_t bits = 0; bits < 0x7fff; ++bits) {
            double low = cfg::widen16(uint16_t(bits), f->format);
            double high = cfg::widen16(uint16_t(bits + 1), f->format);
            if (std::isnan(low) || std::isnan(high) || std::isinf(high)) {
                continue;
            }
            double middle = (low + high) / 2;
            for (double x : {middle, std::nextafter(middle, 0.0), std::nextafter(middle, INFINITY),
                             -middle, low}) {
                INFO(x);
                REQUIRE(same(cfg::round_to_format(x, f->format), reference_round(x, *f)));
            }
        }
        for (int k = 0; k < 2000000; ++k) {
            double x = k % 2 ? std::bit_cast<double>(rng())
                             : std::ldexp(double(rng() >> 11) / 9007199254740992.0,
                                          int(rng() % 300) - 150);
            if (std::isnan(x)) {
                continue;
            }
            INFO(x);
            REQUIRE(same(cfg::round_to_format(x, f->format), reference_round(x, *f)));
        }
        CHECK(std::isinf(cfg::round_to_format(1e300, f->format)));
        CHECK(cfg::narrow16(std::bit_cast<double>(uint64_t{0x7ff0000000000001}), f->format).bits ==
              (f->format == FloatFormat::Binary16 ? 0x7e00 : 0x7fc0));
    }
    // 1 + 2^-8 + 2^-30 to bf16 rounds up once; through binary32 it would tie to even below.
    CHECK(
        cfg::narrow16(1 + std::ldexp(1.0, -8) + std::ldexp(1.0, -30), FloatFormat::BFloat16).bits ==
        0x3f81);
    CHECK(std::isinf(cfg::round_to_format(65520.0, FloatFormat::Binary16)));
    CHECK(cfg::round_to_format(65519.0, FloatFormat::Binary16) == 65504.0);
}

TEST_CASE("integers round once to the 16-bit formats", "[f16]") {
    std::mt19937_64 rng(67);
    for (const auto* f : {&binary16, &bfloat16}) {
        auto check = [&](uint64_t magnitude, bool negative) {
            double expected = 0;
            if (magnitude) {
                int length = 64 - std::countl_zero(magnitude);
                int shift = std::max(0, length - f->p);
                uint64_t q = magnitude >> shift;
                uint64_t remainder = shift ? magnitude & ((uint64_t{1} << shift) - 1) : 0;
                uint64_t half = shift ? uint64_t{1} << (shift - 1) : 0;
                if (shift && (remainder > half || (remainder == half && (q & 1)))) {
                    ++q;
                }
                expected = reference_round(std::ldexp(double(q), shift), *f);
            }
            if (negative) {
                expected = -expected;
            }
            INFO(magnitude);
            REQUIRE(same(cfg::round_integer_to_format(magnitude, negative, f->format), expected));
        };
        for (uint64_t m :
             {uint64_t{0}, uint64_t{1}, uint64_t{2049}, uint64_t{65519}, uint64_t{65520},
              (uint64_t{1} << 24) + (uint64_t{1} << 16) + 1, ~uint64_t{0}, uint64_t{1} << 63}) {
            check(m, false);
            check(m, true);
        }
        for (int k = 0; k < 1000000; ++k) {
            check(rng() >> (rng() % 64), k % 2);
        }
    }
    // 2^24 + 2^16 + 1 to bf16 rounds up once; through binary32 it would tie to even below.
    CHECK(cfg::narrow16(cfg::round_integer_to_format((uint64_t{1} << 24) + (uint64_t{1} << 16) + 1,
                                                     false, FloatFormat::BFloat16),
                        FloatFormat::BFloat16)
              .bits == 0x4b81);
}

TEST_CASE("16-bit fma rounds the exact result once", "[f16]") {
    std::mt19937_64 rng(167);
    for (const auto* f : {&binary16, &bfloat16}) {
        for (int k = 0; k < 2000000; ++k) {
            uint64_t r = rng();
            double x = cfg::widen16(uint16_t(r), f->format),
                   y = cfg::widen16(uint16_t(r >> 16), f->format);
            double z = cfg::widen16(uint16_t(r >> 32), f->format);
            if (k % 2 && std::isfinite(x * y)) {
                z = cfg::widen16(uint16_t(cfg::narrow16(-x * y, f->format).bits ^ (rng() & 3)),
                                 f->format);
            }
            if (std::isnan(x) || std::isnan(y) || std::isnan(z) || std::isinf(x * y) ||
                std::isinf(z)) {
                continue;
            }
            double p = x * y, s = p + z, bv = s - p, av = s - bv, e = (p - av) + (z - bv);
            double expected = reference_round(s, *f);
            if (e != 0 && reference_midpoint(s, *f)) {
                expected = reference_round(std::nextafter(s, e > 0 ? INFINITY : -INFINITY), *f);
            }
            INFO(x << " " << y << " " << z);
            REQUIRE(same(cfg::fma_in_format(x, y, z, f->format), expected));
        }
    }
}

TEST_CASE("16-bit literals round once from their decimal text", "[f16]") {
    for (const auto* f : {&binary16, &bfloat16}) {
        for (uint32_t bits = 0; bits < 0x7f00; bits += 3) {
            double low = cfg::widen16(uint16_t(bits), f->format);
            double high = cfg::widen16(uint16_t(bits + 1), f->format);
            if (std::isnan(high) || std::isinf(high) || low == 0) {
                continue;
            }
            double middle = (low + high) / 2;
            std::string exact = exact_decimal(middle);
            std::string point = exact.find('.') == std::string::npos ? "." : "";
            double value = 0;
            INFO(exact);
            REQUIRE(cfg::parse_float_literal(exact, f->format, value));
            CHECK(value == ((bits & 1) ? high : low));
            REQUIRE(cfg::parse_float_literal(exact + point + "000000000000000000000001", f->format,
                                             value));
            CHECK(value == high);
            std::string below = decrement_last_digit(exact) + point + "99999999999999999999999";
            REQUIRE(cfg::parse_float_literal(below, f->format, value));
            CHECK(value == low);
        }
    }
    double value = 0;
    CHECK(cfg::parse_float_literal("0.1", FloatFormat::Binary16, value));
    CHECK(cfg::narrow16(value, FloatFormat::Binary16).bits == 0x2e66);
    CHECK(cfg::parse_float_literal("65504", FloatFormat::Binary16, value));
    CHECK_FALSE(cfg::parse_float_literal("65520", FloatFormat::Binary16, value));
    CHECK_FALSE(cfg::parse_float_literal("1e39", FloatFormat::BFloat16, value));
    CHECK(cfg::parse_float_literal("3.3895313892515355e38", FloatFormat::BFloat16, value));
    CHECK(cfg::parse_float_literal("1e-50", FloatFormat::BFloat16, value));
    CHECK(value == 0);
}

TEST_CASE("16-bit literals and conversions round once", "[f16]") {
    // 0.1 in each format; a decimal just above f16's midpoint of 1 and 1 + 2^-10 rounds up, the
    // midpoint itself to even. bf16(16842753) rounds once to 0x4b81, but through f32 twice to
    // 0x4b80; a double just above bf16's midpoint 1 + 2^-8 likewise. Integers from 65520 are f16
    // infinity, and
    // f16's largest value is a bf16 midpoint that rounds up to 65536.
    concurrency_test::execute(R"(import core
func generic<T: core.Floating>() -> T {
    return 0.1
}
const ohrid: f16 = 0.1
const nis: bf16 = bf16(16842753)
func main() -> Int {
    let izmir: f16 = 0.1
    let ankara: bf16 = 0.1
    print(core.bit_pattern_f16(izmir))
    print(core.bit_pattern_bf16(ankara))
    print(core.bit_pattern_f16(generic<f16>()))
    print(core.bit_pattern_bf16(generic<bf16>()))
    print(core.bit_pattern_f16(ohrid))
    print(core.bit_pattern_bf16(nis))
    let edirne: f16 = 1.00048828125
    let bursa: f16 = 1.000488281250000000000001
    print(core.bit_pattern_f16(edirne))
    print(core.bit_pattern_f16(bursa))
    let mostar: Int = 16842753
    print(core.bit_pattern_bf16(bf16(mostar)))
    print(core.bit_pattern_bf16(bf16(f32(mostar))))
    let split: f64 = 1.00390625000000093
    print(core.bit_pattern_bf16(bf16(split)))
    let kotor: Int = 65519
    let tivat: Int = 65520
    print(core.bit_pattern_f16(f16(kotor)))
    print(core.bit_pattern_f16(f16(tivat)))
    let budva: UInt = 18446744073709551615
    print(core.bit_pattern_f16(f16(budva)))
    print(core.bit_pattern_bf16(bf16(budva)))
    let largest: f16 = 65504
    print(core.bit_pattern_bf16(bf16(largest)))
    print(core.bit_pattern_f16(f16(bf16(largest))))
    let half: f16 = -2.5
    print(Int(half))
    print(f64(half))
    print(f32(ankara))
    return 67
}
)",
                              {67, "11878\n15821\n11878\n15821\n11878\n19329\n15360\n15361\n19329\n"
                                   "19328\n16257\n31743\n31744\n31744\n24448\n18304\n31744\n-2\n"
                                   "-2.5\n0.100097656\n"});
}

TEST_CASE("16-bit literals must be representable", "[f16][diagnostics]") {
    struct Case {
        std::string source, message, note;
    };
    std::vector<Case> cases{
        {"let kotor: f16 = 65520.0", "floating-point literal is outside the range of 'f16'",
         "the largest finite f16 is 65504"},
        {"let kotor: bf16 = 3.4e38", "floating-point literal is outside the range of 'bf16'",
         "the largest finite bf16 is about 3.3895314e38"},
        {"let kotor: f16 = 70000", "integer literal is not exactly representable as 'f16'", ""},
        {"let kotor: f16 = 2049", "integer literal is not exactly representable as 'f16'", ""},
        {"let kotor: bf16 = 257", "integer literal is not exactly representable as 'bf16'", ""},
    };
    for (const auto& ohrid : cases) {
        auto c = compile("func main() {\n    " + ohrid.source + "\n    let _ = kotor\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(!c->diagnostics.all().empty());
        const auto& d = c->diagnostics.all()[0];
        CHECK(d.code == "E0204");
        CHECK(d.message.starts_with(ohrid.message));
        CHECK(ohrid.source.ends_with(std::string(c->sources.text(d.span))));
        if (!ohrid.note.empty()) {
            REQUIRE(d.notes.size() == 1);
            CHECK(d.notes[0] == ohrid.note);
        }
    }
    CHECK(compile("func main() {\n    let a: f16 = 65504\n    let b: f16 = 65519.99\n    let c: "
                  "bf16 = 256\n    let d: f16 = 2048\n    let e: bf16 = 1e-50\n    let _ = (a, b, "
                  "c, d, e)\n}\n")
              ->ok());
    auto generic = std::string(R"(import core
func izmit<T: core.Floating>() -> T { return 257 }
func main() {
    let _ = izmit<f16>()
    INSTANCE
}
)");
    auto exact = compile(std::regex_replace(generic, std::regex("INSTANCE"), ""));
    INFO(exact->diagnostics.render_text(exact->sources));
    CHECK(exact->ok());
    auto brain =
        compile(std::regex_replace(generic, std::regex("INSTANCE"), "let _ = izmit<bf16>()"));
    INFO(brain->diagnostics.render_text(brain->sources));
    REQUIRE(!brain->diagnostics.all().empty());
    CHECK(brain->diagnostics.all()[0].code == "E0204");
    CHECK(brain->diagnostics.all()[0].message.find("'bf16'") != std::string::npos);
}

namespace {
double widen_reference(uint16_t bits, const Reference& f) {
    int m = f.p - 1;
    int exponent = (bits >> m) & ((1 << (15 - m)) - 1);
    int fraction = bits & ((1 << m) - 1);
    double value = exponent == (1 << (15 - m)) - 1 ? (fraction ? NAN : INFINITY)
                   : exponent == 0 ? std::ldexp(double(fraction), f.emin - m)
                                   : std::ldexp(double(fraction + (1 << m)), exponent - f.emax - m);
    return (bits & 0x8000) ? -value : value;
}
uint16_t reference_bits(double value, const Reference& f) {
    uint16_t sign = std::signbit(value) ? 0x8000 : 0;
    double magnitude = std::fabs(value);
    int m = f.p - 1;
    uint16_t exponent_all = uint16_t((1 << (15 - m)) - 1);
    if (std::isinf(magnitude)) {
        return sign | uint16_t(exponent_all << m);
    }
    if (magnitude == 0) {
        return sign;
    }
    int e = std::ilogb(magnitude);
    if (e < f.emin) {
        return sign | uint16_t(std::ldexp(magnitude, m - f.emin));
    }
    auto fraction = uint16_t(std::ldexp(magnitude, m - e) - std::ldexp(1.0, m));
    return sign | uint16_t((e + f.emax) << m) | fraction;
}
std::string shown16(double value, const Reference& f) {
    return std::isnan(value) ? "99999" : std::to_string(reference_bits(value, f));
}
double reference_fma(double x, double y, double z, const Reference& f) {
    double p = x * y;
    if (std::isnan(p) || std::isinf(p) || std::isnan(z) || std::isinf(z)) {
        return std::fma(x, y, z);
    }
    double s = p + z, bv = s - p, av = s - bv, e = (p - av) + (z - bv);
    if (e != 0 && reference_midpoint(s, f)) {
        return reference_round(std::nextafter(s, e > 0 ? INFINITY : -INFINITY), f);
    }
    return reference_round(s, f);
}
double ieee_choice(double a, double b, bool minimum, bool number) {
    if (number && (std::isnan(a) || std::isnan(b))) {
        return std::isnan(a) ? b : a;
    }
    if (std::isnan(a) || std::isnan(b)) {
        return NAN;
    }
    if (a == b) {
        return std::signbit(a) == minimum ? a : b;
    }
    return (a < b) == minimum ? a : b;
}
std::pair<std::string, std::string> sixteen_operations(const Reference& f) {
    bool half = f.format == FloatFormat::Binary16;
    std::string type = half ? "f16" : "bf16",
                from = half ? "core.f16_from_bits(" : "core.bf16_from_bits(";
    std::vector<uint16_t> patterns =
        half
            ? std::vector<uint16_t>{0x0000, 0x8000, 0x3c00, 0xbc00, 0x3800, 0x3e00, 0x4100, 0xc100,
                                    0x0001, 0x83ff, 0x0400, 0x7bff, 0x7c00, 0xfc00, 0x7e00, 0x2e66}
            : std::vector<uint16_t>{0x0000, 0x8000, 0x3f80, 0xbf80, 0x3f00, 0x3fc0, 0x4020, 0xc020,
                                    0x0001, 0x807f, 0x0080, 0x7f7f, 0x7f80, 0xff80, 0x7fc0, 0x3dcd};
    std::ostringstream source, constants, expected;
    size_t index = 0;
    auto value = [&](uint16_t bits) { return from + std::to_string(bits) + ")"; };
    auto emit = [&](const std::string& expression, double result, bool constant) {
        if (constant) {
            auto name = "kotor" + std::to_string(index++);
            constants << "const " << name << ": " << type << " = " << expression << "\n";
            source << "    show(" << name << ")\n";
        } else {
            source << "    show(" << expression << ")\n";
        }
        expected << shown16(result, f) << "\n";
    };
    struct Unary {
        const char* name;
        double (*reference)(double);
    };
    const Unary unary[] = {{"floor", [](double x) { return std::floor(x); }},
                           {"ceil", [](double x) { return std::ceil(x); }},
                           {"trunc", [](double x) { return std::trunc(x); }},
                           {"round", [](double x) { return std::round(x); }},
                           {"round_even", [](double x) { return std::nearbyint(x); }},
                           {"abs", [](double x) { return std::fabs(x); }}};
    for (uint16_t a : patterns) {
        double x = widen_reference(a, f);
        for (bool constant : {false, true}) {
            emit("core.sqrt(" + value(a) + ")", reference_round(std::sqrt(x), f), constant);
            for (const auto& op : unary) {
                emit(std::string("core.") + op.name + "(" + value(a) + ")", op.reference(x),
                     constant);
            }
            emit("-" + value(a), -x, constant);
        }
        for (uint16_t b : patterns) {
            double y = widen_reference(b, f);
            const char* symbols[] = {" + ", " - ", " * ", " / "};
            double results[] = {x + y, x - y, x * y, x / y};
            for (int k = 0; k < 4; ++k) {
                emit(value(a) + symbols[k] + value(b), reference_round(results[k], f),
                     (a ^ b) % 3 == 0);
            }
            emit("core.copy_sign(" + value(a) + ", " + value(b) + ")", std::copysign(x, y), false);
            emit("core.minimum(" + value(a) + ", " + value(b) + ")", ieee_choice(x, y, true, false),
                 false);
            emit("core.maximum_number(" + value(a) + ", " + value(b) + ")",
                 ieee_choice(x, y, false, true), false);
            for (size_t k = 0; k < patterns.size(); k += 3) {
                double z = widen_reference(patterns[k], f);
                emit("core.fma(" + value(a) + ", " + value(b) + ", " + value(patterns[k]) + ")",
                     reference_fma(x, y, z, f), (a + b + k) % 5 == 0);
            }
        }
    }
    std::string program = "import core\n" + constants.str() + "func show(_ x: " + type +
                          ") {\n    if x != x { print(99999) } else { print(core.bit_pattern_" +
                          type + "(x)) }\n}\nfunc main() -> Int {\n" + source.str() +
                          "    return 67\n}\n";
    return {program, expected.str()};
}
}

TEST_CASE("16-bit arithmetic and exact operations round once everywhere", "[f16][math]") {
    for (const auto* f : {&binary16, &bfloat16}) {
        auto [program, expected] = sixteen_operations(*f);
        concurrency_test::execute(program, {67, expected});
    }
}

TEST_CASE("16-bit NaN bits survive copies and sign operations", "[f16][math]") {
    concurrency_test::execute(R"(import core
func pass(_ x: f16) -> f16 { return x }
func passBrain(_ x: bf16) -> bf16 { return x }
func main() -> Int {
    let kars = core.f16_from_bits(0x7c01)
    let van = core.bf16_from_bits(0x7f81)
    print(core.bit_pattern_f16(pass(kars)))
    print(core.bit_pattern_bf16(passBrain(van)))
    print(core.bit_pattern_f16(-kars))
    print(core.bit_pattern_bf16(-van))
    print(core.bit_pattern_f16(core.abs(-kars)))
    print(core.bit_pattern_bf16(core.copy_sign(van, -1.0)))
    let sum = kars + kars
    print(core.bit_pattern_f16(sum) & 0x7e00 == 0x7e00)
    let product = van * van
    print(core.bit_pattern_bf16(product) & 0x7fc0 == 0x7fc0)
    // NaNs whose low bits would carry into the sign when rounded stay NaN in bf16 (LLVM's
    // own expansion turns them into -0).
    print(core.bit_pattern_bf16(toBrain(core.f16_from_bits(0x7ffc))) & 0x7fc0 == 0x7fc0)
    print(core.bit_pattern_bf16(fromSingle(core.f32_from_bits(0x7fffffff))) & 0x7fc0 == 0x7fc0)
    print(core.bit_pattern_bf16(fromDouble(core.f64_from_bits(0x7fffffffffffffff))) & 0x7fc0 == 0x7fc0)
    return 67
}
func toBrain(_ x: f16) -> bf16 { return bf16(x) }
func fromSingle(_ x: f32) -> bf16 { return bf16(x) }
func fromDouble(_ x: f64) -> bf16 { return bf16(x) }
)",
                              {67, "31745\n32641\n64513\n65409\n31745\n65409\ntrue\ntrue\ntrue\n"
                                   "true\ntrue\n"});
}

TEST_CASE("16-bit floats cannot cross the C boundary", "[f16][diagnostics]") {
    auto c = compile(R"(@export("C") func kotor(_ x: u16, _ ohrid: f16) -> bf16 { return 0.0 }
@repr("C") struct Izmir {
    let ankara: f32
    let bursa: bf16
}
func main() {}
)");
    std::vector<const Diagnostic*> linkage, records;
    for (const auto& d : c->diagnostics.all()) {
        if (d.code == "E0212") {
            linkage.push_back(&d);
        } else if (d.code == "E0282") {
            records.push_back(&d);
        }
    }
    REQUIRE(linkage.size() == 2);
    CHECK(linkage[0]->message ==
          "C linkage cannot pass 'f16': C has no portable 16-bit float type");
    CHECK(c->sources.text(linkage[0]->span) == "f16");
    REQUIRE(linkage[0]->notes.size() == 1);
    CHECK(linkage[0]->notes[0] ==
          "pass the bit pattern as u16: core.bit_pattern_f16(value) and core.f16_from_bits(bits)");
    CHECK(c->sources.text(linkage[1]->span) == "bf16");
    CHECK(linkage[1]->notes[0].find("core.bit_pattern_bf16") != std::string::npos);
    REQUIRE(records.size() == 1);
    REQUIRE(records[0]->labels.size() == 1);
    CHECK(c->sources.text(records[0]->labels[0].span).find("bursa") != std::string::npos);
    CHECK(records[0]->labels[0].message ==
          "'bf16' has no portable C type; store its bit pattern as u16");
    auto json = c->diagnostics.render_json(c->sources);
    CHECK(json.find("\"E0212\"") != std::string::npos);
    CHECK(json.find("C has no portable 16-bit float type") != std::string::npos);
}
