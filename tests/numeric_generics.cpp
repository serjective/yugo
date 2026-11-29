#include "concurrency_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using namespace yugo::concurrency_test;

namespace {
std::vector<std::pair<std::string, std::string>> errors(const std::string& source) {
    auto c = compile(source);
    std::vector<std::pair<std::string, std::string>> result;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            result.emplace_back(diagnostic.code, std::string(c->sources.text(diagnostic.span)));
        }
    }
    return result;
}
}

TEST_CASE("family-bound generics use built-in operators and literals per instance",
          "[numeric-generics]") {
    execute(R"(
import core
func total<T: core.Integer>(_ values: borrowing [T; 3]) -> T {
    var sum: T = 0
    for i in 0..<3 { sum += values[i] }
    return sum
}
func mix<T: core.Integer>(_ x: T) -> T { return ((x &* 3) ^ (x >> 1)) & ~0 }
func mostar<T: core.Floating>(_ a: T, _ b: T) -> T { return (a + b) / 2 }
func flip<T: core.SignedInteger>(_ x: T) -> T { return -x }
func largest<T: core.Numeric>(_ a: T, _ b: T, _ c: T) -> T { return core.max(core.max(a, b), c) }
func main() -> Int {
    let bytes: [u8; 3] = [20, 40, 7]
    let wide: [i64; 3] = [60, 5, 2]
    var result = Int(total(bytes)) - 67 + total(wide)
    result += Int(mix(u8(4))) - Int(mix(i32(4)))
    let average = mostar(f32(60.5), f32(73.5))
    if average != 67.0 { return 1 }
    if mostar(0.25, 0.75) != 0.5 { return 2 }
    result += Int(flip(i16(-7))) - 7
    if largest(1.5, 67.25, -3.0) != 67.25 { return 3 }
    return result + Int(largest(u16(3), u16(2), u16(1))) - 3
}
)");
}

TEST_CASE("family conversions are checked for each instance", "[numeric-generics]") {
    execute(R"(
import core
func widen<T: core.Integer>(_ x: T) -> Int { return Int(x) }
func narrow<T: core.Integer>(_ x: Int) -> T { return T(x) }
func scale<T: core.Floating>(_ x: Int) -> T { return T(x) * 2 }
func code<T: core.Integer>(_ c: Char) -> T { return T(u32(c)) }
func main() -> Int {
    let a: u8 = narrow<u8>(60)
    let b: i64 = narrow<i64>(-7)
    let c: f64 = scale<f64>(7)
    return widen(a) + widen(b) + Int(c) + widen(code<u16>('\u{0}'))
}
)");
    traps(R"(
import core
func narrow<T: core.Integer>(_ x: Int) -> T { return T(x) }
func main() -> Int { let a: u8 = narrow<u8>(300); return Int(a) }
)",
          "out of range");
}

TEST_CASE("generic arithmetic keeps the profile's overflow behavior", "[numeric-generics]") {
    const std::string source = R"(
import core
func add<T: core.Integer>(_ a: T, _ b: T) -> T { return a + b }
func main() -> Int { return Int(add(u8(200), u8(100))) + 23 }
)";
    auto release = compile(source, true, Profile::Release);
    INFO(release->diagnostics.render_text(release->sources));
    REQUIRE(release->ok());
    auto wrapped = mir::interpret(release->module, {}, 5000000);
    INFO(wrapped.error);
    REQUIRE(wrapped.ok());
    CHECK(wrapped.result == 67);
    auto debug = compile(source, true, Profile::Debug);
    REQUIRE(debug->ok());
    auto trapped = mir::interpret(debug->module, {}, 5000000);
    REQUIRE_FALSE(trapped.ok());
    CHECK(trapped.error.find("overflow") != std::string::npos);
}

TEST_CASE("generic checked and saturating helpers cover every width", "[numeric-generics]") {
    execute(R"(
import core
func main() -> Int {
    var score = 0
    if case .none = core.checked_add(u8(250), 10) { score += 10 }
    if case .some(let v) = core.checked_subtract(i16(-32000), 800) { score -= Int(v) } else { score += 10 }
    if core.saturating_multiply(i32(-2000000000), 2) == i32(-2147483648) { score += 10 }
    if core.saturating_negate(i8(-128)) == 127 { score += 10 }
    if case .none = core.checked_multiply(Int(-9223372036854775807) - 1, -1) { score += 10 }
    if core.saturating_subtract(UInt(3), 5) == 0 { score += 10 }
    if core.clamp(u32(99), lower: 1, upper: 7) == 7 { score += 7 }
    return score
}
)");
}

TEST_CASE("integer literals take exact floating types", "[numeric-generics]") {
    execute("func main() -> Int { let x: f64 = 60; let y: f32 = -7; return Int(x - f64(y)) }");
    CHECK(errors("func main() { let y: f32 = 16777217 }") ==
          std::vector<std::pair<std::string, std::string>>{{"E0204", "16777217"}});
}

TEST_CASE("numeric generic diagnostics", "[numeric-generics][diagnostics]") {
    using Expected = std::vector<std::pair<std::string, std::string>>;
    CHECK(errors("import core\nfunc f<T: core.Numeric>(_ a: T, _ b: T) -> T { return a % b }") ==
          Expected{{"E0203", "a % b"}});
    CHECK(errors("func f<T>(_ a: T, _ b: T) -> T { return a + b }") ==
          Expected{{"E0203", "a + b"}});
    CHECK(errors("import core\nfunc f<T: core.UnsignedInteger>() -> T { return -1 }") ==
          Expected{{"E0204", "1"}});
    CHECK(errors("import core\nstruct Kapija: core.Integer { let n: Int }") ==
          Expected{{"E0227", "core.Integer"}});
    auto c = compile(R"(
import core
func edirne<T: core.Integer>() -> T { return 300 }
func unused<T: core.Integer>() -> T { return 300 }
func main() -> Int { let _wide: i16 = edirne<i16>(); let _narrow: u8 = edirne<u8>(); return 67 }
)");
    REQUIRE_FALSE(c->ok());
    const auto& all = c->diagnostics.all();
    REQUIRE(all.size() == 1);
    CHECK(all[0].code == "E0204");
    CHECK(c->sources.text(all[0].span) == "300");
    CHECK(all[0].message.find("'u8'") != std::string::npos);
    REQUIRE_FALSE(all[0].labels.empty());
    CHECK(c->sources.text(all[0].labels[0].span).find("edirne<u8>()") != std::string::npos);
}
