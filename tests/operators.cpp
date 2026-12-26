#include "collection_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes operator_errors(const std::string& source) {
    auto c = collection_test::compile_source(source);
    Codes codes;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            codes.emplace_back(diagnostic.code, std::string(c->sources.text(diagnostic.span)));
        }
    }
    return codes;
}
const Diagnostic& first_diagnostic(const Compilation& c) {
    REQUIRE_FALSE(c.diagnostics.all().empty());
    return c.diagnostics.all().front();
}
}

TEST_CASE("user types implement arithmetic through operator protocols", "[operators]") {
    collection_test::execute(R"(
import core
struct Vektor: core.Add, core.Subtract, core.Multiply, core.Divide, core.Remainder, core.Negate {
    let x: Int
    let y: Int
    func add(_ other: borrowing Self) -> Self { return Vektor(x: self.x + other.x, y: self.y + other.y) }
    func subtract(_ other: borrowing Self) -> Self { return Vektor(x: self.x - other.x, y: self.y - other.y) }
    func multiply(_ other: borrowing Self) -> Self { return Vektor(x: self.x * other.x, y: self.y * other.y) }
    func divide(_ other: borrowing Self) -> Self { return Vektor(x: self.x / other.x, y: self.y / other.y) }
    func remainder(_ other: borrowing Self) -> Self { return Vektor(x: self.x % other.x, y: self.y % other.y) }
    func negate() -> Self { return Vektor(x: -self.x, y: -self.y) }
}
func main() -> Int {
    let a = Vektor(x: 6, y: 7)
    let b = Vektor(x: 2, y: 3)
    // Precedence is the built-in one: * binds tighter than + and -, unary minus tightest.
    let c = a + b * a - -b
    assert(c.x == 6 + 12 + 2 && c.y == 7 + 21 + 3)
    let d = a / b % b
    assert(d.x == 1 && d.y == 2)
    return c.x * 3 + 7 + d.x - d.y + 1
}
)");
}

TEST_CASE("comparisons use Equatable and Comparable", "[operators]") {
    collection_test::execute(R"(
import core
import text
struct Verzija: core.Equatable, core.Comparable {
    let glavna: Int
    let sporedna: Int
}
enum Grad: core.Equatable, core.Comparable { case beograd; case istanbul; case sarajevo }
func najveci<T: core.Comparable & Copyable>(_ a: T, _ b: T) -> T {
    if a < b {
        return b
    }
    return a
}
func main() -> Int {
    let stara = Verzija(glavna: 1, sporedna: 9)
    let nova = Verzija(glavna: 2, sporedna: 0)
    assert(stara == stara && stara != nova)
    assert(stara < nova && stara <= nova && nova > stara && nova >= stara)
    assert(!(nova < stara) && !(stara > nova) && stara <= stara && stara >= stara)
    let grad = Grad.istanbul
    assert(grad == .istanbul && grad != .beograd && grad < .sarajevo)
    let a: StaticString = "Ankara"
    let b: StaticString = "Antalya"
    assert(a < b && a != b && a == "Ankara")
    switch text.string("Bursa") {
    case .ok(let s):
        switch text.string("Bursa") {
        case .ok(let t): assert(s == t)
        case .err(_): return 1
        }
    case .err(_): return 2
    }
    assert(najveci(stara, nova) == nova)
    return najveci(60, 67)
}
)");
}

TEST_CASE("noncopyable operands are borrowed and results drop in order", "[operators]") {
    collection_test::execute(R"(
import core
noncopyable struct Matrica: core.Add, core.Multiply {
    let a: Int
    func add(_ other: borrowing Self) -> Self { return Matrica(a: self.a + other.a) }
    func multiply(_ other: borrowing Self) -> Self { return Matrica(a: self.a * other.a) }
    deinit { print(self.a) }
}
func dvaput<T: core.Add>(_ value: borrowing T) -> T { return value + value }
func main() -> Int {
    let m = Matrica(a: 6) * Matrica(a: 10) + Matrica(a: 7)
    let n = dvaput(m)
    return n.a - m.a
}
)");
}

TEST_CASE("built-in numeric types conform to the operator protocols", "[operators]") {
    collection_test::execute(R"(
import core
func zbir<T: core.Add>(_ a: T, _ b: T) -> T { return a + b }
func razlika<T: core.Subtract & core.Negate>(_ a: T, _ b: T) -> T { return -(b - a) }
func ostatak<T: core.Integer>(_ a: T, _ b: T) -> T { return zbir(a % b, a - a) }
func numericki<T: core.Numeric>(_ a: T) -> T { return zbir(a, a) - a }
func main() -> Int {
    let f = zbir(6.5, 0.5)
    assert(f == 7.0)
    assert(zbir(u8(60), u8(7)) == u8(67))
    assert(3.add(4) == 7 && 7.multiply(2) == 14 && 9.negate() == -9)
    return razlika(70, 3) + ostatak(67, 100) - numericki(67)
}
)");
}

TEST_CASE("numeric generic bodies keep native operators", "[operators][mir]") {
    auto c = collection_test::compile_source(R"(
import core
func numericki<T: core.Numeric>(_ a: T, _ b: T) -> T { return a + b * a }
func main() -> Int { return numericki(30, 1) + 7 }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    bool native = false;
    for (const auto& function : c->module.functions) {
        if (function.name.starts_with("Main.numericki")) {
            for (const auto& block : function.blocks) {
                for (const auto& instruction : block.instructions) {
                    CHECK(instruction.op != mir::Op::Call);
                    native = native || instruction.op == mir::Op::Binary;
                }
            }
        }
    }
    CHECK(native);
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("operator diagnostics name the protocol and the fix", "[operators][diagnostics]") {
    CHECK(operator_errors(R"(import core
struct Tacka { let x: Int }
func main() { let a = Tacka(x: 1); let b = a + a }
)") == Codes{{"E0203", "a + a"}});
    auto c = collection_test::compile_source(R"(import core
struct Tacka { let x: Int }
func main() { let a = Tacka(x: 1); let b = a < a }
)");
    const auto& comparison = first_diagnostic(*c);
    CHECK(comparison.message ==
          "'Main.Tacka' does not conform to core.Comparable, required by '<'");
    REQUIRE(comparison.labels.size() == 2);
    CHECK(comparison.labels[0].message == "the left operand selects the operator");
    CHECK(
        comparison.notes ==
        std::vector<std::string>{
            "declare the conformance to core.Comparable; it is derived when every field conforms"});
    c = collection_test::compile_source(R"(import core
func f<T>(_ a: borrowing T) -> T { return a + a }
)");
    CHECK(first_diagnostic(*c).message == "'T' does not conform to core.Add, required by '+'");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"add 'T: core.Add' to its generic parameter"});
    c = collection_test::compile_source(R"(import core
struct Tacka { let x: Int }
func main() { let a = Tacka(x: 1); let b = -a }
)");
    CHECK(first_diagnostic(*c).message ==
          "'Main.Tacka' does not conform to core.Negate, required by '-'");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{
              "declare the conformance to core.Negate and implement 'func negate() -> Self'"});
    CHECK(operator_errors(R"(import core
struct S: core.Add { let x: Int; func add(_ other: borrowing Self) -> Self { return S(x: 0) } }
func main() { let a = S(x: 1); let b = a & a; let c = a &+ a }
)") == Codes{{"E0203", "a & a"}, {"E0203", "a &+ a"}});
    CHECK(operator_errors(R"(import core
struct S: core.Add { let x: Int; func add(_ other: borrowing Self) -> Self { return S(x: 0) } }
func main() { let a = S(x: 1); let b = 1 + a }
)")
              .front()
              .first == "E0203");
    CHECK(operator_errors(R"(import core
struct S { let x: Int; func add(_ other: borrowing Self) -> Self { return S(x: 0) } }
func main() { let a = S(x: 1); let b = a + a }
)") == Codes{{"E0203", "a + a"}});
}

TEST_CASE("user operators cannot run at compile time", "[operators][diagnostics]") {
    CHECK(operator_errors(R"(import core
struct V: core.Add { let x: Int; func add(_ other: borrowing Self) -> Self { return V(x: self.x + other.x) } }
const dva = V(x: 1) + V(x: 1)
)") == Codes{{"E0351", "V(x: 1) + V(x: 1)"}});
    auto c = collection_test::compile_source(R"(import core
struct V: core.Add { let x: Int; func add(_ other: borrowing Self) -> Self { return V(x: self.x + other.x) } }
const func zbir(_ a: V, _ b: V) -> V { return a + b }
)");
    REQUIRE_FALSE(c->ok());
    CHECK(first_diagnostic(*c).code == "E0351");
}

TEST_CASE("protocols refining closed numeric protocols stay closed",
          "[operators][numeric-generics]") {
    CHECK(operator_errors(R"(import core
protocol Velika: core.Integer {}
struct Kula: Velika { let visina: Int }
)") == Codes{{"E0227", "Velika"}});
}

TEST_CASE("compound assignment updates in place or assigns the result", "[operators]") {
    collection_test::execute(R"(
import core
struct Vektor: core.Add, core.AddAssign, core.Subtract {
    var x: Int
    func add(_ other: borrowing Self) -> Self { return Vektor(x: self.x + other.x) }
    mutating func add_assign(_ other: borrowing Self) { self.x += other.x * 10 }
    func subtract(_ other: borrowing Self) -> Self { return Vektor(x: self.x - other.x) }
}
noncopyable struct Tezina: core.Add {
    let kg: Int
    func add(_ other: borrowing Self) -> Self { return Tezina(kg: self.kg + other.kg) }
    deinit { print(self.kg) }
}
struct Torba { var tezina: Tezina }
func main() -> Int {
    var v = Vektor(x: 1)
    v += Vektor(x: 2)  // add_assign: 1 + 20
    v += v             // the right operand is copied first: 21 + 210
    v -= Vektor(x: 1)  // no SubtractAssign: v = v - Vektor(x: 1)
    var t = Tezina(kg: 60)
    t += Tezina(kg: 7) // t = t + ..., dropping the old value
    var w = Tezina(kg: 1)
    w += w             // add borrows both operands
    var torba = Torba(tezina: Tezina(kg: 3))
    torba.tezina += Tezina(kg: 4)
    return v.x - 230 + t.kg - w.kg - torba.tezina.kg + 9
}
)");
}

TEST_CASE("bitwise shift and wrapping compound assignment update integers", "[operators][native]") {
    collection_test::execute(R"(
import simd

// Each form computes what its operator does, on any integer type, element, field or lane.
struct Kapija { var bitovi: u8 }
func edirne() -> Int {
    var a: UInt = 0b1100
    a ^= 0b1010
    a |= 0b0001
    a &= 0b0111
    a <<= 4
    a >>= 2
    var b = [i16(5), 6]
    b[1] ^= 3
    var k = Kapija(bitovi: 0xF0)
    k.bitovi |= 0x0F
    k.bitovi >>= 4
    return Int(a) * 100 + Int(b[1]) * 10 + Int(k.bitovi) - 2865
}
// The wrapping forms never trap, in every profile.
func trabzon() -> Int {
    var x = Int.max_value
    x &+= 1
    var y = u8(0)
    y &-= 1
    var z = i32(65536)
    z &*= 65536
    var wrapped = 0
    if x == Int.min_value { wrapped = 1 }
    return wrapped + Int(y) - 255 + Int(z)
}
func rize() -> Int {
    var v: simd.Vector<u32, 4> = [1, 2, 3, 4]
    let tri: simd.Vector<u32, 4> = [3, 3, 3, 3]
    let jedan: simd.Vector<u32, 4> = [1, 1, 1, 1]
    v ^= tri
    v <<= jedan
    v &*= tri
    return Int(simd.sum_lanes(v)) - 60
}
func main() -> Int {
    return edirne() + trabzon() + rize() + 67 - 1
}
)");
}

TEST_CASE("bitwise and wrapping compound assignment require integer storage",
          "[operators][diagnostics]") {
    for (const auto& [source, message] :
         {std::pair{"func main() { var f = 6.7; f ^= 1.0 }", "'^=' requires integer storage"},
          std::pair{"func main() { var b = true; b &= false }",
                    "compound assignment requires numeric storage"},
          std::pair{"func main() { var f: f32 = 6.7; f &+= 1.0 }",
                    "'&+=' requires integer storage"},
          std::pair{"func main() { var n: u8 = 6; let s: Int = 7; n <<= s }", ""}}) {
        INFO(source);
        auto c = collection_test::compile_source(source);
        REQUIRE_FALSE(c->ok());
        const auto& diagnostic = first_diagnostic(*c);
        CHECK(diagnostic.code == "E0203");
        CHECK(diagnostic.message.find(message) != std::string::npos);
    }
}

TEST_CASE("a separator is a safe fix only before the start of a statement",
          "[operators][diagnostics]") {
    for (const auto& [source, safe] : {std::pair{"func main() { let n = 67 let m = 7 }", true},
                                       std::pair{"func main() { let n = 67 ^= 7 }", false}}) {
        INFO(source);
        auto c = collection_test::compile_source(source);
        REQUIRE_FALSE(c->ok());
        const auto& diagnostic = first_diagnostic(*c);
        CHECK(diagnostic.code == "E0101");
        REQUIRE(diagnostic.fixes.size() == 1);
        CHECK(diagnostic.fixes[0].machine_applicable == safe);
    }
}

TEST_CASE("truncating conversions keep the low bits in every profile",
          "[operators][conversions][native]") {
    collection_test::execute(R"(
struct Kosova { const maska: u8 = u8(truncating: 0x1FF) }
func main() -> Int {
    let veliko: Int = 0x1_0000_0043
    let nisko = u32(truncating: veliko)
    let minus: i64 = -1
    let sve = u16(truncating: minus)
    let suzeno = i8(truncating: 200)
    let siroko = i64(truncating: i8(-3))
    let neoznaceno = UInt(truncating: i32(-1))
    var greske = 0
    if sve != 65535 { greske += 1 }
    if suzeno != -56 { greske += 1 }
    if siroko != -3 { greske += 1 }
    if neoznaceno != 0xFFFF_FFFF_FFFF_FFFF { greske += 1 }
    if Kosova.maska != 255 { greske += 1 }
    return Int(nisko) + greske
}
)");
}

TEST_CASE("conversion labels other than truncating are rejected",
          "[operators][conversions][diagnostics]") {
    auto c = collection_test::compile_source("func main() { let x = UInt(bitPattern: -67) }");
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = first_diagnostic(*c);
    CHECK(diagnostic.code == "E0291");
    CHECK(diagnostic.message == "a scalar conversion takes no 'bitPattern:' label");
    REQUIRE(diagnostic.fixes.size() == 1);
    CHECK_FALSE(diagnostic.fixes[0].machine_applicable);
    CHECK(c->sources.text(diagnostic.fixes[0].span) == "bitPattern: ");
    for (const auto& source : {"func main() { let x = f64(truncating: 67) }",
                               "func main() { let x = u8(truncating: 6.7) }",
                               "func main() { let x = Char(truncating: 67) }"}) {
        INFO(source);
        auto rejected = collection_test::compile_source(source);
        REQUIRE_FALSE(rejected->ok());
        CHECK(first_diagnostic(*rejected).code == "E0203");
    }
}

TEST_CASE("a literal on the left takes the other operand's type", "[operators][literals]") {
    collection_test::execute(R"(
func main() -> Int {
    let x: u8 = 7
    let zbir = 60 + x
    let provjera: u8 = zbir
    var b = 0
    if 1 < x { b += 1 }
    if 7 == x { b += 1 }
    let f: f32 = 0.5
    let dvostruko = 2 * f
    let razlika = 1.5 - f
    let sirina: f32 = dvostruko + razlika
    // A shift's literal keeps its own type.
    let pomak = 1 << 3
    let siroki: Int = pomak
    return Int(provjera) + b + Int(sirina) - 4 + siroki - 8
}
)");
}

TEST_CASE("compound assignment diagnostics", "[operators][diagnostics]") {
    auto c = collection_test::compile_source(R"(import core
struct Tacka { var x: Int }
func main() { var a = Tacka(x: 1); a += Tacka(x: 2) }
)");
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = first_diagnostic(*c);
    CHECK(diagnostic.code == "E0203");
    CHECK(diagnostic.message == "'Main.Tacka' does not conform to core.Add, required by '+='");
    CHECK(diagnostic.notes ==
          std::vector<std::string>{
              "declare the conformance to core.Add and implement 'func add(_ other: borrowing "
              "Self) -> Self'",
              "'+=' then assigns the result; conform to core.AddAssign to update the value in "
              "place"});
    CHECK(operator_errors(R"(import core
struct V: core.Add { let x: Int; func add(_ other: borrowing Self) -> Self { return V(x: 0) } }
func main() { let a = V(x: 1); a += V(x: 2) }
)")
              .front()
              .first == "E0206");
}

namespace {
const char* matrica = R"(
import core
struct Matrica: core.Add, core.Multiply, core.MultiplyScalar, core.DivideScalar {
    typealias Scalar = f64
    let a: f64
    let b: f64
    let c: f64
    let d: f64
    func add(_ o: borrowing Self) -> Self {
        return Matrica(a: self.a + o.a, b: self.b + o.b, c: self.c + o.c, d: self.d + o.d)
    }
    func multiply(_ o: borrowing Self) -> Self {
        return Matrica(a: self.a * o.a + self.b * o.c, b: self.a * o.b + self.b * o.d,
                       c: self.c * o.a + self.d * o.c, d: self.c * o.b + self.d * o.d)
    }
    func multiply_scalar(_ s: borrowing f64) -> Self {
        return Matrica(a: self.a * s, b: self.b * s, c: self.c * s, d: self.d * s)
    }
    func divide_scalar(_ s: borrowing f64) -> Self {
        return Matrica(a: self.a / s, b: self.b / s, c: self.c / s, d: self.d / s)
    }
    func trag() -> f64 { return self.a + self.d }
}
)";
}

TEST_CASE("scalar operands scale user types from either side", "[operators]") {
    collection_test::execute(std::string(matrica) + R"(
struct Tezina: core.MultiplyScalar {
    typealias Scalar = f32
    let kg: f32
    func multiply_scalar(_ s: borrowing f32) -> Self { return Tezina(kg: self.kg * s) }
}
func main() -> Int {
    let m = Matrica(a: 1.0, b: 2.0, c: 3.0, d: 4.0)
    let s = 0.5
    // Literals take the Scalar's type on either side; precedence is the built-in one.
    let skalirana = m * 2.0 + 3 * m + m / 2.0 + s * m + m * s + -0.0 * m
    assert(skalirana.trag() == 10.0 + 15.0 + 2.5 + 5.0)
    // Same-type operands keep core.Multiply: the matrix product.
    let proizvod = m * m
    assert(proizvod.b == 10.0 && proizvod.c == 15.0)
    let t = 2 * Tezina(kg: 1.5) * 5.0
    return Int(skalirana.trag() + proizvod.trag() + f64(t.kg)) - 9
}
)");
}

TEST_CASE("commuted scalar operands evaluate left to right", "[operators]") {
    auto source = std::string(matrica) + R"(
func lijevo() -> f64 { print(1); return 2.0 }
func desno() -> Matrica { print(2); return Matrica(a: 30.0, b: 0.0, c: 0.0, d: 3.5) }
noncopyable struct Kesa: core.MultiplyScalar {
    typealias Scalar = Int
    let broj: Int
    func multiply_scalar(_ s: borrowing Int) -> Self { return Kesa(broj: self.broj * s) }
    deinit { print(self.broj) }
}
func main() -> Int {
    let o = lijevo() * desno()
    let k = 3 * Kesa(broj: 11)
    return Int(o.trag()) + k.broj - 33
}
)";
    collection_test::execute(source);
    auto c = collection_test::compile_source(source);
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module, {}, 20000000);
    REQUIRE(result.ok());
    CHECK(result.output == "1\n2\n11\n33\n");
}

TEST_CASE("generic code uses scalar operators", "[operators][generics]") {
    collection_test::execute(R"(
import core
struct Tezina: core.MultiplyScalar, core.DivideScalar {
    typealias Scalar = f32
    let kg: f32
    func multiply_scalar(_ s: borrowing f32) -> Self { return Tezina(kg: self.kg * s) }
    func divide_scalar(_ s: borrowing f32) -> Self { return Tezina(kg: self.kg / s) }
}
struct Novac: core.MultiplyScalar {
    typealias Scalar = Int
    let dinari: Int
    func multiply_scalar(_ s: borrowing Int) -> Self { return Novac(dinari: self.dinari * s) }
}
func skaliraj<T: core.MultiplyScalar & core.DivideScalar>(_ v: borrowing T, _ s: borrowing T.Scalar) -> T {
    return s * v / s * s
}
func udvostruci<T: core.MultiplyScalar>(_ v: borrowing T) -> T where T.Scalar: core.Floating {
    return 2.0 * v * 0.5 * 2
}
func utrostruci<T: core.MultiplyScalar>(_ v: borrowing T) -> T where T.Scalar: core.Integer {
    return 3 * v
}
func main() -> Int {
    let u = skaliraj(Tezina(kg: 15.0), 2.0)
    let w = udvostruci(Tezina(kg: 9.0))
    let n = utrostruci(Novac(dinari: 6))
    return Int(u.kg + w.kg) + n.dinari + 1
}
)");
}

TEST_CASE("scalar operator diagnostics", "[operators][diagnostics]") {
    auto first = [](const std::string& source) {
        auto c = collection_test::compile_source("import core\n" + source);
        REQUIRE_FALSE(c->ok());
        auto diagnostic = c->diagnostics.all().front();
        INFO(diagnostic.message);
        std::vector<std::string> labels;
        for (const auto& label : diagnostic.labels) {
            labels.push_back(std::string(c->sources.text(label.span)) + ": " + label.message);
        }
        return std::tuple{diagnostic.code, std::string(c->sources.text(diagnostic.span)),
                          diagnostic.message, labels, diagnostic.notes};
    };
    const std::string both =
        "struct M: core.Multiply, core.MultiplyScalar { typealias Scalar = f64; let x: f64; "
        "func multiply(_ o: borrowing Self) -> Self { return M(x: 0.0) }; "
        "func multiply_scalar(_ s: borrowing f64) -> Self { return M(x: 0.0) } }\n";
    const std::string product =
        "struct M: core.Multiply { let x: f64; "
        "func multiply(_ o: borrowing Self) -> Self { return M(x: 0.0) } }\n";
    auto [code, span, message, labels, notes] =
        first(both + "func main() { let m = M(x: 1.0); let f: f32 = 2.0; let a = m * f }");
    CHECK(code == "E0203");
    CHECK(span == "f");
    CHECK(message == "expected 'Main.M' or its Scalar 'f64', found 'f32'");
    CHECK(labels == std::vector<std::string>{"m: the left operand selects the operator"});
    CHECK(notes ==
          std::vector<std::string>{"numeric conversions must be explicit, as in 'f64(...)'"});
    std::tie(code, span, message, labels, notes) = first(
        both + "struct V { let y: f64 }\nfunc main() { let m = M(x: 1.0); let a = m * V(y: 1.0) }");
    CHECK(span == "V(y: 1.0)");
    CHECK(notes ==
          std::vector<std::string>{"combine 'Main.M' with 'Main.V' through a named method"});
    std::tie(code, span, message, labels, notes) =
        first(both + "func main() { let m = M(x: 1.0); let f: f32 = 2.0; let a = f * m }");
    CHECK(span == "f");
    CHECK(message == "expected 'f64', the Scalar of 'Main.M', found 'f32'");
    CHECK(labels == std::vector<std::string>{
                        "m: the right operand selects the operator when the left one is its "
                        "Scalar"});
    std::tie(code, span, message, labels, notes) =
        first(product + "func main() { let m = M(x: 1.0); let a = m * 2.0 }");
    CHECK(span == "m * 2.0");
    CHECK(message ==
          "'Main.M' does not conform to core.MultiplyScalar, required by '*' with a 'f64' operand");
    CHECK(notes == std::vector<std::string>{
                       "declare the conformance to core.MultiplyScalar with a 'typealias Scalar' "
                       "and implement 'func multiply_scalar(_ scalar: borrowing Self.Scalar) -> "
                       "Self'",
                       "core.Multiply takes another 'Main.M'"});
    std::tie(code, span, message, labels, notes) =
        first(product + "func main() { let m = M(x: 1.0); let a = 2 * m }");
    CHECK(message == "'Main.M' does not conform to core.MultiplyScalar, required by '*' with a "
                     "left operand of type 'i64'");
    std::tie(code, span, message, labels, notes) =
        first("func f<T: core.Multiply>(_ v: borrowing T) -> T { return v * 2 }");
    CHECK(notes == std::vector<std::string>{"add 'T: core.MultiplyScalar' to its generic parameter",
                                            "core.Multiply takes another 'T'"});
    std::tie(code, span, message, labels, notes) =
        first("func f<T: core.MultiplyScalar>(_ v: borrowing T) -> T { return v * 2.0 }");
    CHECK(message == "expected 'T.Scalar', the Scalar of 'T', found 'f64'");
    CHECK(notes == std::vector<std::string>{
                       "a literal takes the type 'T.Scalar' only with a numeric bound, as in "
                       "'where T.Scalar: core.Floating'"});
    std::tie(code, span, message, labels, notes) =
        first("struct M: core.DivideScalar { typealias Scalar = f64; let x: f64; func "
              "divide_scalar(_ s: borrowing f64) -> Self { return M(x: 0.0) } }\n"
              "func main() { let m = M(x: 1.0); let a = 2.0 / m }");
    CHECK(span == "2.0 / m");
    CHECK(message == "'/' cannot divide 'f64' by 'Main.M'");
    CHECK(notes == std::vector<std::string>{
                       "core.DivideScalar divides 'Main.M' by its Scalar ('m / s'); there is no "
                       "'s / m' form, so use a named method"});
    std::tie(code, span, message, labels, notes) =
        first("struct S: core.Add { let x: Int; func add(_ other: borrowing Self) -> Self { "
              "return S(x: 0) } }\nfunc main() { let a = S(x: 1); let b = 1 + a }");
    CHECK(span == "a");
    CHECK(message == "expected 'i64', found 'Main.S'");
    CHECK(notes == std::vector<std::string>{
                       "both operands of '+' have the left operand's type; only '*' and '/' "
                       "take a scalar operand (core.MultiplyScalar, core.DivideScalar)"});
    CHECK(operator_errors("import core\nstruct M: core.MultiplyScalar { let x: f64; func "
                          "multiply_scalar(_ s: borrowing f64) -> Self { return M(x: 0.0) } }")
              .front()
              .first == "E0253");
    CHECK(operator_errors("import core\nstruct M: core.MultiplyScalar { typealias Scalar = f64; "
                          "let x: f64; func multiply_scalar(_ s: borrowing f64) -> Self { return "
                          "M(x: 0.0) } }\nconst k = M(x: 1.0) * 2.0") ==
          Codes{{"E0351", "M(x: 1.0) * 2.0"}});
}

TEST_CASE("scalar compound assignment updates in place or assigns the result", "[operators]") {
    auto source = R"(
import core
struct Vektor: core.MultiplyScalar, core.MultiplyScalarAssign, core.DivideScalar {
    typealias Scalar = Int
    var x: Int
    func multiply_scalar(_ s: borrowing Int) -> Self { return Vektor(x: self.x * s) }
    // In place multiplies by ten times the scalar, so the path taken is visible.
    mutating func multiply_scalar_assign(_ s: borrowing Int) { self.x *= s * 10 }
    func divide_scalar(_ s: borrowing Int) -> Self { return Vektor(x: self.x / s) }
}
noncopyable struct Tezina: core.MultiplyScalar {
    typealias Scalar = Int
    let kg: Int
    func multiply_scalar(_ s: borrowing Int) -> Self { return Tezina(kg: self.kg * s) }
    deinit { print(self.kg) }
}
struct Torba { var tezina: Vektor }
func main() -> Int {
    var v = Vektor(x: 4)
    v *= 2
    v /= 4
    assert(v.x == 20)
    var t = Tezina(kg: 5)
    t *= 3
    var torba = Torba(tezina: Vektor(x: 1))
    torba.tezina *= 2
    var kese = core.buffer_from([Vektor(x: 1), Vektor(x: 1)])
    kese[0] *= kese.count()
    var w = Vektor(x: 3)
    w *= w.x
    assert(w.x == 90)
    return v.x + torba.tezina.x + kese[0].x + t.kg - w.x + 82
}
)";
    collection_test::execute(source);
    auto c = collection_test::compile_source(source);
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module, {}, 20000000);
    REQUIRE(result.ok());
    CHECK(result.output == "5\n15\n");
}

TEST_CASE("scalar compound assignment diagnostics", "[operators][diagnostics]") {
    auto c = collection_test::compile_source(R"(import core
struct M: core.Multiply { var x: f64; func multiply(_ o: borrowing Self) -> Self { return M(x: 0.0) } }
func main() { var m = M(x: 1.0); m *= 2.0 }
)");
    CHECK(
        first_diagnostic(*c).message ==
        "'Main.M' does not conform to core.MultiplyScalar, required by '*=' with a 'f64' operand");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{
              "declare the conformance to core.MultiplyScalar with a 'typealias Scalar' and "
              "implement 'func multiply_scalar(_ scalar: borrowing Self.Scalar) -> Self'",
              "core.Multiply takes another 'Main.M'",
              "'*=' then assigns the result; conform to core.MultiplyScalarAssign to update the "
              "value in place"});
    c = collection_test::compile_source(R"(import core
struct M: core.MultiplyScalarAssign { typealias Scalar = f64; var x: f64; mutating func multiply_scalar_assign(_ s: borrowing f64) { } }
func main() { var m = M(x: 1.0); let f: f32 = 1.0; m *= f }
)");
    CHECK(first_diagnostic(*c).message == "expected 'f64', the Scalar of 'Main.M', found 'f32'");
    CHECK(operator_errors(R"(import core
func f<T: core.MultiplyScalar>(_ v: inout T) { v *= 2 }
)") == Codes{{"E0203", "2"}});
    CHECK(operator_errors(R"(import core
struct M: core.MultiplyScalar { typealias Scalar = f64; var x: f64; func multiply_scalar(_ s: borrowing f64) -> Self { return M(x: 0.0) } }
func main() { let m = M(x: 1.0); m *= 2.0 }
)") == Codes{{"E0206", "m"}});
}

TEST_CASE("compound updates see completed inout calls and evaluate each index once",
          "[operators][mir]") {
    collection_test::execute(R"(
import core
struct Drina { var tok: Int }
func uzmi(_ tok: inout Int) -> Int { tok += 9; return 1 }
func red(_ broj: inout Int) -> Int { broj += 1; return broj }
func main() -> Int {
    var tok = 0
    tok += uzmi(&tok) * 8
    assert(tok == 17)
    var drina = Drina(tok: 0)
    drina.tok += uzmi(&drina.tok) * 8
    assert(drina.tok == 17)
    var nis = [0,0,0]
    var broj = 0
    nis[red(&broj)] += uzmi(&nis[broj]) * 8
    assert(broj == 1 && nis[0] == 0 && nis[1] == 17 && nis[2] == 0)
    var bolu = [Drina(tok: 0)]
    bolu[0].tok &+= uzmi(&bolu[0].tok) * 8
    assert(bolu[0].tok == 17)
    return 67
}
)");
}
