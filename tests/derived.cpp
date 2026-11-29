#include "concurrency_support.h"
#include "yugo/system_host.h"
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
void execute_io(const std::string& source, const Expectation& expected) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            mir::VirtualSystem system({});
            mir::InterpretOptions options;
            options.steps = 100000000;
            options.system = &system;
            auto result = mir::interpret(c->module, options);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == expected.exit);
            CHECK(result.output == expected.output);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = native(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == static_cast<int>(expected.exit));
                CHECK(run.out == expected.output);
            }
#endif
        }
    }
}
}

TEST_CASE("declared conformances derive equality, hashing, order and text", "[derived]") {
    execute_io(R"yugo(
import core
import io
struct City: core.Hashable, core.Comparable, core.Format {
    let name: StaticString
    let population: Int
    private let code: (u8, Char)
}
enum Gate: core.Hashable, core.Comparable, core.Format {
    case open(Int)
    case shut
    case route(City, Optional<Int>)
}
func order(_ value: core.Ordering) -> Int {
    switch value {
    case .less: return -1
    case .equal: return 0
    case .greater: return 1
    }
}
func main() -> Int {
    let mostar = City(name: "Mostar", population: 67, code: (7, 'm'))
    let copy = City(name: "Mostar", population: 67, code: (7, 'm'))
    let izmir = City(name: "Izmir", population: 67, code: (7, 'i'))
    var score = 0
    if mostar.equals(copy) && !mostar.equals(izmir) { score += 10 }
    let seed = core.HashSeed(low: 6, high: 7)
    if core.hash_value(mostar, seed: seed) == core.hash_value(copy, seed: seed) { score += 10 }
    score += order(izmir.compare(mostar)) * -10
    let a = Gate.route(mostar, .some(1))
    let b = Gate.route(copy, .none)
    let c = Gate.open(67)
    if !a.equals(b) && a.equals(a) { score += 10 }
    score += order(c.compare(a)) * -10 + order(b.compare(a)) * -7
    io.print_line("\(mostar)")
    io.print_line("\(a) \(b) \(Gate.shut) \(c)")
    var cities = core.hash_map<City, Int>(capacity: 4)
    let _ = cities.insert(mostar, 1)
    let _ = cities.insert(izmir, 2)
    if cities.contains(copy) { score += 10 }
    return score
}
)yugo",
               {67, "City(name: Mostar, population: 67, code: (7, m))\n"
                    ".route(City(name: Mostar, population: 67, code: (7, m)), .some(1)) "
                    ".route(City(name: Mostar, population: 67, code: (7, m)), .none) .shut "
                    ".open(67)\n"});
}

TEST_CASE("generic and nested types derive through their components", "[derived]") {
    execute_io(R"yugo(
import core
import io
struct Pair<T: core.Hashable & core.Format>: core.Hashable, core.Format {
    let first: T
    let second: T
}
struct Grid: core.Equatable, core.Format {
    let cells: [Int; 3]
    let owner: Pair<Int>
}
struct Custom: core.Format {
    let value: Int
    func format(_ sink: inout any core.Sink) -> Result<(), core.FormatError> {
        let text: StaticString = "custom"
        return text.format(&sink)
    }
}
func main() -> Int {
    let p = Pair<Int>(first: 60, second: 7)
    let g = Grid(cells: [1, 2, 3], owner: p)
    let h = Grid(cells: [1, 2, 4], owner: p)
    io.print_line("\(p) \(g) \(Custom(value: 1))")
    if g.equals(h) { return 1 }
    return p.first + p.second
}
)yugo",
               {67, "Pair(first: 60, second: 7) Grid(cells: [1, 2, 3], owner: Pair(first: 60, "
                    "second: 7)) custom\n"});
}

TEST_CASE("derived order reaches Result, tuple and array payloads; integers compare", "[derived]") {
    execute_io(R"yugo(
import core
import io
enum Signal: core.Comparable, core.Format {
    case quiet
    case level(Result<Int, Bool>)
    case pair((u8, Char), [Int; 2])
}
func rank<T: core.Integer>(_ a: T, _ b: T) -> Int {
    switch a.compare(b) {
    case .less: return 1
    case .equal: return 2
    case .greater: return 4
    }
}
func sameHash<T: core.Integer>(_ a: T, _ b: T) -> Bool {
    let seed = core.HashSeed(low: 1, high: 2)
    return core.hash_value(a, seed: seed) == core.hash_value(b, seed: seed)
}
func main() -> Int {
    let quiet = Signal.quiet
    let a = Signal.level(.ok(3))
    let b = Signal.level(.err(false))
    let c = Signal.pair((1, 'z'), [4, 5])
    let d = Signal.pair((1, 'z'), [4, 6])
    let again = Signal.level(.ok(3))
    var score = 0
    // Case order first, then payloads: ok before err, arrays element by element.
    if case .less = quiet.compare(a) { score += 10 }
    if case .less = a.compare(b) { score += 10 }
    if case .less = c.compare(d) { score += 10 }
    if case .greater = c.compare(a) { score += 10 }
    if a.equals(again) && !c.equals(d) { score += 20 }
    score += rank(i8(-3), i8(2)) + rank(u32(7), u32(7)) + rank(67, 1)
    if !sameHash(u16(67), u16(67)) { return 0 }
    io.print_line("\(a) \(b) \(c) \(quiet)")
    return score
}
)yugo",
               {67, ".level(.ok(3)) .level(.err(false)) .pair((1, z), [4, 5]) .quiet\n"});
}

TEST_CASE("derived conformance diagnostics", "[derived][diagnostics]") {
    using Expected = std::vector<std::pair<std::string, std::string>>;
    CHECK(errors("import core\nstruct Mostar: core.Equatable { let x: f64 }") ==
          Expected{{"E0229", "let x: f64"}});
    CHECK(errors("import core\nstruct Box<T>: core.Equatable { let value: T }") ==
          Expected{{"E0229", "let value: T"}});
    CHECK(errors("import core\nstruct Kapija { let id: Int }\n"
                 "enum Door: core.Hashable { case open(Kapija); case shut }") ==
          Expected{{"E0229", "open(Kapija)"}});
    CHECK(
        errors("import core\n@repr(\"C\") union Most: core.Equatable { let a: Int; let b: u8 }") ==
        Expected{{"E0229", "union Most: core.Equatable { let a: Int; let b: u8 }"}});
    CHECK(errors("import core\nstruct Split: core.Hashable {\n    let n: Int\n"
                 "    func equals(_ other: borrowing Self) -> Bool { return true }\n}")
              .front()
              .first == "E0229");
    auto c = compile("import core\nstruct Mostar: core.Equatable { let x: f64 }");
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    REQUIRE(diagnostic.labels.size() == 1);
    CHECK(c->sources.text(diagnostic.labels[0].span) == "core.Equatable");
    REQUIRE_FALSE(diagnostic.notes.empty());
    CHECK(diagnostic.notes[0].find("NaN") != std::string::npos);
}

TEST_CASE("tuples compare, hash and print when their elements do", "[derived][tuples]") {
    execute_io(R"yugo(
import core
import io
import text
struct Grad: core.Hashable, core.Comparable, core.Format {
    let ime: StaticString
    let mostovi: Int
}
struct Polje: core.Hashable { let p: (Int, Int) }
struct Par: core.Hashable { let a: Int; let b: Int }
func isti<T: core.Equatable>(_ a: borrowing T, _ b: borrowing T) -> Bool { return a == b }
func kljuc<T: core.Hashable>(_ v: borrowing T) -> UInt {
    return core.hash_value(v, seed: core.HashSeed(low: 67, high: 7))
}
func main() -> Int {
    let a = (1, 2)
    let b = (1, 3)
    assert(a == (1, 2) && a != b && a < b && b > a && a <= a && b >= a)
    assert(((1, "Beograd"), true) == ((1, "Beograd"), true))
    assert((Grad(ime: "Ankara", mostovi: 9), 1) < (Grad(ime: "Beograd", mostovi: 0), 0))
    assert(() == () && (67,) == (67,) && ('a', false) < ('a', true))
    assert(isti((Grad(ime: "Mostar", mostovi: 1), 2), (Grad(ime: "Mostar", mostovi: 1), 2)))
    assert((1, 2).equals((1, 2)))
    switch (text.string("Sarajevo"), text.string("Sarajevo")) {
    case (.ok(let s1), .ok(let s2)): assert((s1, 1) == (s2, 1))
    default: assert(false)
    }
    // A tuple hashes like the struct fields it would derive from.
    let seed = core.HashSeed(low: 67, high: 7)
    assert(core.hash_value(Polje(p: (1, 2)), seed: seed) == core.hash_value((1, 2), seed: seed))
    assert(core.hash_value(Par(a: 1, b: 2), seed: seed) == core.hash_value((1, 2), seed: seed))
    assert(kljuc((1, (2, 3))) == kljuc((1, (2, 3))))
    // Tuple-keyed maps and sets, with multi-index subscripts.
    var mapa = core.hash_map<(Int, Int), Int>(capacity: 0)
    for i in 0..<8 {
        for j in 0..<8 { mapa[i, j] = i * j }
    }
    mapa[(7, 7)] += 18
    assert(mapa.contains((3, 4)) && mapa.count() == 64)
    assert(test_remove(&mapa))
    let skup = core.hash_set_from([(1, 2), (3, 4), (1, 2)])
    io.print_line((1, "Sarajevo"))
    io.print_line((Grad(ime: "Izmir", mostovi: 3), (4, 2.5), ()))
    print("\((1, 2))")
    return mapa[7, 7] + skup.count() - 2
}
func test_remove(_ mapa: inout core.HashMap<(Int, Int), Int>) -> Bool {
    switch mapa.remove((0, 0)) {
    case .some(let entry): return entry.0 == (0, 0) && !mapa.contains((0, 0))
    case .none: return false
    }
}
)yugo",
               {67, "(1, Sarajevo)\n(Grad(ime: Izmir, mostovi: 3), (4, 2.5), ())\n(1, 2)\n"});
}

TEST_CASE("tuples reach generic and dynamic Format", "[derived][tuples]") {
    execute_io(R"yugo(
import core
struct Brojac: core.Sink {
    var bajtovi: Int
    mutating func put(_ bytes: ReadSpan<u8>) -> Result<(), core.FormatError> {
        self.bajtovi += bytes.count
        return .ok(())
    }
}
func main() -> Int {
    let par = (67, "Ankara")
    let r = Ref<any core.Format>(borrow par)
    var brojac = Brojac(bajtovi: 0)
    let sink = MutRef<any core.Sink>(inout brojac)
    let _ = r.pointee.format(&sink.pointee)
    assert(#conforms((Int, StaticString), core.Format) && !#conforms((Int, f64), core.Equatable))
    return brojac.bajtovi + 55
}
)yugo",
               {67, ""});
}

TEST_CASE("tuple conformance diagnostics", "[derived][tuples][diagnostics]") {
    auto first = [](const std::string& source) {
        auto c = compile("import core\nimport io\n" + source);
        REQUIRE_FALSE(c->ok());
        return c->diagnostics.all().front();
    };
    auto diagnostic = first("func main() { let a = (1, 2.0) == (1, 2.0) }");
    CHECK(diagnostic.code == "E0203");
    CHECK(diagnostic.message ==
          "'(i64, f64)' does not conform to core.Equatable, required by '=='");
    CHECK(diagnostic.notes ==
          std::vector<std::string>{
              "'(i64, f64)' is Equatable only when every element is; 'f64' does not conform to "
              "core.Equatable",
              "floating values have no Equatable conformance because NaN is not equal to itself"});
    REQUIRE(diagnostic.labels.size() == 2);
    CHECK(diagnostic.labels[1].message == "'f64' does not conform to core.Equatable");
    diagnostic = first("func main() { let a = (1, 2) + (3, 4) }");
    CHECK(diagnostic.notes ==
          std::vector<std::string>{"tuples conform only to core.Equatable, core.Hashable, "
                                   "core.Comparable and core.Format, when every element does"});
    diagnostic = first("func main() { let m = core.hash_map<(Int, f64), Int>(capacity: 0) }");
    CHECK(diagnostic.code == "E0250");
    CHECK(diagnostic.notes.front() == "'(i64, f64)' is Hashable only when every element is; "
                                      "'f64' does not conform to core.Hashable");
    diagnostic = first("struct Kula { let x: Int }\nfunc main() { let t = (1, Kula(x: 1)); "
                       "print(\"\\(t)\") }");
    CHECK(diagnostic.code == "E0228");
    CHECK(diagnostic.notes ==
          std::vector<std::string>{"'(i64, Main.Kula)' is Format only when every element is; "
                                   "'Main.Kula' does not conform to core.Format",
                                   "declare the conformance on 'Main.Kula'; it is derived when "
                                   "every field conforms"});
    diagnostic = first("struct Kapija: core.Equatable { let p: (Int, (u8, f32)) }");
    CHECK(diagnostic.code == "E0229");
    CHECK(diagnostic.notes.front() == "'(i64, (u8, f32))' is Equatable only when every element "
                                      "is; 'f32' does not conform to core.Equatable");
    diagnostic = first("func f<T>(_ a: borrowing (T, Int)) -> Bool { return a == a }");
    CHECK(diagnostic.notes.back() == "add 'T: core.Equatable' to its generic parameter");
    diagnostic = first("struct Kula { let x: Int }\nfunc main() { let t = (1, Kula(x: 1)); let r "
                       "= Ref<any core.Format>(borrow t) }");
    CHECK(diagnostic.code == "E0256");
}

TEST_CASE("Optional, Result and fixed arrays conform structurally", "[derived][structural]") {
    execute_io(R"yugo(
import core
import io
struct Polje: core.Hashable, core.Format {
    let o: Optional<Int>
    let a: [Int; 2]
}
func main() -> Int {
    let some: Optional<Int> = .some(3)
    let none: Optional<Int> = .none
    assert(some == .some(3) && some != nil && none == nil && nil == none && none < some)
    let ok: Result<Int, Bool> = .ok(3)
    let err: Result<Int, Bool> = .err(false)
    assert(ok == .ok(3) && ok < err && ok != err)
    assert([1, 2] == [1, 2] && [1, 2] < [1, 3] && [2, 0] > [1, 9])
    // Fields hash exactly as the values do on their own.
    let seed = core.HashSeed(low: 67, high: 7)
    let polje = Polje(o: .some(3), a: [4, 5])
    var h1 = core.hasher(seed)
    polje.hash_into(&h1)
    var h2 = core.hasher(seed)
    some.hash_into(&h2)
    [4, 5].hash_into(&h2)
    assert(h1.finish() == h2.finish())
    var mapa = core.hash_map<Optional<Int>, Int>(capacity: 0)
    mapa[.some(1)] = 30
    mapa[.none] = 30
    var nizovi = core.hash_map<[Int; 2], Int>(capacity: 0)
    nizovi[[1, 2]] = 7
    io.print_line(some)
    io.print_line(none)
    io.print_line(ok)
    io.print_line([1, 2, 3])
    io.print_line(Polje(o: .none, a: [6, 7]))
    return mapa[.some(1)] + mapa[.none] + nizovi[[1, 2]]
}
)yugo",
               {67, ".some(3)\n.none\n.ok(3)\n[1, 2, 3]\nPolje(o: .none, a: [6, 7])\n"});
}

TEST_CASE("hand-written internal witnesses serve derived and structural conformances",
          "[derived][structural]") {
    execute_io(R"yugo(
import core
import io
struct Para: core.Format, core.Comparable {
    let kurus: Int
    func format(_ sink: inout any core.Sink) -> Result<(), core.FormatError> {
        return self.kurus.format(&sink)
    }
    func equals(_ other: borrowing Para) -> Bool { return self.kurus == other.kurus }
    func compare(_ other: borrowing Para) -> core.Ordering {
        return self.kurus.compare(other.kurus)
    }
}
struct Cuzdan: core.Format, core.Comparable {
    let para: Para
    let yedek: Optional<Para>
}
func main() -> Int {
    let a = [Para(kurus: 60), Para(kurus: 7)]
    let b: Optional<Para> = .some(Para(kurus: 7))
    io.print_line(a)
    io.print_line(b)
    io.print_line((Para(kurus: 1), 2))
    io.print_line(Cuzdan(para: Para(kurus: 3), yedek: .none))
    assert(a == [Para(kurus: 60), Para(kurus: 7)] && a > [Para(kurus: 59), Para(kurus: 9)])
    assert(Cuzdan(para: Para(kurus: 3), yedek: b) < Cuzdan(para: Para(kurus: 4), yedek: .none))
    return a[0].kurus + a[1].kurus
}
)yugo",
               {67, "[60, 7]\n.some(7)\n(1, 2)\nCuzdan(para: 3, yedek: .none)\n"});
}

TEST_CASE("structural conformance diagnostics name the component",
          "[derived][structural][diagnostics]") {
    auto first = [](const std::string& source) {
        auto c = compile("import core\n" + source);
        REQUIRE_FALSE(c->ok());
        return c->diagnostics.all().front();
    };
    auto diagnostic = first("func main() { let a: Optional<f64> = .none; let b = a == nil }");
    CHECK(diagnostic.code == "E0203");
    CHECK(diagnostic.notes.front() == "'Optional<f64>' is Equatable only when its payload is; "
                                      "'f64' does not conform to core.Equatable");
    CHECK(diagnostic.notes.back() == "test for nil without Equatable: 'if case .none = value'");
    diagnostic =
        first("struct Kula { let x: Int }\nfunc main() { let a: Result<Int, Kula> = .ok(1); "
              "let b = a == a }");
    CHECK(diagnostic.notes.front() == "'Result<i64, Main.Kula>' is Equatable only when both "
                                      "payloads are; 'Main.Kula' does not conform to "
                                      "core.Equatable");
    diagnostic = first("func main() { let a = [1.5, 2.5]; let b = a == a }");
    CHECK(diagnostic.notes.front() == "'[f64; 2]' is Equatable only when its element is; 'f64' "
                                      "does not conform to core.Equatable");
    diagnostic = first("func main() { let a: Optional<Int> = .none; let b = a == 3 }");
    CHECK(diagnostic.code == "E0203");
    CHECK(std::find(diagnostic.notes.begin(), diagnostic.notes.end(), "compare with '.some(3)'") !=
          diagnostic.notes.end());
}

TEST_CASE("enum labels belong to cases and survive reflection and formatting",
          "[patterns][derived]") {
    execute_io(R"YUGO(
import core
import io
public enum Oblik: core.Format { case pravougaonik(sirina: Int, visina: Int); case polozaj(x: Int, y: Int); case par(Int, Int) }
func main() -> Int {
    let oblik = Oblik.pravougaonik(sirina: 30, visina: 37)
    print("\(oblik)")
    print(#case_payload_label(Oblik, 0, 0))
    print(#case_payload_label(Oblik, 1, 0))
    switch oblik {
    case .pravougaonik(visina: let mostar, sirina: let nis): return nis + mostar
    case .polozaj(_, _), .par(_, _): return 0
    }
}
)YUGO",
               {67, ".pravougaonik(sirina: 30, visina: 37)\nsirina\nx\n"});
}

TEST_CASE("wide payload-free enums derive equality, hashing and order", "[derived][budget]") {
    std::string kapija =
        "import core\nimport io\nenum Kapija: core.Hashable, core.Comparable, core.Format {";
    for (int i = 0; i < 67; ++i) {
        kapija += " case istanbul" + std::to_string(i) + ";";
    }
    execute_io(kapija + R"YUGO( }
enum Kervan: core.Hashable, core.Comparable { case sarajevo(Int); case ohrid; case izmir(Int, Bool); case nis }
func kapija_score(_ a: Kapija, _ b: Kapija, _ c: Kapija) -> Int {
    var score = 0
    if a == b { score += 1 }
    if a != c { score += 2 }
    if c.compare(a) == .less { score += 4 }
    let seed = core.HashSeed(low: 6, high: 7)
    if core.hash_value(a, seed: seed) == core.hash_value(b, seed: seed) { score += 8 }
    return score
}
func kervan_score(_ x: Kervan, _ y: Kervan) -> Int {
    var score = 0
    if x == y { score += 1 }
    if x.compare(y) == .less { score += 2 }
    let seed = core.HashSeed(low: 6, high: 7)
    if core.hash_value(x, seed: seed) == core.hash_value(y, seed: seed) { score += 4 }
    return score
}
func main() -> Int {
    let son = Kapija.istanbul66
    print("\(son)")
    let total = kapija_score(.istanbul66, .istanbul66, .istanbul0) * 1000 +
        kervan_score(.sarajevo(67), .sarajevo(67)) * 100 +
        kervan_score(.izmir(67, false), .izmir(67, true)) * 10 + kervan_score(.ohrid, .nis)
    return if total == 15522 { 67 } else { total % 256 }
}
)YUGO",
               {67, ".istanbul66\n"});
}
