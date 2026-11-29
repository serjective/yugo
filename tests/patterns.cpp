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

TEST_CASE("literal, range, tuple, string and nested patterns select arms in order", "[patterns]") {
    execute(R"(
import core
struct Kapija { let id: Int; deinit { print(self.id) } }
enum Inner { case number(Int); case empty }
enum Value { case number(Int); case pair(Inner, Int); case single(Int); case door(Kapija) }
func classify(_ n: Int) -> Int {
    switch n {
    case 0: return 100
    case 1...9: return 1
    case -5..<0: return 2
    case let other where other > 1000: return 3
    default: return 4
    }
}
func letter(_ c: Char) -> Int {
    switch c {
    case 'a'...'z': return 1
    case 'A', 'B': return 2
    default: return 0
    }
}
func sarajevo(_ p: (Int, Bool)) -> Int {
    switch p {
    case (0, _): return 10
    case (let n, true): return n
    case (_, false): return -1
    }
}
func word(_ s: StaticString) -> Int {
    switch s {
    case "sarajevo": return 7
    case "izmir": return 8
    default: return 0
    }
}
func nested(_ v: Value) -> Int {
    switch consume v {
    case .pair(.number(let a), let b): return a + b
    case .pair(.empty, _), .single(_): return 0
    case .number(let n) where n > 50: return n
    case .number(_): return -1
    case .door(let k): return k.id
    }
}
func main() -> Int {
    var total = classify(0) + classify(5) + classify(-3) + classify(5000) + classify(-100)
    total += letter('q') + letter('B') + letter('!')
    total += sarajevo((0, true)) + sarajevo((7, true)) + sarajevo((3, false))
    total += word("izmir") + word("belgrade")
    total += nested(.pair(.number(10), 20)) + nested(.number(60)) + nested(.number(3))
    total += nested(.single(4)) + nested(.door(Kapija(id: 9)))
    print(total)
    return total - 168
}
)",
            {67, "9\n235\n"});
}

TEST_CASE("borrowed matching, conditions and guard bind views and release in order",
          "[patterns][borrowing]") {
    execute(R"(
import core
struct Kapija { let id: Int; deinit { print(self.id) } }
enum Door { case open(Kapija); case shut(Int) }
func peek(_ d: borrowing Door) -> Int {
    switch borrow d {
    case .open(let k) where k.pointee.id > 5: return k.pointee.id
    case .open(_): return -1
    case .shut(let n): return n.pointee
    }
}
func bump(_ d: inout Door) {
    switch inout d {
    case .shut(let n): n.pointee += 7
    default: return
    }
}
func first(_ values: borrowing [Int; 3]) -> Int? {
    if values[0] > 0 { return .some(values[0]) }
    return .none
}
func istanbul(_ o: Int?, _ p: Int?) -> Int {
    guard let a = o, let b = p, a < b else { return -1 }
    return a + b
}
struct Counter { var n: Int }
func advance(_ c: inout Counter) -> Int? {
    if c.n >= 3 { return .none }
    c.n += 1
    return .some(c.n)
}
func main() -> Int {
    var total = 0
    let d = Door.open(Kapija(id: 8))
    total += peek(d)
    var s = Door.shut(60)
    bump(&s)
    total += peek(s)
    let values = [4, 5, 6]
    if let v = first(values), v > 3 { total += v } else { total -= 100 }
    if case .shut(let n) = borrow s { total += n.pointee }
    total += istanbul(.some(1), .some(2)) + istanbul(.none, .some(3))
    total += istanbul(.some(5), .some(4))
    var c = Counter(n: 0)
    while let k = advance(&c) { total += k }
    let maybe: Optional<Kapija> = .some(Kapija(id: 3))
    if let k = borrow maybe { total += k.pointee.id }
    if let k = consume maybe { total += k.id * 0 }
    print(total)
    return total - 89
}
)",
            {67, "3\n156\n8\n"});
}

TEST_CASE("consuming matches move payloads and drop unbound parts at arm exit",
          "[patterns][ownership]") {
    execute(R"(
struct Kapija { let id: Int; deinit { print(self.id) } }
enum Pair { case both(Kapija, Kapija); case one(Kapija); case count(Int) }
func take(_ p: Pair) -> Int {
    switch consume p {
    case .both(let first, _): print(100 + first.id); return first.id
    case .one(_): print(200); return 0
    case .count(let n) where n > 10: return n
    case .count(_): return 1
    }
}
func main() -> Int {
    var total = take(.both(Kapija(id: 1), Kapija(id: 2)))
    total += take(.one(Kapija(id: 3)))
    total += take(.count(65))
    return total + take(.count(0))
}
)",
            {67, "101\n2\n1\n200\n3\n"});
}

TEST_CASE("guard else blocks drop what earlier conditions created", "[patterns][ownership]") {
    execute(R"(
struct Kapija { let id: Int; deinit { print(self.id) } }
func open(_ id: Int) -> Optional<Kapija> {
    if id > 0 { return .some(Kapija(id: id)) }
    return .none
}
func mostar(_ a: Int, _ b: Int) -> Int {
    let outer = Kapija(id: 9)
    guard let first = open(a), let second = open(b) else { print(0); return 0 }
    print(first.id + second.id)
    return first.id + second.id
}
func main() -> Int {
    return mostar(5, 0) + mostar(30, 37)
}
)",
            {67, "5\n0\n9\n67\n37\n30\n9\n"});
}

TEST_CASE("bare constant names match like their literals", "[patterns]") {
    execute(R"(
const sinir = 67
const slovo: Char = 'K'
const da = true
func ohrid(_ n: Int) -> Int {
    const mali = 7
    switch n {
    case sinir: return 1
    case mali: return 2
    default: return 0
    }
}
func prespa(_ c: Char, _ b: Bool) -> Int {
    switch (c, b) {
    case (slovo, da): return 10
    case (slovo, false): return 20
    default: return 30
    }
}
// A Bool constant counts toward exhaustiveness.
func dojran(_ b: Bool) -> Int {
    switch b {
    case da: return 1
    case false: return 0
    }
}
const izbor = switch 7 { case sinir: 0 case 7: 1 default: 2 }
func main() -> Int {
    return ohrid(67) + ohrid(7) * 10 + ohrid(5) + prespa('K', true) + prespa('K', false) +
        prespa('x', true) + dojran(true) + izbor - 16
}
)",
            {67, ""});
    CHECK(errors("const sinir = 67\nfunc f(_ n: Int) -> Int { switch n { case 67: return 1; "
                 "case sinir: return 2; default: return 3 } }") ==
          std::vector<std::pair<std::string, std::string>>{{"E0223", "sinir"}});
    auto mismatch = errors("const veliki: u16 = 300\nfunc f(_ n: u8) -> Int { switch n { "
                           "case veliki: return 1; default: return 0 } }");
    REQUIRE_FALSE(mismatch.empty());
    CHECK(mismatch.front() == std::pair<std::string, std::string>{"E0223", "veliki"});
}

TEST_CASE("negative constants of narrow signed types match as patterns and in constants",
          "[patterns]") {
    execute(R"(
const kucuk: i8 = -100
const eksi: i8 = -1
const N: Int = switch eksi {
case -1: 100
default: 1
}
const M: Int = if case -1 = eksi { 7 } else { 0 }
const T: (i16, Bool) = (-7, true)
const P: Int = switch T {
case (-7, true): 10
default: 0
}
func sinif(_ v: i8) -> Int {
    switch v {
    case kucuk: return 1
    case eksi: return 2
    default: return 0
    }
}
func main() -> Int {
    let sizes: [Int; N] = [0; 100]
    return sizes[99] + N - 100 + M + P + sinif(-100) * 20 + sinif(-1) * 15
}
)",
            {67, ""});
}

TEST_CASE("pattern diagnostics use stable codes and precise ranges", "[patterns][diagnostics]") {
    const std::string prefix = "struct Kapija { let id: Int; deinit { print(self.id) } }\n"
                               "enum Door { case open(Kapija); case shut(Int); case gone }\n"
                               "enum Shape { case pair(Door, Bool); case none }\n";
    using Expected = std::vector<std::pair<std::string, std::string>>;
    CHECK(errors(prefix + "func f(_ n: u8) -> Int { switch n { case 0...100: return 1; "
                          "case 50: return 2; default: return 3 } }") == Expected{{"E0223", "50"}});
    CHECK(errors(prefix + "func f(_ n: u8) { switch n { case 0...100: return; "
                          "case 102...255: return } }") == Expected{{"E0223", "switch"}});
    CHECK(errors(prefix + "func f(_ d: Door) -> Int { switch consume d { "
                          "case .open(let k), .shut(let k): return 1; default: return 2 } }")
              .front()
              .first == "E0225");
    CHECK(errors(prefix + "func f(_ d: Door) -> Int { switch consume d { "
                          "case .open(let k) where k.id > 3: return 1; default: return 2 } }") ==
          Expected{{"E0225", "let k"}});
    CHECK(errors(prefix + "func f(_ x: Int?) -> Int { guard let v = x else { print(1) }; "
                          "return v }") == Expected{{"E0224", "{ print(1) }"}});
    CHECK(errors(prefix + "func f(_ d: Door) -> Int { if let v = consume d { return 1 }; "
                          "return 0 }") == Expected{{"E0223", "let v"}});
    CHECK(errors(prefix + "func f(_ d: Door) -> Int { if case .gone = d { return 1 }; "
                          "return 0 }") == Expected{{"E0220", "d"}});
    CHECK(errors(prefix + "func f(_ x: f64) { switch x { default: return } }").empty());
    CHECK(errors(prefix + "func f(_ d: Door) { switch consume d { case .open: return; "
                          "default: return } }") == Expected{{"E0223", ".open"}});
    auto c = compile(prefix + "func f(_ p: (Int, Int)) -> Int { switch p { "
                              "case (x, 1): return x; default: return 0 } }");
    REQUIRE_FALSE(c->ok());
    const auto& bare = c->diagnostics.all()[0];
    CHECK(bare.code == "E0223");
    REQUIRE(bare.fixes.size() == 1);
    CHECK(bare.fixes[0].replacement == "let ");
    CHECK(bare.fixes[0].machine_applicable);
    c = compile(prefix + "func f(_ s: Shape) -> Int { switch consume s { "
                         "case .pair(.open(_), true): return 1; case .none: return 2 } }");
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].message.find("missing cases: .pair(") != std::string::npos);
}

TEST_CASE("pattern matching agrees across borrow modes and profiles for valid programs",
          "[patterns][acceptance]") {
    execute(R"(
enum Token { case digit(Int); case letter(Char); case space; case other }
func classify(_ c: Char) -> Token {
    switch c {
    case '0'...'9': return .digit(Int(u32(c)) - 48)
    case 'a'...'z', 'A'...'Z': return .letter(c)
    case ' ', '\t': return .space
    default: return .other
    }
}
func main() -> Int {
    let text: [Char; 8] = ['b', 'e', 'o', ' ', '6', '7', '!', 'g']
    var digits = 0
    var letters = 0
    for i in 0..<8 {
        switch classify(text[i]) {
        case .digit(let d): digits = digits * 10 + d
        case .letter(_): letters += 1
        case .space, .other: continue
        }
    }
    return digits + letters - 4
}
)");
}

#include "borrow_harness.h"
TEST_CASE("borrowed pattern bindings are loans on the matched storage", "[patterns][borrowing]") {
    using test::BorrowCase;
    using E = test::BorrowExpectation;
    const std::string door = "enum Door { case open(Int); case shut }\n";
    const std::vector<BorrowCase> cases{
        {"payload view outlives no mutation", door + R"(func main() -> Int {
            var d = Door.open(60)
            var total = 0
            if case .open(let n) = borrow d { total = n.pointee + 7 }
            d = .shut
            return total })",
         E::ValidBoth, "", 67},
        {"mutation while a payload view is live", door + R"(func main() -> Int {
            var d = Door.open(60)
            switch borrow d {
            case .open(let n): d = .shut; return n.pointee
            case .shut: return 0
            } })",
         E::BorrowViolation, "E0211"},
        {"inout payload views are exclusive", door + R"(func main() -> Int {
            var d = Door.open(60)
            switch inout d {
            case .open(let n): n.pointee += 7; let copy = d; return n.pointee
            case .shut: return 0
            } })",
         E::BorrowViolation, "E0211"},
        {"inout payload updates the enum in place", door + R"(func main() -> Int {
            var d = Door.open(60)
            if case .open(let n) = inout d { n.pointee += 7 }
            switch d { case .open(let v): return v; case .shut: return 0 } })",
         E::ValidBoth, "", 67},
        {"guard views stay borrowed after the guard", door + R"(func main() -> Int {
            var d = Door.open(67)
            guard case .open(let n) = borrow d else { return 0 }
            d = .shut
            return n.pointee })",
         E::BorrowViolation, "E0211"},
    };
    for (const auto& test : cases) {
        test::check_borrow_case(test);
    }
}

TEST_CASE("the patterns example agrees in every profile and borrow mode",
          "[patterns][acceptance]") {
    std::string error;
    auto path =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" / "patterns.yugo";
    auto source = read_file(path, error);
    INFO(error);
    REQUIRE(source);
    execute(*source, {67, "5\natlantis\n49\n"});
}

TEST_CASE("struct patterns reorder fields and compose with tuples and loops", "[patterns]") {
    execute(R"(
import core
struct Tacka { var x: Int; let y: Int }
struct Kutija<T> { let vrednost: T; let drugo: Int = 0 }
func main() -> Int {
    let Kutija(vrednost: (nis, (_, mostar)), ...) = Kutija(vrednost: (30, (1, 37)))
    var tacka = Tacka(x: nis, y: mostar)
    switch inout tacka {
    case Tacka(y: let beograd, x: let istanbul): istanbul.pointee += beograd.pointee
    }
    let Tacka(y: _, x: rezultat) = tacka
    var ukupno = 0
    let gradovi = [Tacka(x: 30, y: 1), Tacka(x: 37, y: 2)]
    for let Tacka(x: grad, ...) in gradovi { ukupno += grad }
    if case Tacka(y: 37, x: 67) = tacka { return ukupno + rezultat - 67 }
    return 0
}
)");
}

TEST_CASE("struct patterns preserve destructors and declaration discard lifetimes",
          "[patterns][ownership]") {
    execute(R"(
struct Kapija { let broj: Int; deinit { print(self.broj) } }
struct Most { let prvi: Kapija; let drugi: Kapija }
func main() -> Int {
    {
        let (nis, (_, mostar)) = (Kapija(broj: 1), (Kapija(broj: 2), Kapija(broj: 3)))
        print(0)
    }
    {
        let Most(drugi: mostar, ...) = Most(prvi: Kapija(broj: 4), drugi: Kapija(broj: 5))
        print(mostar.broj)
    }
    let kapija = Kapija(broj: 67)
    switch consume kapija {
    case Kapija(broj: let nis): print(nis)
    }
    return 67
}
)",
            {67, "0\n3\n2\n1\n5\n4\n5\n67\n67\n"});
}

TEST_CASE("struct pattern errors protect fields and ownership", "[patterns][diagnostics]") {
    const std::vector<std::pair<std::string, std::string>> cases{
        {"struct Nis { let a: Int; let b: Int } func mostar(_ n: Nis) { let Nis(a: x) = n }",
         "E0279"},
        {"struct Nis { let a: Int } func mostar(_ n: Nis) { let Nis(a: x, a: y) = n }", "E0279"},
        {"struct Nis { let a: Int } func mostar(_ n: Nis) { let Nis(a: 67) = n }", "E0223"},
        {"enum Nis { case mostar(Int) } func kotor(_ n: Nis) { let .mostar(x) = n }", "E0223"},
        {"struct Nis { let a: Int } func mostar() { var n = Nis(a: 1); switch inout n { case "
         "Nis(a: let x): x.pointee = 67 } }",
         "E0206"},
        {"struct Kapija { deinit {} } struct Nis { let a: Kapija; deinit {} } func mostar(_ n: "
         "Nis) { let Nis(a: x) = consume n }",
         "E0285"},
    };
    for (const auto& [source, code] : cases) {
        INFO(source);
        auto diagnostics = errors(source);
        REQUIRE_FALSE(diagnostics.empty());
        CHECK(diagnostics.front().first == code);
    }
}

TEST_CASE("optional shorthand and guard self-shadowing preserve scopes", "[patterns]") {
    execute(R"(
func mostar(_ nis: Optional<Int>) -> Int {
    guard let nis else { return 0 }
    return nis
}
func main() -> Int {
    let nis: Optional<Int> = .some(30)
    var rezultat = mostar(nis)
    if var nis { nis += 7; rezultat += nis }
    var kotor: Optional<Int> = .some(1)
    while let kotor { rezultat += kotor; break }
    guard let nis = nis else { return 0 }
    return rezultat - 1
}
)");
    for (const auto& source : {"func nis() { let mostar: Optional<Int> = .some(67); guard let "
                               "mostar, let mostar = Optional<Int>.some(1) else { return } }",
                               "func nis() { let mostar = 67; guard let mostar = "
                               "Optional<Int>.some(1) else { return } }"}) {
        auto diagnostics = errors(source);
        REQUIRE_FALSE(diagnostics.empty());
        CHECK(diagnostics.front().first == "E0202");
    }
}

TEST_CASE("tuple assignments evaluate values first and destinations one at a time", "[patterns]") {
    execute(R"(
func broj(_ nis: Int) -> Int { print(nis); return nis }
struct Kapija { let broj: Int; deinit { print(self.broj) } }
func main() -> Int {
    var nis = 30
    var mostar = 37
    (nis, mostar) = (mostar, nis)
    var niz = [0, 0]
    (niz[broj(0)], niz[broj(1)]) = (broj(nis), broj(mostar))
    var sarajevo = 0
    (sarajevo, niz[sarajevo]) = (1, 67)
    let kotor = 1
    (niz[sarajevo], niz[kotor]) = (3, 67)
    var prva = Kapija(broj: 1)
    var druga = Kapija(broj: 2)
    (prva, druga) = (consume druga, consume prva)
    print(prva.broj)
    (_, (nis, mostar)) = (Kapija(broj: 3), (30, 37))
    print(4)
    return niz[1]
}
)",
            {67, "37\n30\n0\n1\n2\n3\n4\n1\n2\n"});
}

TEST_CASE("tuple assignment diagnostics separate shape overlap and invalid places",
          "[patterns][diagnostics]") {
    for (const auto& source :
         {"func nis() { var mostar = 1; (mostar, mostar) = (30, 37) }",
          "func nis() { var mostar = (1, 2); (mostar, mostar.0) = ((30, 37), 67) }",
          "func nis() { var mostar = 1; (mostar,) = (30, 37) }",
          "func nis() { var mostar = 1; (mostar,) += (67,) }"}) {
        auto diagnostics = errors(source);
        REQUIRE_FALSE(diagnostics.empty());
        CHECK(diagnostics.front().first == "E0288");
    }
    auto c = compile("func nis() { (1, 2) = (30, 37) }");
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all().front().code == "E0206");
    for (const auto& note : c->diagnostics.all().front().notes) {
        CHECK(note.find("'var'") == std::string::npos);
    }
}

TEST_CASE("tuple assignment supports collection keys swizzles and raw pointer destinations",
          "[patterns][subscripts][vectors]") {
    execute(R"(
import core
import simd
func main() -> Int {
    var mostar = core.buffer_from([0, 0])
    (mostar[0], mostar[1]) = (30, 37)
    var nis = core.hash_map<Int, Int>(capacity: 4)
    (nis[1], nis[2]) = (mostar[0], mostar[1])
    var kotor: simd.Vector<i32, 4> = [0, 0, 0, 0]
    (kotor.xy, kotor.zw) = ([30, 37], [1, 2])
    (kotor.x, kotor[1]) = (60, 7)
    var sarajevo = [0, 0]
    unsafe {
        let ankara: *mut Int = &sarajevo[0]
        (*ankara, ankara[1]) = (30, 37)
    }
    assert(nis[1] + nis[2] == 67)
    let simd.Vector(lanes: istanbul) = kotor
    assert(istanbul[0] + istanbul[1] == 67)
    return sarajevo[0] + sarajevo[1]
}
)");
    for (const auto* target : {"(nis.xy, nis.yz)", "(nis.x, nis[0])", "(nis, nis.xy)"}) {
        const auto value = std::string(target) == "(nis.xy, nis.yz)"  ? "([1, 2], [3, 4])"
                           : std::string(target) == "(nis.x, nis[0])" ? "(30, 37)"
                                                                      : "([1, 2, 3, 4], [30, 37])";
        auto diagnostics = errors("import simd\nfunc mostar() { var nis: simd.Vector<i32, 4> = "
                                  "[0, 0, 0, 0]; " +
                                  std::string(target) + " = " + value + " }");
        INFO(target);
        REQUIRE_FALSE(diagnostics.empty());
        CHECK(diagnostics.front().first == "E0288");
    }
}

TEST_CASE("struct products are exhaustive and preserve aliases and explicit generic types",
          "[patterns]") {
    execute(R"(
struct Kutija<T> { let vrednost: T; let oznaka: Bool }
typealias Nis = Kutija<Int>
enum Mostar<T> { case par(prvi: T, drugi: T); case kraj }
struct Grad { enum Kvart { case centar } }
func kotor(_ nis: borrowing Kutija<Bool>) -> Int {
    return switch borrow nis {
    case Kutija(oznaka: true, vrednost: true): 1
    case Kutija(vrednost: false, oznaka: _): 2
    case Kutija<Bool>(oznaka: false, ...): 3
    }
}
func main() -> Int {
    let Nis(oznaka: _, vrednost: nis) = Kutija(vrednost: 60, oznaka: false)
    let mostar = Mostar<Int>.par(prvi: nis, drugi: 7)
    switch Grad.Kvart.centar { case Grad.Kvart.centar: assert(true) }
    assert(kotor(Kutija(vrednost: true, oznaka: false)) == 3)
    if case Mostar<Int>.par(drugi: let kotor, prvi: let ankara) = mostar {
        return kotor + ankara
    }
    return 0
}
)");
    CHECK(errors("struct Nis<T> { let broj: T } func mostar(_ nis: Nis<Int>) { "
                 "let Nis<Bool>(broj: kotor) = nis }")
              .front()
              .first == "E0279");
}

TEST_CASE("guard self-shadowing retains owned and borrowed optional storage", "[patterns]") {
    execute(R"(
struct Kapija { let broj: Int; deinit { print(self.broj) } }
func mostar(_ nis: Optional<Kapija>) -> Int {
    guard let nis = consume nis else { return 0 }
    return nis.broj
}
func kotor(_ nis: borrowing Optional<Kapija>) -> Int {
    guard let nis = borrow nis else { return 0 }
    return nis.pointee.broj
}
func sarajevo() -> Int {
    let nis: Optional<Int> = .none
    guard let nis else {
        switch nis { case .none: return 67; case .some(_): return 0 }
    }
    return nis
}
func main() -> Int {
    var nis: Optional<Int> = .some(60)
    guard let nis = inout nis else { return 0 }
    *nis += 7
    let ankara = Optional.some(Kapija(broj: 7))
    assert(kotor(ankara) == 7)
    assert(mostar(.some(Kapija(broj: 30))) == 30)
    assert(sarajevo() == 67)
    return *nis
}
)",
            {67, "30\n7\n"});
}

TEST_CASE("pattern fixes are precise and survive both recovery policies",
          "[patterns][diagnostics][recovery]") {
    struct Case {
        std::string source, code, replacement;
        bool applicable;
    };
    const Case cases[] = {
        {"struct Nis { let prvi: Int; let drugi: Int } func mostar(_ nis: Nis) { "
         "let Nis(prvi: kotor,) = nis }",
         "E0279", ", ...", false},
        {"struct Nis { let prvi: Int; let drugi: Int } func mostar(_ nis: Nis) { "
         "let Nis(prvi: (kotor),) = nis }",
         "E0279", ", ...", false},
        {"enum Nis { case mostar(broj: Int) } func kotor() { let nis = Nis.mostar(67) }", "E0207",
         "broj: ", true},
    };
    for (const auto& test : cases) {
        for (auto recovery : {Recovery::Stop, Recovery::Continue}) {
            CompileOptions options;
            options.recovery = recovery;
            auto c = compile_for_host({{"nis.yugo", test.source}}, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            const auto& diagnostic = c->diagnostics.all().front();
            CHECK(diagnostic.code == test.code);
            REQUIRE(diagnostic.fixes.size() == 1);
            const auto& fix = diagnostic.fixes.front();
            CHECK(fix.replacement == test.replacement);
            CHECK(fix.machine_applicable == test.applicable);
            auto source = test.source;
            source.replace(fix.span.begin, fix.span.end - fix.span.begin, fix.replacement);
            auto corrected = compile_for_host({{"nis.yugo", source}}, options);
            INFO(corrected->diagnostics.render_text(corrected->sources));
            CHECK(corrected->ok());
            CHECK(c->diagnostics.render_json(c->sources).find(test.code) != std::string::npos);
        }
    }
    for (const auto* source :
         {"enum Nis { case mostar(prvi: Int, Int) }",
          "enum Nis { case mostar(prvi: Int, prvi: Int) }", "enum Nis { case mostar(_: Int) }",
          "enum Nis { case mostar(prvi: Int, drugi: Int) } func kotor(_ nis: Nis) { "
          "switch nis { case .mostar(prvi: let ankara, let sarajevo): return } }"}) {
        auto diagnostics = errors(source);
        INFO(source);
        REQUIRE_FALSE(diagnostics.empty());
        CHECK(diagnostics.front().first == "E0287");
    }
}

TEST_CASE("record destructuring enforces ancestor ownership and view lifetimes",
          "[patterns][borrowing][ownership]") {
    const auto prefix = std::string(R"(
struct Kapija { let broj: Int; deinit {} }
struct Mostar { let par: (Kapija, Int); deinit {} }
struct Nis { var broj: Int }
)");
    for (bool checking : {true, false}) {
        auto c = compile(prefix + "func kotor(_ mostar: Mostar) { "
                                  "let Mostar(par: (nis, _)) = consume mostar }",
                         checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all().front().code == "E0285");
        REQUIRE_FALSE(c->diagnostics.all().front().fixes.empty());
        CHECK(c->diagnostics.all().front().fixes.front().replacement == "borrow");
        CHECK_FALSE(c->diagnostics.all().front().fixes.front().machine_applicable);
    }
    execute(prefix + R"(
func kotor(_ nis: borrowing Nis) -> Ref<Int> from nis {
    let Nis(broj: mostar) = borrow nis
    return mostar
}
func main() -> Int {
    var nis = Nis(broj: 60)
    {
        let Nis(broj: mostar) = inout nis
        *mostar += 7
    }
    return kotor(nis).pointee
}
)");
    auto escaped = compile(prefix + R"(
func kotor(_ ankara: borrowing Int) -> Ref<Int> from ankara {
    let nis = Nis(broj: 67)
    let Nis(broj: mostar) = borrow nis
    return mostar
}
)");
    REQUIRE_FALSE(escaped->ok());
    CHECK(escaped->diagnostics.all().front().code == "E0218");
}

TEST_CASE("binding parentheses group patterns and singleton tuples require a comma", "[patterns]") {
    execute(R"(
func main() -> Int {
    let (nis) = 30
    let (mostar,) = (37,)
    return nis + mostar
}
)");
}
