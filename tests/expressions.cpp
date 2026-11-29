#include "borrow_harness.h"
#include "concurrency_support.h"
#include "yugo/format.h"
#include "yugo/ide.h"

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(const std::string& source) {
    auto c = compile_for_host({{"values.yugo", source}});
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
const std::string prelude = R"(struct Kapija { let id: Int; deinit { print(self.id) } }
enum Most { case otvoren(Kapija); case zatvoren; case broj(Int) }
func nadji(_ n: Int) -> Int? { if n > 0 { return .some(n) }; return .none }
func kapija(_ n: Int) -> Kapija? { if n > 0 { return .some(Kapija(id: n)) }; return .none }
func napravi(_ n: Int) -> Most { if n > 0 { return .otvoren(Kapija(id: n)) }; return .zatvoren }
func pratiti(_ n: Int) -> Int { print(n); return n }
)";
}

TEST_CASE("?? evaluates its fallback only for none", "[expressions][native]") {
    test::check_native_parity(prelude + R"(
func main() -> Int {
    let a = nadji(60) ?? pratiti(99)
    let b = nadji(0) ?? nadji(0) ?? pratiti(7)
    let c = nadji(0) ?? 1 + 2
    let equal = nadji(0) ?? 1 == 1
    let k = kapija(0) ?? Kapija(id: 5)
    let id = k.id
    if !equal || c != 3 { return 0 }
    return a + b + id - 5
})",
                              67, "7\n5\n");
}

TEST_CASE("if and switch values move, bind and release in order", "[expressions][native]") {
    test::check_native_parity(prelude + R"(
let granica: Int = if true { 60 } else { 0 }
func izaberi(_ n: Int) -> Int {
    let a = nadji(n) ?? nadji(n + 1) ?? 7
    let b = if let v = nadji(n) { v * 2 } else if n == 0 { 1 } else { 0 }
    var c = 0
    c = switch napravi(n) {
    case .otvoren(let k): k.id
    case .zatvoren: 3
    case .broj(let x) where x > 1: x
    case .broj(_): 0
    }
    return a + b + c
}
func rano(_ n: Int) -> Int {
    let v = if n > 5 { n } else { return 100 }
    return v
}
func petlja() -> Int {
    var total = 0
    for i in 0..<5 {
        let x = if i == 3 { continue } else if i == 4 { break } else { i }
        total += x
    }
    return total
}
func vrata(_ open: Bool) -> Kapija {
    // Noncopyable values move out of whichever branch runs; `if let` bindings end
    // right after the value is stored.
    let chosen = if open { Kapija(id: 20) } else { Kapija(id: 21) }
    let seen = if let k = kapija(30) { k.id } else { 0 }
    print(seen)
    return consume chosen
}
func pogled(_ n: Int) -> Int {
    return switch borrow napravi(n) {
    case .otvoren(let k): if k.pointee.id > 3 { k.pointee.id } else { 1 }
    default: 2
    }
}
func postavi(_ c: Bool) -> Int {
    var niz = [1, 2]
    niz[indeks(Kapija(id: 5))] = if c { 67 } else { return 0 }
    return niz[0]
}
func indeks(_ k: borrowing Kapija) -> Int { return 0 }
func main() -> Int {
    print(izaberi(2))
    print(izaberi(0))
    print(rano(1) + rano(6))
    print(petlja())
    let kept = vrata(false)
    print(kept.id)
    print(pogled(4) + pogled(0))
    print(postavi(false) + postavi(true))
    return granica + 7
})",
                              67, "2\n8\n5\n106\n3\n30\n30\n21\n4\n6\n5\n5\n67\n21\n");
}

TEST_CASE("if and switch values use the context's type", "[expressions]") {
    concurrency_test::execute(R"(import core
enum Signal { case low; case high }
func level(_ s: Signal) -> i8 {
    let narrow: i8 = if case .low = s { 1 } else { 66 }
    return narrow
}
func main() -> Int {
    let wanted: Int? = if level(.high) > 60 { .some(1) } else { .none }
    let s: Signal = if (wanted ?? 0) == 1 { .low } else { .high }
    let text = switch s { case .low: "nizak" case .high: "visok" }
    _ = if case "nizak" = text { 1 } else { 2 }
    return Int(level(.high)) + (wanted ?? 0)
}
)");
}

TEST_CASE("value forms are diagnosed at their branches", "[expressions][diagnostics]") {
    auto fn = [](const std::string& body) {
        return prelude + "func f(_ c: Bool, _ e: Most) -> Int {\n" + body + "\n}\n";
    };
    CHECK(errors(fn("let x = if c { 1 }\nreturn x")) == Codes{{"E0237", "if"}});
    CHECK(errors(fn("let x = if c { print(1); 2 } else { 3 }\nreturn x")) ==
          Codes{{"E0237", "{ print(1); 2 }"}});
    CHECK(errors(fn("let x = if c { let y = 1 } else { 3 }\nreturn x")) ==
          Codes{{"E0237", "let y = 1"}});
    CHECK(errors(fn("let x = if c { return 1 } else { return 2 }\nreturn x")) ==
          Codes{{"E0237", "if"}});
    CHECK(errors(fn("let x = if c { print(1) } else { print(2) }\nreturn 0")) ==
          Codes{{"E0237", "if"}});
    CHECK(errors(fn("let x = switch consume e { case .zatvoren: 1 }\nreturn x")) ==
          Codes{{"E0223", "switch"}});
    CHECK(errors(fn("return 5 ?? 3")) == Codes{{"E0236", "5"}});
    CHECK(errors(fn("return pratiti(if c { 1 } else { 2 })")).empty());
    CHECK(errors(fn("return 1 + switch consume e { default: 1 }")).empty());
    CHECK(errors(fn("return nadji(1) ?? true")) == Codes{{"E0236", "true"}});

    auto mismatch = compile_for_host({{"values.yugo", fn("let x = if c { 1 } else { true }\n"
                                                         "return x")}});
    REQUIRE_FALSE(mismatch->ok());
    const auto& d = mismatch->diagnostics.all()[0];
    CHECK(d.code == "E0203");
    CHECK(mismatch->sources.text(d.span) == "true");
    REQUIRE(d.labels.size() == 1);
    CHECK(mismatch->sources.text(d.labels[0].span) == "1");
    auto annotated = compile_for_host({{"values.yugo", fn("let x: Int = if c { true } else { 1 }"
                                                          "\nreturn x")}});
    REQUIRE_FALSE(annotated->ok());
    CHECK(annotated->diagnostics.all()[0].labels.empty());
}

TEST_CASE("a line that starts with a member continues the expression before it",
          "[expressions][native]") {
    test::check_native_parity(R"(
struct Jezero {
    let dubina: Int
    func dublje(_ za: Int) -> Jezero { return Jezero(dubina: self.dubina + za) }
}
enum Kapija { case otvorena; case zatvorena }
func ohrid() -> Jezero { return Jezero(dubina: 60) }
func main() -> Int {
    let prespa = ohrid()
        .dublje(5)
        // a comment inside the chain
        .dublje(1)
    let kapije: [Kapija; 2] = [.otvorena,
        .zatvorena]
    var broj = 0
    switch kapije[1] {
    case .otvorena:
        broj = 0
    case .zatvorena:
        broj = 1
    }
    return prespa
        .dublje(broj)
        .dubina
})",
                              67);
    CHECK(errors("func f() -> Int { let a = 67\n.depth\nreturn a }\n") ==
          Codes{{"E0201", "67\n.depth"}});
}

TEST_CASE("continuation lines keep their line and take a continuation indent",
          "[expressions][fmt]") {
    auto result = format::format_source(
        "chain.yugo", "struct J { let d: Int\nfunc more() -> J { return J(d: self.d + 1) } }\n"
                      "func f() -> Int {\nlet j = J(d: 66)\n.more()\n  // why\n          .more()\n"
                      "return j.d\n}\n");
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    CHECK(result->text == "struct J {\n"
                          "    let d: Int\n"
                          "    func more() -> J {\n"
                          "        return J(d: self.d + 1)\n"
                          "    }\n"
                          "}\n"
                          "func f() -> Int {\n"
                          "    let j = J(d: 66)\n"
                          "        .more()\n"
                          "        // why\n"
                          "        .more()\n"
                          "    return j.d\n"
                          "}\n");
}

TEST_CASE("value forms format and keep statement forms", "[expressions][fmt]") {
    auto result = format::format_source(
        "values.yugo", "func f(_ c: Bool) -> Int {\n  let x = if c {1} else {2}\n"
                       "  let y = nadji(x)??   0\n  if c { print(x) }\n  return y\n}\n"
                       "func nadji(_ n: Int) -> Int? { return .some(n) }\n");
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    CHECK(result->text == "func f(_ c: Bool) -> Int {\n"
                          "    let x = if c { 1 } else { 2 }\n"
                          "    let y = nadji(x) ?? 0\n"
                          "    if c {\n"
                          "        print(x)\n"
                          "    }\n"
                          "    return y\n"
                          "}\n"
                          "func nadji(_ n: Int) -> Int? {\n"
                          "    return .some(n)\n"
                          "}\n");
}

TEST_CASE("editors resolve bindings inside if and switch values", "[expressions]") {
    const std::string source = prelude +
                               "func f(_ n: Int) -> Int {\n"
                               "    let a = if let found = nadji(n) { found } else { 0 }\n"
                               "    let b = switch napravi(n) {\n"
                               "    case .otvoren(let gate): gate.id\n"
                               "    default: a\n"
                               "    }\n"
                               "    return b\n"
                               "}\n";
    ide::Snapshot snapshot(compile({{"/tmp/values.yugo", source}}));
    INFO(snapshot.compilation().diagnostics.render_text(snapshot.compilation().sources));
    REQUIRE(snapshot.compilation().ok());
    auto file = snapshot.compilation().source_modules.at(1).files.at(0);
    for (auto name : {std::string("found"), std::string("gate")}) {
        auto use = source.find(name, source.find(name) + 1);
        auto occurrence = snapshot.occurrence_at(file, static_cast<uint32_t>(use));
        REQUIRE(occurrence);
        CHECK(occurrence->symbol.kind == ide::SymbolKind::Local);
        CHECK(snapshot.references(occurrence->symbol).size() == 2);
    }
}

TEST_CASE("conditional values compose in ordinary expressions",
          "[expressions][expression-consistency][native]") {
    test::check_native_parity(prelude + R"(
func istanbul(_ nis: i8) -> Int { return Int(nis) }
func main() -> Int {
    let sarajevo = [if true { 60 } else { 0 }, switch 7 { case 7: 7 default: 0 }]
    var belgrade = (if true { sarajevo } else { [0, 0] })[if true { 0 } else { 1 }]
    belgrade += if true { if false { 0 } else { 7 } + 0 } else { 0 }
    let mostar = (if true { belgrade } else { 0 }, 0)
    if !(if true { true } else { false }) { return 0 }
    if false && if true { pratiti(99) == 99 } else { false } { return 0 }
    if true || switch pratiti(98) { default: false } { print(mostar.0) }
    let kotor: Int? = .some(67)
    print(kotor ?? if true { pratiti(97) } else { 0 })
    return istanbul(
        if mostar.0 == 67 { 67 } else { 0 }
    )
})",
                              67, "67\n67\n");
}

TEST_CASE("comparisons keep their operand types beside conditions and groups",
          "[expressions][expression-consistency][native]") {
    test::check_native_parity(R"(struct Saat { let saniye: Int; let nanosaniye: Int }
func gecersiz(_ s: Saat) -> Bool {
    if (s.saniye < 0) || (s.nanosaniye < 0) || (s.nanosaniye >= 1000000000) ||
        s.saniye > (9223372036854775807 - s.nanosaniye) / 1000000000 { return true }
    return false
}
func kopru<T>(_ deger: T) -> T { return consume deger }
func secim(_ bayrak: Bool, _ edirne: Int, _ konya: Int) -> Int {
    var toplam = 0
    if (if bayrak { edirne } else { konya }) > 0 { toplam += 1 }
    while (switch bayrak { case true: edirne case false: konya }) > toplam { toplam += 1 }
    let pozitif: Bool = (if bayrak { edirne } else { konya }) >= 67
    return if pozitif { toplam } else { 0 }
}
func main() -> Int {
    if gecersiz(Saat(saniye: 0, nanosaniye: 0)) || !gecersiz(Saat(saniye: -1, nanosaniye: 0)) {
        return 1
    }
    if !gecersiz(Saat(saniye: 9223372036854775807, nanosaniye: 1)) { return 2 }
    if kopru<Int>(67) < 0 { return 3 }
    return secim(true, 67, 0)
})",
                              67, "");
}

TEST_CASE("conditional operands clean up earlier arguments on exit",
          "[expressions][expression-consistency][native]") {
    test::check_native_parity(prelude + R"(
func sarajevo(_ kapija: Kapija, _ nis: Int) -> Int { print(nis); return nis }
func belgrade(_ nis: Bool) -> Int {
    return sarajevo(Kapija(id: 60), if nis { 7 } else { return 67 })
}
func main() -> Int {
    print(belgrade(false))
    print(belgrade(true))
    var mostar = 0
    kotor: for nis in 0..<3 {
        mostar += sarajevo(Kapija(id: nis), if nis == 0 { continue kotor }
                         else if nis == 2 { break kotor } else { 7 })
    }
    return mostar + 60
})",
                              67, "60\n67\n7\n60\n7\n0\n7\n1\n2\n");
}

TEST_CASE("conditional constants select values and bind patterns",
          "[expressions][expression-consistency][metaprogramming]") {
    concurrency_test::execute(R"(import core
struct Mostar { let nis: Int; let kotor: Int }
enum Sarajevo { case broj(Int); case kraj }
const func bursa(_ nis: Int) -> Int { return 67 / nis }
const belgrade = if false { bursa(0) } else { 67 }
const ankara = switch Sarajevo.broj(67) {
    case .broj(let nis) where nis < 0: bursa(0)
    case .broj(let nis): nis
    case .kraj: 0
}
const plovdiv: Int? = .some(60)
const izmir = if let nis = plovdiv, nis > 0 { nis + 7 } else { bursa(0) }
const kotor = switch Mostar(nis: 60, kotor: 7) {
    case Mostar(kotor: let sofia, nis: let tirana): sofia + tirana
}
func main() -> Int {
    assert(belgrade == 67 && ankara == 67 && izmir == 67 && kotor == 67)
    const sarajevo = switch -7 { case -10..<0: 67 default: 0 }
    return sarajevo
})");
}

TEST_CASE("conditional predicates forward structural facts",
          "[expressions][expression-consistency][metaprogramming]") {
    concurrency_test::execute(R"(
func nis<const N: Int>() -> Int where const if N > 0 { N < 100 } else { false } {
    return N
}
func belgrade<const M: Int>() -> Int
where const if M > 0 { M < 100 } else { false } { return nis<M>() }
func bursa<const N: Int>() -> Int
where const switch N { case 0: false case let mostar: mostar < 100 } { return N }
func izmir<const M: Int>() -> Int
where const switch M { case 0: false case let kotor: kotor < 100 } { return bursa<M>() }
func main() -> Int { return belgrade<60>() + izmir<7>() }
)");
}

TEST_CASE("conditional extents and associated constants specialize",
          "[expressions][expression-consistency][metaprogramming]") {
    concurrency_test::execute(R"(import core
protocol Belgrade { const width: Int }
struct Mostar<const N: Int>: Belgrade {
    const width: Int = if N > 0 { N } else { 1 }
}
func sarajevo<const N: Int>(_ nis: [Int; if N > 0 { N } else { 1 }]) -> Int {
    return nis[0]
}
func izmir<const M: Int>(_ kotor: [Int; if M > 0 { M } else { 1 }]) -> Int {
    return sarajevo<M>(kotor)
}
func ankara<const N: Int>() -> Int {
    const nis = if N > 0 { N } else { 1 }
    let kotor: [Int; nis] = [67; if N > 0 { N } else { 1 }]
    return izmir<N>(kotor) + nis - N
}
func main() -> Int {
    assert(Mostar<0>.width == 1 && Mostar<7>.width == 7)
    assert(sarajevo<0>([67]) == 67)
    return ankara<7>()
})");
}

TEST_CASE("conditional values preserve borrow dependencies and propagation",
          "[expressions][expression-consistency][native]") {
    test::check_native_parity(prelude + R"(
func nis(_ kotor: Int) -> Int? { return .some(kotor) }
func izmir(_ mostar: Bool) -> Int? {
    return .some((if mostar { nis(67) } else { .none })?)
}
func sarajevo(_ nis: Ref<Int>) -> Int { return nis.pointee }
func main() -> Int {
    let belgrade = 60
    let ankara = 7
    print(sarajevo(if true { borrow belgrade } else { borrow ankara }))
    return izmir(true) ?? 0
})",
                              67, "60\n");
    test::check_borrow_case({"conditional reference escapes its owner", R"(
func belgrade(_ nis: borrowing Int) -> Ref<Int> from nis {
    let mostar = 67
    return if true { borrow mostar } else { borrow nis }
})",
                             test::BorrowExpectation::BorrowViolation});
}

TEST_CASE("conditional expression diagnostics retain branch and constant boundaries",
          "[expressions][expression-consistency][diagnostics]") {
    for (const auto& source :
         {"func belgrade() -> Int { return 60 + (if true { 7 }) }",
          "func belgrade() -> Int { return 60 + (if true { 7 } else { false }) }",
          "func belgrade() -> Int { return 60 + (switch true { case true: 7 }) }",
          "func belgrade() { const nis = if true { 67 } else { return } }",
          "func belgrade() -> Int { return 67 }; const nis = if true { 67 } else { belgrade() }",
          "const nis = if true { 67 } else { missing }",
          "struct Belgrade { let nis: Int; deinit { print(67) } }; "
          "const mostar = if true { 67 } else { Belgrade(nis: 0).nis }",
          "func belgrade() -> Bool { return true }; const nis = true || "
          "if true { belgrade() } else { false }",
          "func belgrade() { (if true { 60 } else { 7 }) = 67 }",
          "func belgrade<const N: Int>() where const if N > 0 { true } else { missing } {}"}) {
        INFO(source);
        auto compilation = compile_for_host({{"belgrade.yugo", source}});
        REQUIRE_FALSE(compilation->ok());
        REQUIRE_FALSE(compilation->diagnostics.all().empty());
        for (const auto& diagnostic : compilation->diagnostics.all()) {
            CHECK(diagnostic.code != "E0000");
            CHECK(diagnostic.span.begin <= diagnostic.span.end);
        }
    }
}

TEST_CASE("nested conditional arguments format and expose pattern bindings",
          "[expressions][expression-consistency][fmt][ide]") {
    const std::string source = R"(func belgrade(_ nis: Int) -> Int { return nis }
func main() -> Int {
return belgrade(
switch 67 {
case let mostar: if mostar > 0 { mostar } else { 0 }
}
)
}
)";
    auto formatted = format::format_source("belgrade.yugo", source);
    INFO(formatted->diagnostics.render_text(formatted->sources));
    REQUIRE(formatted->ok());
    auto again = format::format_source("belgrade.yugo", formatted->text);
    REQUIRE(again->ok());
    CHECK(again->text == formatted->text);
    ide::Snapshot snapshot(compile({{"/tmp/belgrade.yugo", source}}));
    REQUIRE(snapshot.compilation().ok());
    auto file = snapshot.compilation().source_modules.at(1).files.at(0);
    auto occurrence = snapshot.occurrence_at(file, static_cast<uint32_t>(source.rfind("mostar")));
    REQUIRE(occurrence);
    CHECK(snapshot.references(occurrence->symbol).size() == 3);
}

TEST_CASE("conditional predicate identity includes every branch and pattern",
          "[expression-consistency][metaprogramming][diagnostics]") {
    for (const auto& nis : {std::string("if M > 0 { M < 99 } else { false }"),
                            std::string("if M > 0 { M < 100 } else { true }"),
                            std::string("if M >= 0 { M < 100 } else { false }")}) {
        auto source = "func belgrade<const N: Int>() where const if N > 0 { N < 100 } "
                      "else { false } {}\nfunc mostar<const M: Int>() where const " +
                      nis + " { belgrade<M>() }";
        auto compilation = compile_for_host({{"belgrade.yugo", source}});
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.render_json(compilation->sources).find("E0254") !=
              std::string::npos);
    }
    auto compilation = compile_for_host({{"belgrade.yugo", R"(
func belgrade<const N: Int>()
where const switch N { case 0: false case let nis where nis < 100: true default: false } {}
func mostar<const M: Int>()
where const switch M { case 1: false case let kotor where kotor < 100: true default: false } {
    belgrade<M>()
}
)"}});
    REQUIRE_FALSE(compilation->ok());
    CHECK(compilation->diagnostics.render_json(compilation->sources).find("E0254") !=
          std::string::npos);
}

TEST_CASE("conditional constant selection respects budgets and lazy branches",
          "[expression-consistency][metaprogramming]") {
    concurrency_test::execute(R"(
const func belgrade(_ nis: Int) -> Int { return 67 / nis }
func mostar<const N: Int>() -> Int
where const if true { true } else { belgrade(0) == N } { return 67 }
func sarajevo<const N: Int>() -> Int
where const switch 0 { case 0: true case let nis where N > 0: nis > 0 default: false } {
    return 67
}
func izmir<const N: Int>() -> Int
where const if false, N > 0 { false } else { true } { return 67 }
func kotor<const N: Int>() -> Int { return sarajevo<N>() + izmir<N>() - 67 }
const ankara = if true { 67 } else { belgrade(0) }
func main() -> Int { return mostar<67>() + kotor<7>() + ankara - 134 }
)");
    CompileOptions options;
    options.metaprogramming_limits.evaluation_steps = 1;
    auto compilation =
        compile_for_host({{"belgrade.yugo", "const nis = if true { 67 } else { 0 }"}}, options);
    REQUIRE_FALSE(compilation->ok());
    CHECK(compilation->diagnostics.render_text(compilation->sources).find("limit") !=
          std::string::npos);
}

TEST_CASE("conditional operands compose with await and yield",
          "[expression-consistency][async][generators]") {
    concurrency_test::execute(R"(import core
import task
async func bursa(_ nis: Int) -> Int { return nis }
async func izmir() -> Int { return await if true { bursa(67) } else { bursa(0) } }
func sarajevo() -> yields Int { yield if true { 67 } else { 0 } }
func main() -> Int {
    var mostar = sarajevo()
    assert((mostar.next() ?? 0) == 67)
    return task.block_on(izmir())
})");
}

TEST_CASE("conditional moves and aggregate exits retain path cleanup",
          "[expressions][expression-consistency][native]") {
    test::check_native_parity(prelude + R"(
func mostar(_ nis: Kapija) -> Int { return nis.id }
func belgrade(_ ankara: Bool) -> Int {
    let nis = Kapija(id: 60)
    let kotor = Kapija(id: 7)
    return mostar(if ankara { consume nis } else { consume kotor })
}
func sarajevo(_ ankara: Bool) -> Int {
    let nis = (Kapija(id: 67), if ankara { 7 } else { return 67 })
    return nis.1
}
func main() -> Int {
    print(belgrade(true))
    print(belgrade(false))
    print(sarajevo(false))
    return sarajevo(true) + 60
})",
                              67, "60\n7\n60\n7\n60\n7\n67\n67\n67\n");
}

TEST_CASE("interpolation captures conditional values in evaluation order",
          "[expressions][expression-consistency][native]") {
    concurrency_test::execute(prelude + R"yugo(import core
func main() -> Int {
    _ = "Belgrade \(pratiti(60)) \(if true { pratiti(7) } else { pratiti(99) })"
    _ = "Mostar \(switch 67 { case let nis: nis })"
    return 67
})yugo",
                              {67, "60\n7\n"});
}
