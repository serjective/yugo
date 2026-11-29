#include "closure_support.h"
#include "yugo/format.h"

using namespace yugo;
using namespace closure_test;

namespace {
const Diagnostic& first_error(const Compilation& c) {
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE_FALSE(c.ok());
    REQUIRE_FALSE(c.diagnostics.all().empty());
    return c.diagnostics.all()[0];
}
void expect_first(const std::string& source, const std::string& code,
                  const std::string& message = "") {
    for (bool checking : {false, true}) {
        INFO(source);
        auto c = closure_compile(source, checking);
        const auto& diagnostic = first_error(*c);
        CHECK(diagnostic.code == code);
        CHECK(diagnostic.span.file.value != 0);
        if (!message.empty()) {
            CHECK(diagnostic.message == message);
        }
        for (const auto& other : c->diagnostics.all()) {
            CHECK(other.code != "E0901");
        }
    }
}
std::string formatted(const std::string& source) {
    auto result = format::format_source("ergonomics.yugo", source);
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    return result->text;
}
}

TEST_CASE("shorthand captures copy, mutate, borrow and move their bindings",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
func main() -> Int {
    let beograd = 60
    var sarajevo = 0
    let mostar = Kapija(broj: 7)
    let dodaj = { [beograd] (n: Int) -> Int in return beograd + n }
    var brojac = { [var beograd] mutating () -> Int in beograd += 1; return beograd }
    var upisi = { [inout sarajevo] mutating () -> Void in sarajevo.pointee = 67 }
    let citaj = { [borrow beograd] () -> Int in return beograd.pointee }
    let uzmi = { [consume mostar] consuming () -> Int in return mostar.broj }
    upisi()
    assert(brojac() == 61)
    assert(brojac() == 62)
    assert(beograd == 60)
    assert(citaj() == 60)
    return dodaj(7) - 67 + sarajevo + (consume uzmi)() - 7
}
)",
                   "7\n");
}

TEST_CASE("a bare capture names a binding first, then an effect",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
effect Sat {
    func vrijeme() -> Int
}
struct FiksniSat: Sat {
    let tik: Int
    func vrijeme() -> Int { return self.tik }
}
func izmir() -> Int uses Sat {
    let f = { [Sat] () -> Int in return Sat.vrijeme() }
    let Sat = 7
    let g = { [Sat] () -> Int in return Sat }
    return f() + g()
}
func main() -> Int {
    provide Sat = FiksniSat(tik: 60) {
        return izmir()
    }
}
)");
}

TEST_CASE("shorthand capture diagnostics name what the capture would read",
          "[closures][closure-ergonomics][diagnostics]") {
    expect_first("func main() { let f = { [bursa] () -> Int in return 0 } }", "E0701",
                 "'bursa' names no binding or effect in scope");
    expect_first("protocol Konya {}\nfunc main() { let f = { [Konya] () -> Int in return 0 } }",
                 "E0701", "'Konya' is a protocol, not an effect");
    expect_first("func main() { let n = 67; let f = { [n, n] () -> Int in return n } }", "E0261");
    expect_first("func main() { let n = 67; let f = { [var borrow n] () -> Int in return 0 } }",
                 "E0261", "scoped capture descriptors cannot be replaced; omit 'var'");
    expect_first("struct R { deinit {} }\nfunc main() { let r = R(); let f = { [r] () -> Int in "
                 "return 0 } }",
                 "E0220");
    expect_first("func main() { let n = 60; let f = { [n] () -> Int in n += 7; return n } }",
                 "E0206");
    expect_first("struct P { let x: Int }\nfunc main() { let p = P(x: 67); let f = { [borrow "
                 "p.x] () -> Int in return 0 } }",
                 "E0101");
}

TEST_CASE("a missing capture offers the capture to add",
          "[closures][closure-ergonomics][diagnostics]") {
    struct Expected {
        const char* source;
        std::vector<std::string> replacements;
        bool applicable;
    };
    const Expected cases[] = {
        {"func main() { let ankara = 67; let f = { [] () -> Int in return ankara } }",
         {"ankara"},
         true},
        {"func main() { let ankara = 67; let k = 7\n let f = { [k] () -> Int in return ankara + k "
         "} }",
         {"ankara, "},
         true},
        {"func main() { var ankara = 67; let f = { [] () -> Int in return ankara } }",
         {"ankara", "borrow ankara", "inout ankara"},
         false},
        {"struct R { let n: Int; deinit {} }\nfunc main() { let ankara = R(n: 67); let f = { [] "
         "() -> Int in return ankara.n } }",
         {"consume ankara", "borrow ankara"},
         false},
    };
    for (const auto& expected : cases) {
        INFO(expected.source);
        auto c = closure_compile(expected.source);
        const auto& diagnostic = first_error(*c);
        CHECK(diagnostic.code == "E0261");
        REQUIRE(diagnostic.fixes.size() == expected.replacements.size());
        auto open = std::string(expected.source).find("{ [") + 3;
        for (size_t i = 0; i < expected.replacements.size(); ++i) {
            const auto& fix = diagnostic.fixes[i];
            CHECK(fix.replacement == expected.replacements[i]);
            CHECK(fix.machine_applicable == expected.applicable);
            CHECK(fix.group == i);
            CHECK(fix.span.begin == open);
            CHECK(fix.span.end == open);
        }
        auto json = c->diagnostics.render_json(c->sources);
        CHECK(json.find(expected.applicable ? "\"machine-applicable\"" : "\"suggested\"") !=
              std::string::npos);
    }
}

TEST_CASE("an unused shorthand capture warns without renaming it",
          "[closures][closure-ergonomics][warnings]") {
    auto c = closure_compile("func main() -> Int {\n    let edirne = 67\n    let f = { [edirne] () "
                             "-> Int in return 67 }\n    return f()\n}\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    std::vector<const Diagnostic*> unused;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.code == "W0002") {
            unused.push_back(&diagnostic);
        }
    }
    REQUIRE(unused.size() == 1);
    CHECK(unused[0]->message == "unused capture 'edirne'");
    CHECK(unused[0]->fixes.empty());
    CHECK(unused[0]->notes == std::vector<std::string>{"remove the capture"});
}

TEST_CASE("malformed shorthand captures recover with located parse errors",
          "[closures][closure-ergonomics][recovery]") {
    for (const char* source : {"func main() { let f = { [borrow] () -> Int in return 0 } }",
                               "func main() { let n = 1; let f = { [n () -> Int in return 0 } }",
                               "func main() { let f = { [var] () -> Int in return 0 } }",
                               "func main() { let f = { [consume 67] () -> Int in return 0 } }"}) {
        INFO(source);
        auto c = closure_compile(source);
        const auto& diagnostic = first_error(*c);
        CHECK(diagnostic.code == "E0101");
        CHECK(diagnostic.span.file.value != 0);
    }
}

TEST_CASE("the formatter keeps shorthand captures", "[closures][closure-ergonomics][fmt]") {
    const std::string source =
        "func main() {\n    let f = { [ n , var m,borrow k ] () -> Int in return n }\n}\n";
    auto once = formatted(source);
    CHECK(once == "func main() {\n    let f = { [n, var m, borrow k] () -> Int in return n }\n}\n");
    CHECK(formatted(once) == once);
}

TEST_CASE("closure literals pass inout as statement temporaries",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
import core
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
func main() -> Int {
    var visine = [7, 60, 67, 1]
    core.sort(core.write_span(&visine), { [] (a: borrowing Int, b: borrowing Int) -> Bool in
        return a > b
    })
    assert(visine[0] == 67)
    var poredjenja = 0
    core.sort(core.write_span(&visine), { [p = inout poredjenja] mutating (a: borrowing Int,
                                                                          b: borrowing Int) -> Bool in
        p.pointee += 1
        return a < b
    })
    assert(poredjenja > 0)
    let nadjen = core.binary_search(core.read_span(visine), 60, { [_r = Kapija(broj: 5)] (a: borrowing Int,
                                                                                        b: borrowing Int) -> Bool in
        return a < b
    })
    print(6)
    let brojevi = core.buffer_from([1, 7, 60])
    let veliki = core.find(brojevi, { [] (x: borrowing Int) -> Bool in return x > 7 })
    return visine[3] + (nadjen ?? 0) - 2 + (veliki ?? borrow brojevi[0]).pointee - 60
}
)",
                   "5\n6\n");
}

TEST_CASE("a closure literal passed inout takes no '&'",
          "[closures][closure-ergonomics][diagnostics]") {
    const std::string source = "import core\nfunc main() {\n    var a = [2, 1]\n    "
                               "core.sort(core.write_span(&a), &{ [] (x: borrowing Int, y: "
                               "borrowing Int) -> Bool in return x < y })\n}\n";
    for (bool checking : {false, true}) {
        auto c = closure_compile(source, checking);
        const auto& diagnostic = first_error(*c);
        CHECK(diagnostic.code == "E0216");
        REQUIRE(diagnostic.fixes.size() == 1);
        auto ampersand = source.find("&{");
        CHECK(diagnostic.fixes[0].span.begin == ampersand);
        CHECK(diagnostic.fixes[0].span.end == ampersand + 1);
        CHECK(diagnostic.fixes[0].replacement.empty());
        CHECK(diagnostic.fixes[0].machine_applicable);
    }
    expect_first("func bump(_ n: inout Int) { n += 1 }\nfunc main() { bump({ [] () -> Int in "
                 "return 67 }) }",
                 "E0203");
}

TEST_CASE("a closure body of one expression returns it", "[closures][closure-ergonomics]") {
    closure_result(R"(
import core
func uvecaj<T: core.Add & Copyable>(_ x: T, _ f: (T) -> T) -> T { return f(x) }
func main() -> Int {
    let dodaj = { [] (n: Int) -> Int in n + 7 }
    var visine = [7, 60, 67, 1]
    core.sort(core.write_span(&visine), { [] (a: borrowing Int, b: borrowing Int) -> Bool in a < b })
    let vece = { [] (a: Int, b: Int) -> Bool in a > b }
    let duplo: (Int) -> Int = { [] (n: Int) -> Int in n + n }
    assert(vece(visine[3], visine[0]))
    assert(uvecaj(30, duplo) == 60)
    let ime = { [] () -> StaticString in "Mostar" }
    assert(ime() == "Mostar")
    return dodaj(visine[2])
}
)");
}

TEST_CASE("a closure returning () may end or return without a value",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
func main() -> Int {
    var zbir = 0
    var dodaj = { [inout zbir] mutating (n: Int) -> () in
        if n < 0 {
            return
        }
        zbir.pointee += n
    }
    let stampaj = { [] (n: Int) -> () in print(n) }
    let jedinica = { [] () -> () in () }
    let prazno: () = dodaj(60)
    dodaj(-1)
    dodaj(7)
    stampaj(67)
    let jos: () = jedinica()
    _ = prazno
    _ = jos
    return zbir
}
)",
                   "67\n");
}

TEST_CASE("implicit returns keep traps, mismatches and other statements",
          "[closures][closure-ergonomics][diagnostics]") {
    closure_result(R"(
import builtin
func main() -> Int {
    let zamka = { [] (n: Int) -> Int in builtin.trap("unreachable") }
    let biraj = { [] (n: Int) -> Int in return n }
    return biraj(67) + 0 * 0
}
)");
    expect_first("func main() { let f = { [] () -> Int in true } }", "E0203");
    expect_first("func main() { let f = { [] () -> Int in print(1) } }", "E0203");
    expect_first("func main() { let f = { [] () -> Int in _ = 67 } }", "E0208");
    expect_first("func main() { let f = { [] () -> Int in let n = 67; n } }", "E0208");
    expect_first("func f() -> Int { 67 }\nfunc main() {}", "E0208");
    expect_first("func f() -> () { print(67) }\nfunc main() {}", "E0208");
}

TEST_CASE("a function type supplies an incomplete closure header",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
effect Sat {
    func vrijeme() -> Int
}
struct FiksniSat: Sat {
    let tik: Int
    func vrijeme() -> Int { return self.tik }
}
struct Kutija { let f: (Int) -> Int }
func uvecaj(_ x: Int, _ f: (Int) -> Int) -> Int { return f(x) }
func napravi() -> (Int) -> Int { return { [] n in n * 2 } }
func izmir() -> Int uses Sat {
    let p: (Int) -> Int uses Sat = { [] n in n + Sat.vrijeme() }
    return p(7)
}
func main() -> Int {
    let a: (Int) -> Int = { [] n in n + 7 }
    var b: (Int) -> Int = { [] (n: Int) -> Int in n }
    b = { [] n in n - 1 }
    let k = Kutija(f: { [] n in n + 1 })
    let c = uvecaj(60, { [] n in n + 7 })
    let d: (borrowing Int, Int) -> Bool = { [] (x, y) in x < y }
    let e: () -> Int = { [] in 67 }
    let g: (Int) -> Int = { [] (n: Int) in n }
    let u: unsafe (Int) -> Int = { [] n in n }
    assert(a(60) == 67 && b(68) == 67 && k.f(66) == 67 && c == 67 && napravi()(30) == 60)
    assert(d(1, 2) && g(67) == 67)
    unsafe { assert(u(67) == 67) }
    provide Sat = FiksniSat(tik: 60) {
        assert(izmir() == 67)
    }
    return e()
}
)");
}

TEST_CASE("closure headers read marker words as names only where a name must be",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
func main() -> Int {
    let f: (Int) -> Int = { [] consuming in consuming + 7 }
    let g: (Int, Int) -> Int = { [] safe, b in safe + b }
    let h: (Int) -> Int = { [] safe x in x }
    let i: (Int) -> Int = { [] _ in 67 }
    let j: (Int, Int) -> Int = { [] (a, b) in a - b }
    return f(g(30, 30)) + h(0) + i(1) - 67 + j(1, 1)
}
)");
}

TEST_CASE("an incomplete closure header without a context names what is missing",
          "[closures][closure-ergonomics][diagnostics]") {
    expect_first("func main() { let f = { [] n in n } }", "E0268",
                 "the type of closure parameter 'n' cannot be inferred here");
    expect_first("func main() { let f: (Int) -> Int = { [] a, b in a } }", "E0262",
                 "this closure takes 2 parameters, but the expected signature has 1");
    expect_first("func main() { let f: (Int) -> Int = { [] (n: Bool) in 1 } }", "E0203");
    expect_first("func main() { let f: (Int) -> Int = { [k = 1] n in n + k } }", "E0262");
    expect_first("func main() { let f = { [] a -> Int in a } }", "E0101");
    auto c = closure_compile("func main() { let f = { [] (pazar, n: Int) -> Int in n } }");
    const auto& diagnostic = first_error(*c);
    CHECK(diagnostic.code == "E0268");
    CHECK(c->sources.text(diagnostic.span) == "pazar");
}

TEST_CASE("a callable bound supplies an incomplete closure header",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
import core
effect Sat {
    func vrijeme() -> Int
}
struct FiksniSat: Sat {
    let tik: Int
    func vrijeme() -> Int { return self.tik }
}
func izvrsi<F: Call<(Int) -> Int uses Sat>>(_ f: borrowing F) -> Int uses Sat { return f(7) }
func pogledaj<F: Call<(n: borrowing Int) -> Ref<Int> from n>>(_ f: borrowing F, _ x: borrowing Int) -> Int {
    return f(x).pointee
}
func uvecaj<T: Copyable>(_ f: (T) -> T, _ x: T) -> T { return f(x) }
func main() -> Int {
    var visine = [7, 60, 67, 1]
    core.sort(core.write_span(&visine), { [] a, b in a < b })
    var poredjenja = 0
    core.sort(core.write_span(&visine), { [inout poredjenja] a, b in
        poredjenja.pointee += 1
        return a > b
    })
    core.sort(core.write_span(&visine), { [] mutating (a, b) in a < b })
    let brojevi = core.buffer_from([1, 7, 60])
    let veliki = core.find(brojevi, { [] x in x > 7 })
    let zbir = core.fold(brojevi, 0, { [] ukupno, x in ukupno += x })
    guard let duplo = core.try_map(brojevi, allocator: core.system_allocator(), { [] (x) -> Int in x * 2 }) else {
        return 0
    }
    let indeks = core.binary_search(core.read_span(visine), 60, { [] a, b in a < b })
    var red = core.priority_queue<Int, _>(capacity: 4, before: { [] a, b in a > b })
    red.push(7)
    red.push(67)
    var sat = 0
    provide Sat = FiksniSat(tik: 60) {
        sat = izvrsi({ [] n in n + Sat.vrijeme() })
    }
    let x = 67
    assert(poredjenja > 0 && visine[0] == 1 && (veliki ?? borrow brojevi[0]).pointee == 60)
    assert(zbir == 68 && duplo[2] == 120 && indeks == .some(2))
    assert(sat == 67 && pogledaj({ [] n in borrow n }, x) == 67)
    assert(uvecaj({ [] (n: Int) -> Int in n + 7 }, 60) == 67)
    return red.pop() ?? 0
}
)");
}

TEST_CASE("a callable bound decides the mode and must determine the parameters",
          "[closures][closure-ergonomics][diagnostics]") {
    expect_first("import core\nfunc main() { var a = [2, 1]\n core.sort(core.write_span(&a), { [] "
                 "consuming a, b in a < b }) }",
                 "E0262");
    auto c = closure_compile("func primeni<T, F: Call<(T) -> Int>>(_ f: F) -> Int { return 0 }\n"
                             "func main() { _ = primeni({ [] sirok in 67 }) }");
    const auto& diagnostic = first_error(*c);
    CHECK(diagnostic.code == "E0269");
    CHECK(diagnostic.message == "the type of closure parameter 'sirok' depends on 'T', which the "
                                "other arguments do not determine");
    CHECK(c->sources.text(diagnostic.span) == "sirok");
    REQUIRE(diagnostic.labels.size() == 1);
    CHECK(c->sources.text(diagnostic.labels[0].span) == "T");
    expect_first("func primeni<F: Call<(Int) -> Int>>(_ f: F) -> Int { return 0 }\n"
                 "func main() { _ = primeni({ [] a, b in 67 }) }",
                 "E0262");
}

TEST_CASE("a trailing closure supplies the last parameter", "[closures][closure-ergonomics]") {
    closure_result(R"(
import core
struct Kutija<F: Call<() -> Int>> {
    let n: Int
    let f: F
}
struct Brojac {
    let pocetak: Int
    func primeni(_ f: (Int) -> Int) -> Int { return f(self.pocetak) }
}
func primeni(_ x: Int, uz f: (Int) -> Int) -> Int { return f(x) }
func ponovi(_ puta: Int = 1, _ f: (Int) -> Int) -> Int {
    var n = 0
    for _ in 0..<puta { n = f(n) }
    return n
}
func pozovi<T>(_ f: () -> T) -> T { return f() }
func main() -> Int {
    var visine = [7, 60, 67, 1]
    core.sort(core.write_span(&visine)) { [] a, b in a < b }
    let a = primeni(60) { [] n in n + 7 }
    let b = ponovi { [] n in n + 1 }
    let c = ponovi(3) { [] n in n + 2 }
    let k = Kutija(n: 7) { [] in 60 }
    let brojac = Brojac(pocetak: 60)
    let d = brojac.primeni { [] n in n + 7 }
    let e = pozovi<Int> { [] in 67 }
    if (ponovi(1) { [] n in n + 1 }) == 1 {
        assert(a == 67 && b == 1 && c == 6 && k.f() + k.n == 67 && d == 67 && e == 67)
    }
    let brojevi = core.buffer_from([1, 67])
    let veliki = core.find(brojevi) { [] x in x > 7 }
    if let v = veliki {
        assert(v.pointee == 67)
    }
    return visine[3]
}
)");
}

TEST_CASE("trailing closures where a block follows are diagnosed with a fix",
          "[closures][closure-ergonomics][diagnostics]") {
    const std::string prelude =
        "func ponovi(_ puta: Int, _ f: (Int) -> Int) -> Int { return f(puta) }\n";
    struct Expected {
        std::string body;
        std::string fixed;
    };
    const Expected cases[] = {
        {"func main() { if ponovi(1) { [] n in n } == 1 { print(1) } }",
         "func main() { if (ponovi(1) { [] n in n }) == 1 { print(1) } }"},
        {"func main() { while ponovi(1) { [] n in n } == 0 { print(1) } }",
         "func main() { while (ponovi(1) { [] n in n }) == 0 { print(1) } }"},
        {"func main() -> Int { guard ponovi(1) { [] n in n } == 1 else { return 0 }; return 1 }",
         "func main() -> Int { guard (ponovi(1) { [] n in n }) == 1 else { return 0 }; return 1 }"},
        {"func main() { switch ponovi(1) { [] n in n } { default: print(1) } }",
         "func main() { switch (ponovi(1) { [] n in n }) { default: print(1) } }"},
        {"func main() { for i in 0..<ponovi(1) { [] n in n } { print(i) } }",
         "func main() { for i in 0..<(ponovi(1) { [] n in n }) { print(i) } }"},
    };
    for (const auto& expected : cases) {
        auto source = prelude + expected.body;
        INFO(source);
        auto c = closure_compile(source);
        const auto& diagnostic = first_error(*c);
        CHECK(diagnostic.code == "E0112");
        REQUIRE(diagnostic.fixes.size() == 2);
        auto fixed = source;
        for (auto it = diagnostic.fixes.rbegin(); it != diagnostic.fixes.rend(); ++it) {
            CHECK(it->machine_applicable);
            CHECK(it->group == 0);
            fixed.replace(it->span.begin, it->span.end - it->span.begin, it->replacement);
        }
        CHECK(fixed == prelude + expected.fixed);
        auto repaired = closure_compile(fixed);
        INFO(repaired->diagnostics.render_text(repaired->sources));
        CHECK(repaired->ok());
    }
    expect_first(prelude + "func main() { _ = ponovi(1) { [] n in n } { [] n in n } }", "E0112",
                 "a call takes one trailing closure; pass this one inside the parentheses");
    auto c = closure_compile(prelude + "func main() { let k = ponovi(1)\n    { [] n in n }\n}\n");
    const auto& diagnostic = first_error(*c);
    CHECK(diagnostic.code == "E0112");
    REQUIRE(diagnostic.fixes.size() == 1);
    CHECK(diagnostic.fixes[0].replacement == " ");
    auto block =
        closure_compile("func ok(_ x: Int) -> Bool { return x == 67 }\nfunc main() -> Int {\n"
                        "    let a = [67]\n    if ok(a[0]) { [1][0] }\n    return a[0]\n}\n");
    INFO(block->diagnostics.render_text(block->sources));
    CHECK(block->ok());
}

TEST_CASE("the formatter keeps closure headers and trailing closures",
          "[closures][closure-ergonomics][fmt]") {
    const std::string source = "func main() {\n    core.sort( span ){[] a,b in a < b}\n    let f: "
                               "(Int) -> Int = { [ ] ( n ) in n }\n    ponovi(1) { [] n in\n "
                               "       n + 1\n    }\n}\n";
    auto once = formatted(source);
    CHECK(once ==
          "func main() {\n    core.sort(span) { [] a, b in a < b }\n    let f: (Int) -> Int "
          "= { [] (n) in n }\n    ponovi(1) { [] n in n + 1 }\n}\n");
    CHECK(formatted(once) == once);
}

TEST_CASE("a closure's result comes from its body when nothing else gives it",
          "[closures][closure-ergonomics]") {
    closure_result(R"(
import core
import sync
func dobij<R, F: CallOnce<() -> R>>(_ f: F) -> R { return (consume f)() }
func main() -> Int {
    let dodaj = { [] (n: Int) in n + 7 }
    let ime = { [] () in "Mostar" }
    let znak = { [] (n: Int) in
        if n < 0 {
            return -1
        }
        return 1
    }
    let nista = { [] (n: Int) in print(n) }
    let jedinica: () = nista(67)
    _ = jedinica
    let zbir = sync.lock(0)
    zbir.with { [] ukupno in ukupno += 60 }
    let x = zbir.with { [] ukupno in ukupno + 7 }
    let ugnjezden = dobij { [] in dobij { [] in 30 } * 2 }
    // A condition does not take a trailing closure (E0112): the call is parenthesized.
    guard let duplo = (core.try_map(core.buffer_from([1, 2]), allocator: core.system_allocator()) { [] x in x * 30 }) else {
        return 0
    }
    assert(ime() == "Mostar" && znak(-5) == -1 && znak(5) == 1 && ugnjezden == 60)
    assert(duplo[1] == 60)
    return dodaj(x) - 7
}
)",
                   "67\n");
}

TEST_CASE("an inferred result reports what it cannot decide",
          "[closures][closure-ergonomics][diagnostics]") {
    expect_first("func main() { let f = { [] (n: Int) in if n > 0 { return 1 }; return true } }",
                 "E0203");
    expect_first("func main() { let f = { [] (n: Int) in if n > 0 { return 1 } } }", "E0208");
    expect_first(
        "func ok() -> Int? { return .some(1) }\nfunc main() { let f = { [] () in let v = ok()?; "
        "return v } }",
        "E0269");
    expect_first("func main() { let n = 67; let f = { [borrow n] () in n } }", "E0269");
    auto c = closure_compile("func dobij<R, F: CallOnce<() -> R>>(_ f: F) -> R { return (consume "
                             "f)() }\nfunc main() -> Int {\n    let x = dobij { [] in nepoznato }\n"
                             "    return x\n}\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->diagnostics.all().size() == 1);
    CHECK(c->diagnostics.all()[0].code == "E0201");
    auto typed = closure_compile("func dobij<R, F: CallOnce<() -> R>>(_ f: F) -> R { return "
                                 "(consume f)() }\nfunc main() -> Int {\n    let x = dobij { [] in "
                                 "let y: Bool = 67; return 67 }\n    return x\n}\n");
    INFO(typed->diagnostics.render_text(typed->sources));
    REQUIRE(typed->diagnostics.all().size() == 1);
    CHECK(typed->diagnostics.all()[0].code == "E0203");
}
