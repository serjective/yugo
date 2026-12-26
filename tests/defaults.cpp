#include "borrow_harness.h"
#include "collection_support.h"

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(const std::string& source) {
    auto c = compile_for_host({{"defaults.yugo", source}});
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
std::vector<std::string> messages(const std::string& source) {
    auto c = compile_for_host({{"defaults.yugo", source}});
    std::vector<std::string> result;
    for (const auto& d : c->diagnostics.all()) {
        result.push_back(d.message);
    }
    return result;
}
}

TEST_CASE("omitted defaults are passed by label in every profile", "[defaults][native]") {
    test::check_native_parity(R"(enum Grad { case beograd, istanbul }
struct Sanduk { var sirina: Int; var visina: Int }
const BAZA: Int = 60
const func dupli(_ x: Int, puta: Int = 2) -> Int { return x * puta }
const SARAJEVO: Int = dupli(30)
func zbir(_ x: Int, y: Int = 7, z: Int = BAZA) -> Int { return x + y + z }
func grad(g: Grad = .istanbul, n: Int? = nil) -> Int {
    switch g {
    case .beograd: return 1
    case .istanbul: return n ?? 2
    }
}
func povrsina(_ s: borrowing Sanduk = Sanduk(sirina: 3, visina: 4)) -> Int {
    return s.sirina * s.visina
}
func krajnji(_ a: Int, _ b: Int = 10) -> Int { return a - b }
func izabran(n: Int = dupli(3, puta: 7)) -> Int { return n }
func par<T: Copyable>(_ v: T, broj: Int = 67) -> T { return v }
struct Han {
    var v: Int
    func dodaj(_ x: Int = 1, puta: Int = 2) -> Int { return self.v + x * puta }
    static func napravi(v: Int = 5) -> Han { return Han(v: v) }
}
struct Torba<T> {
    var v: T
    func uzmi(dodatak: Int = 1) -> Int { return dodatak }
}
func main() -> Int {
    print(zbir(0))
    print(zbir(0, z: 1))
    print(zbir(0, y: 1))
    print(zbir(1, y: 2, z: 3))
    print(grad())
    print(grad(n: .some(9)))
    print(grad(g: .beograd))
    print(povrsina())
    print(krajnji(15))
    print(krajnji(15, 5))
    print(izabran())
    print(SARAJEVO)
    let h = Han.napravi()
    print(h.dodaj())
    print(h.dodaj(10))
    print(h.dodaj(puta: 3))
    let t = Torba(v: true)
    print(t.uzmi())
    return par(zbir(0))
}
)",
                              67, "67\n8\n61\n6\n2\n9\n1\n12\n5\n10\n21\n60\n7\n25\n8\n1\n");
}

TEST_CASE("conforming methods keep their defaults for direct calls", "[defaults]") {
    test::check_native_parity(R"(protocol Pevac { func pevaj(glas: Int) -> Int }
struct Hor: Pevac {
    var v: Int
    func pevaj(glas: Int = 3) -> Int { return self.v + glas }
}
func pozovi<T: Pevac>(_ t: borrowing T) -> Int { return t.pevaj(glas: 60) }
func main() -> Int {
    let h = Hor(v: 4)
    return pozovi(h) + h.pevaj() - 4
}
)",
                              67);
}

TEST_CASE("argument matching errors name the parameter", "[defaults][diagnostics]") {
    const std::string declaration = "func f(a: Int, b: Int = 1, c: Int = 2) -> Int "
                                    "{ return a + b + c }\n";
    auto call = [&](const std::string& expression) {
        return errors(declaration + "func main() -> Int { return " + expression + " }");
    };
    CHECK(call("f(b: 1)") == Codes{{"E0207", "b: 1"}});
    CHECK(call("f()") == Codes{{"E0207", "f()"}});
    CHECK(call("f(a: 1, c: 2, b: 3)") == Codes{{"E0207", "b: 3"}});
    CHECK(call("f(a: 1, d: 3)") == Codes{{"E0207", "d: 3"}});
    CHECK(call("f(a: 1, b: 2, b: 3)") == Codes{{"E0207", "b: 3"}});
    CHECK(call("f(a: 1, 5)") == Codes{{"E0207", "5"}});
    CHECK(call("f(x: 1)") == Codes{{"E0207", "x: 1"}});
    auto said = messages(declaration + "func main() -> Int { return f(a: 1, c: 2, b: 3) }");
    REQUIRE(said.size() == 1);
    CHECK(said[0] == "argument 'b' must come before 'c: 2'");
    said = messages(declaration + "func main() -> Int { return f() }");
    REQUIRE(said.size() == 1);
    CHECK(said[0] == "missing argument for parameter 'a' of 'f'");
    CHECK(errors("func g(_ a: Int = 1, _ b: Int) -> Int { return a + b }\n"
                 "func main() -> Int { return g(67) }") == Codes{{"E0207", "g(67)"}});
    CHECK(errors("func h(n: Int = 67) -> Int { return n }\n"
                 "func main() -> Int { let fp = h; return fp() }") == Codes{{"E0207", "fp()"}});
}

TEST_CASE("defaults must be compile-time constants", "[defaults][diagnostics]") {
    CHECK(errors("func nis(_ broj: inout Int = 67) {}\nfunc main() { nis(); nis() }") ==
          Codes{{"E0239", "67"}});
    CHECK(errors("func g(_ x: inout Int = 3) {}\nfunc main() -> Int { return 0 }") ==
          Codes{{"E0239", "3"}});
    CHECK(errors("protocol Pevac { func pevaj(glas: Int = 1) -> Int }\n"
                 "func main() -> Int { return 0 }") == Codes{{"E0239", "1"}});
    CHECK(errors("func h<T>(_ v: T, n: T = 4) {}\nfunc main() -> Int { return 0 }") ==
          Codes{{"E0239", "4"}});
    CHECK(errors("func ne() -> Int { return 3 }\nfunc f(n: Int = ne()) -> Int { return n }\n"
                 "func main() -> Int { return f() }") == Codes{{"E0239", "ne()"}});
    CHECK(errors("func mostar() -> Int? { return nil }\n"
                 "func nis(broj: Int? = mostar()) {}") == Codes{{"E0239", "mostar()"}});
    CHECK(errors("const func petlja(n: Int = petlja()) -> Int { return n }\n"
                 "func main() -> Int { return 0 }") == Codes{{"E0239", "petlja()"}});
    CHECK(errors("func f(fn: (Int) -> Int = nil) -> Int { return 0 }\n"
                 "func main() -> Int { return f() }") == Codes{{"E0239", "nil"}});
    CHECK(errors("func m(n: Int = true) -> Int { return n }\nfunc main() -> Int { return m() }") ==
          Codes{{"E0203", "true"}});
    CHECK(errors("spec func naslednik(_ value: Int, korak: Int = 1) -> Int "
                 "{ return value + korak }\nfunc main() -> Int { return 0 }") ==
          Codes{{"E0239", "1"}});
    CHECK(errors("attribute oznaka(ime: Int = 3)\nfunc main() -> Int { return 0 }") ==
          Codes{{"E0239", "3"}});
}

TEST_CASE("literal string views can supply omitted byte parameters", "[defaults][bulga]") {
    collection_test::execute(R"(
import core
func nis(_ drina: ReadSpan<u8> = core.string_bytes("")) -> Int { return drina.count }
func mostar(_ izmir: ReadSpan<u8> = core.string_bytes("C")) -> Int {
    return Int(izmir[0]) + nis()
}
func main() -> Int {
    assert(nis() == 0 && nis(core.string_bytes("Edirne")) == 6)
    assert(mostar(core.string_bytes("A")) == 65)
    return mostar()
}
)");
    for (auto value : {"mostar()", "core.string_bytes(morava)", "nil"}) {
        auto source = std::string(R"(import core
const morava = "C"
func mostar() -> Int { return 67 }
func nis(_ drina: ReadSpan<u8> = )") +
                      value + ") {}\nfunc main() {}";
        auto c = collection_test::compile_source(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all().front().code == "E0239");
    }
}
