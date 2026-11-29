#include "borrow_harness.h"
#include "concurrency_support.h"

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(const std::string& source) {
    auto c = compile_for_host({{"raw.yugo", source}});
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
}

TEST_CASE("integer and character raw values round trip in every profile", "[raw-values][native]") {
    test::check_native_parity(R"(enum Grad: u8 { case beograd = 1, istanbul, sarajevo = 10, mostar }
enum Smjer: i8 { case dolje = -1, sredina, gore }
enum Slovo: Char { case a = 'a', be = 'b' }
enum Prazno: Int { case nula, jedan }
const GRADOVI: [Grad; 4] = Grad.all_cases()
const NADJEN: Grad? = Grad.from_raw_value(10)
func main() -> Int {
    print(Grad.istanbul.raw_value())
    print(Grad.mostar.raw_value())
    print(Smjer.dolje.raw_value())
    print(Smjer.gore.raw_value())
    print(Slovo.be.raw_value())
    print(Prazno.jedan.raw_value())
    var zbir = 0
    let svi = Grad.all_cases()
    for g in borrow svi { zbir += Int(g.pointee.raw_value()) }
    print(zbir)
    switch NADJEN {
    case .some(let g): print(g.raw_value())
    case .none: print(0)
    }
    switch Grad.from_raw_value(3) {
    case .some(_): print(1)
    case .none: print(-1)
    }
    switch Smjer.from_raw_value(-1) {
    case .some(.dolje): print(7)
    default: print(8)
    }
    switch Slovo.from_raw_value('a') {
    case .some(.a): print(9)
    default: print(0)
    }
    print(GRADOVI[3].raw_value())
    return zbir + 43
}
)",
                              67, "2\n11\n-1\n1\nb\n1\n24\n10\n-1\n7\n9\n11\n");
}

TEST_CASE("string raw values default to case names and match with core", "[raw-values][native]") {
    concurrency_test::execute(R"(import core
public enum Rijeka: StaticString, core.Equatable { case drina, sava = "Sava", neretva }
func main() -> Int {
    print(Rijeka.drina.raw_value())
    print(Rijeka.sava.raw_value())
    switch Rijeka.from_raw_value("neretva") {
    case .some(.neretva): print(1)
    default: print(0)
    }
    switch Rijeka.from_raw_value("drava") {
    case .none: print(2)
    default: print(3)
    }
    return if Rijeka.drina.equals(Rijeka.drina) { 67 } else { 0 }
}
)",
                              {67, "drina\nSava\n1\n2\n"});
}

TEST_CASE("raw value declarations are diagnosed precisely", "[raw-values][diagnostics]") {
    auto check = [](const std::string& declaration, Codes expected) {
        CHECK(errors(declaration + "\nfunc main() -> Int { return 0 }") == expected);
    };
    check("enum A: u8 { case x = 255, y }", {{"E0238", "y"}});
    check("enum B: u8 { case x = 1, y = 1 }", {{"E0238", "y = 1"}});
    check("enum C: Char { case x = 'a', y }", {{"E0238", "y"}});
    check("enum D: f64 { case x }", {{"E0238", "f64"}});
    check("enum E { case x = 1 }", {{"E0238", "1"}});
    check("enum F<T>: Int { case x }", {{"E0238", "Int"}});
    check("enum G: Int { case x(Int), y }", {{"E0238", "x(Int)"}});
    check("enum H: Int { case x = 1 + 2 }", {{"E0238", "1 + 2"}});
    check("enum I: Int { case x, raw_value }", {{"E0238", "raw_value"}});
    check("enum J: u8 { case x = 256 }", {{"E0204", "256"}});
    check("enum K: Int { case x = \"s\" }", {{"E0203", "\"s\""}});
    check("enum L: StaticString { case x }", {{"E0238", "StaticString"}});
    check("enum M: Int { case x\n static func all_cases() -> Int { return 0 } }",
          {{"E0238", "all_cases"}});
}
