#include "borrow_harness.h"
#include "concurrency_support.h"
#include "yugo/system_host.h"

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(const std::string& source) {
    auto c = compile_for_host({{"nested.yugo", source}});
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
}

TEST_CASE("nested types resolve inside and outside their enclosing type", "[nested][native]") {
    test::check_native_parity(R"(struct Ulica { var broj: Int }
struct Grad {
    enum Kvart {
        case centar, periferija
        func ime() -> Int {
            switch self {
            case .centar: return 1
            case .periferija: return 2
            }
        }
    }
    struct Ulica {
        var ime: Int
        static func prva() -> Ulica { return Ulica(ime: 1) }
        func kvart() -> Kvart { return .centar }
    }
    struct Trg {
        var u: Ulica
        func susjed() -> Most { return Most(m: self.u.ime) }
    }
    struct Most { var m: Int }
    enum Smjer: Int { case sjever = 60, jug }
    struct Kutija<T> { var v: T }
    const BROJ: Int = 7
    var ulica: Ulica
    var kvart: Kvart
    func opis() -> Int { return self.ulica.ime * 10 + self.kvart.ime() }
    static func napravi() -> Grad { return Grad(ulica: Ulica.prva(), kvart: Kvart.periferija) }
}
enum Rijeka {
    case drina
    struct Most { var duzina: Int }
}
func mjeri(_ m: Rijeka.Most) -> Int { return m.duzina }
func main() -> Int {
    let vanjska = Ulica(broj: 1)
    let g = Grad.napravi()
    print(g.opis())
    let u = Grad.Ulica(ime: 5)
    print(u.ime)
    let k: Grad.Kvart = .centar
    switch k {
    case Grad.Kvart.centar: print(3)
    case .periferija: print(4)
    }
    print(Grad.Ulica.prva().ime)
    print(Grad.Trg(u: Grad.Ulica(ime: 9)).susjed().m)
    print(Grad.Smjer.jug.raw_value())
    print(Grad.Kutija<Int>(v: 4).v)
    print(Grad.BROJ)
    let p = Grad.Kvart.periferija
    return mjeri(Rijeka.Most(duzina: 52)) + p.ime() + u.kvart().ime() + vanjska.broj +
        Grad.BROJ + 4
}
)",
                              67, "12\n5\n3\n1\n9\n61\n4\n7\n");
}

TEST_CASE("nested types format with their own names", "[nested]") {
    auto c = concurrency_test::compile(R"yugo(import core
import io
struct Grad { struct Tacka: core.Format { var x: Int } }
func main() -> Int {
    io.print_line("\(Grad.Tacka(x: 67))")
    return 67
}
)yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    mir::VirtualSystem system({});
    mir::InterpretOptions options;
    options.system = &system;
    auto result = mir::interpret(c->module, options);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(result.output == "Tacka(x: 67)\n");
}

TEST_CASE("nested type declarations are diagnosed precisely", "[nested][diagnostics]") {
    auto check = [](const std::string& declaration, Codes expected) {
        CHECK(errors(declaration + "\nfunc main() -> Int { return 0 }") == expected);
    };
    check("struct G<T> { struct U { var x: Int } }", {{"E0243", "struct U { var x: Int }"}});
    check("protocol P { struct Q {} }", {{"E0243", "struct Q {}"}});
    check("struct H { protocol R {} }", {{"E0243", "protocol R {}"}});
    check("struct I { struct J {}\n func J() {} }", {{"E0202", "struct J {}"}});
    check("struct K { struct L {}\n struct L {} }", {{"E0202", "struct L {}"}});
    check("enum M { case n\n struct n {} }", {{"E0202", "struct n {}"}});
    check("struct A { struct B {} }\nfunc f() -> B { return B() }", {{"E0201", "B"}});
    auto c = compile_for_host(
        {{"nested.yugo", "struct A { struct B {} }\nfunc f() -> B { return A.B() }\n"
                         "func main() -> Int { return 0 }"}});
    REQUIRE(c->diagnostics.all().size() == 1);
    const auto& unknown = c->diagnostics.all().front();
    REQUIRE(unknown.fixes.size() == 1);
    CHECK(unknown.fixes[0].replacement == "A.B");
    CHECK_FALSE(unknown.fixes[0].machine_applicable);
}
