#include "borrow_harness.h"

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(const std::string& source) {
    auto c = compile_for_host({{"aliases.yugo", source}});
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
}

TEST_CASE("aliases are transparent in types, values and patterns", "[aliases][native]") {
    test::check_native_parity(R"(typealias Broj = Int
typealias Par<T> = (T, T)
typealias Niz<const N: Int> = [Int; N]
typealias Moguce<T> = T?
struct Tacka { var x: Int; var y: Int }
typealias Mjesto = Tacka
enum Smjer { case lijevo, desno }
typealias Pravac = Smjer
protocol Izvor { associatedtype Element; func uzmi() -> Self.Element }
struct Bunar: Izvor {
    typealias Element = Int
    typealias Kljuc = Par<Broj>
    func uzmi() -> Element { return 60 }
    func kljuc() -> Kljuc { return (3, 4) }
    struct Kanta { func zapremina() -> Element { return 2 } }
}
struct Kutija<T> { typealias Dvojka = (T, T); var v: T }
func zbir(_ p: Par<Broj>) -> Broj { return p.0 + p.1 }
func duzina(_ n: Niz<3>) -> Int { return n[0] + n[1] + n[2] }
func pravac(_ p: Pravac) -> Int {
    switch p {
    case Pravac.lijevo: return 1
    case .desno: return 2
    }
}
func main() -> Int {
    let m = Mjesto(x: 1, y: 2)
    let d: Kutija<Int>.Dvojka = (5, 6)
    let k: Bunar.Kljuc = Bunar().kljuc()
    let o: Moguce<Int> = .some(9)
    print(zbir(k))
    print(m.x + m.y)
    print(d.0 + d.1)
    print(duzina([1, 2, 3]))
    print(pravac(.desno))
    print(o ?? 0)
    print(Bunar.Kanta().zapremina())
    let e: Bunar.Element = Bunar().uzmi()
    return e + 7
}
)",
                              67, "7\n3\n11\n6\n2\n9\n2\n");
}

TEST_CASE("alias declarations are diagnosed precisely", "[aliases][diagnostics]") {
    auto check = [](const std::string& declarations, Codes expected) {
        CHECK(errors(declarations + "\nfunc main() -> Int { return 0 }") == expected);
    };
    check("typealias A = B\ntypealias B = A", {{"E0244", "A"}});
    check("typealias Par<T> = (T, T)\nfunc g(_ p: Par<Int, Int>) {}", {{"E0244", "Par<Int, Int>"}});
    check("typealias Par<T> = (T, T)\nfunc h(_ p: Par) {}", {{"E0244", "Par"}});
    check("typealias Broj = Int\nfunc h(_ p: Broj<Int>) {}", {{"E0244", "Broj<Int>"}});
    check("struct Tacka { var x: Int }\ntypealias Tacka = Int",
          {{"E0202", "typealias Tacka = Int"}});
    check("struct S { typealias G<T> = T }", {{"E0244", "typealias G<T> = T"}});
    check("struct Skriven {}\npublic typealias Javni = Skriven",
          {{"E0244", "typealias Javni = Skriven"}});
    check("typealias Kopija<T: Copyable> = (T, T)\nnoncopyable struct Jedini {}\n"
          "func f(_ x: Kopija<Jedini>) {}",
          {{"E0250", "Jedini"}});
}
