#include "concurrency_support.h"
#include "yugo/system_host.h"
#include <catch2/catch_test_macros.hpp>
#include <map>

using namespace yugo;
using namespace yugo::concurrency_test;

namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
using Files = std::vector<SourceInput>;
using Libraries = std::map<std::string, Files>;
std::unique_ptr<Compilation> compile_files(Files files, const Libraries& libraries = {},
                                           bool checking = true, Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = [&libraries](std::string_view name) -> ModuleLoadResult {
        if (auto found = libraries.find(std::string(name)); found != libraries.end()) {
            return {found->second, {}};
        }
        return collection_test::library(name);
    };
    options.borrow_check = checking;
    options.profile = profile;
    return compile_for_host(std::move(files), options);
}
std::vector<std::tuple<std::string, std::string, std::string>> file_errors(const Compilation& c) {
    std::vector<std::tuple<std::string, std::string, std::string>> result;
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            result.emplace_back(diagnostic.code, std::string(c.sources.text(diagnostic.span)),
                                c.sources.file(diagnostic.span.file).name);
        }
    }
    return result;
}
Codes errors(const std::string& source) {
    auto c = compile(source);
    Codes result;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            result.emplace_back(diagnostic.code, std::string(c->sources.text(diagnostic.span)));
        }
    }
    return result;
}
const Diagnostic& first_error(const Compilation& c) {
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            return diagnostic;
        }
    }
    FAIL("no error");
    return c.diagnostics.all().front();
}
void execute_files(const Files& files, const Expectation& expected) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = compile_files(files, {}, checking, profile);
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
void execute_io(const std::string& source, const Expectation& expected) {
    execute_files({{"balkan-concurrency.yugo", source}}, expected);
}
}

TEST_CASE("extensions add members to types of the same file", "[extensions]") {
    execute_io(R"yugo(
import core
extension Kutija {
    func udvostruci() -> Int { return self.v * 2 }
    static func nova(_ v: Int) -> Kutija { return Kutija(v: v) }
    mutating func povecaj(_ korak: Int) { self.v += korak }
}
struct Kutija {
    private var v: Int
}
extension Kutija {
    consuming func uzmi() -> Int { return self.v }
}
enum Grad { case beograd; case ankara }
extension Grad {
    func mostovi() -> Int {
        switch self { case .beograd: return 60; case .ankara: return 7 }
    }
}
struct Torba<T> { let stvar: T }
extension Torba {
    func par(_ broj: Int) -> (Int, Int) { return (broj, broj) }
    func stvari() -> T where T: Copyable { return self.stvar }
}
func main() -> Int {
    var kutija = Kutija.nova(30)
    kutija.povecaj(3)
    let dvostruko = kutija.udvostruci()
    return dvostruko - kutija.uzmi() + Grad.beograd.mostovi() - Grad.ankara.mostovi() +
        Torba(stvar: "Mostar").par(7).1 + Torba(stvar: 1).stvari() - 27
}
)yugo",
               {67, ""});
}

TEST_CASE("extensions add conformances, unconditional and conditional",
          "[extensions][conditional]") {
    execute_io(R"yugo(
import core
import io
struct Grad { let ime: StaticString; let mostovi: Int }
extension Grad: core.Hashable, core.Format {}
struct Sanduk<T> { let v: T }
extension Sanduk: core.Equatable where T: core.Equatable {}
extension Sanduk: core.Format where T: core.Format {}
extension Sanduk where T: core.Numeric & Copyable {
    func udvostruci() -> T { return self.v + self.v }
}
struct Kovceg<T> { let v: T }
extension Kovceg: core.Hashable where T: core.Hashable {
    func equals(_ other: borrowing Self) -> Bool { return self.v == other.v }
    func hash_into(_ hasher: inout core.Hasher) { self.v.hash_into(&hasher) }
}
struct Brojac: core.Sink {
    var bajtovi: Int
    mutating func put(_ bytes: ReadSpan<u8>) -> Result<(), core.FormatError> {
        self.bajtovi += bytes.count
        return .ok(())
    }
}
func isti<U: core.Equatable>(_ a: borrowing Sanduk<U>, _ b: borrowing Sanduk<U>) -> Bool {
    return a == b
}
func kljuc<U: core.Hashable>(_ k: borrowing Kovceg<U>) -> Bool { return k == k }
func main() -> Int {
    var gradovi = core.hash_map<Grad, Int>(capacity: 0)
    gradovi[Grad(ime: "Mostar", mostovi: 1)] = 30
    let a = Sanduk(v: 30)
    assert(a == Sanduk(v: 30) && a != Sanduk(v: 31) && isti(a, a))
    io.print_line(Sanduk(v: 1.5))
    io.print_line(Grad(ime: "Ankara", mostovi: 7))
    // Kovceg<T> is Equatable through Hashable's condition; it keys maps when T does.
    var kovcezi = core.hash_map<Kovceg<StaticString>, Int>(capacity: 0)
    kovcezi[Kovceg(v: "Izmir")] = 4
    let duboko = Sanduk(v: Sanduk(v: Sanduk(v: 7)))
    assert(duboko == duboko && kljuc(Kovceg(v: (1, 2))))
    // Through a dynamic Format: count the formatted bytes.
    let pogled = Ref<any core.Format>(borrow duboko)
    var brojac = Brojac(bajtovi: 0)
    let sink = MutRef<any core.Sink>(inout brojac)
    let _ = pogled.pointee.format(&sink.pointee)
    assert(brojac.bajtovi == 34)
    assert(#conforms(Sanduk<Int>, core.Equatable) && !#conforms(Sanduk<f64>, core.Equatable))
    return gradovi[Grad(ime: "Mostar", mostovi: 1)] + a.udvostruci() + kovcezi[Kovceg(v: "Izmir")] +
        Int(Sanduk(v: 1.5).udvostruci()) - 30
}
)yugo",
               {67, "Sanduk(v: 1.5)\nGrad(ime: Ankara, mostovi: 7)\n"});
}

TEST_CASE("generic types take operators conditionally", "[extensions][conditional]") {
    execute_io(R"yugo(
import core
struct Matrica<T> {
    var a: T
    var b: T
}
extension Matrica: core.Add where T: core.Numeric & Copyable {
    func add(_ o: borrowing Self) -> Self { return Matrica(a: self.a + o.a, b: self.b + o.b) }
}
extension Matrica: core.MultiplyScalar where T: core.Numeric & Copyable {
    typealias Scalar = T
    func multiply_scalar(_ s: borrowing T) -> Self { return Matrica(a: self.a * s, b: self.b * s) }
}
func main() -> Int {
    let m = Matrica(a: 1.5, b: 2.5)
    let n = m + m * 2.0 + 2.0 * m
    let i = Matrica(a: 3, b: 4) * 2 + Matrica(a: 0, b: 52)
    // Matrica<StaticString> exists; it just has no operators.
    let _ = Matrica(a: "Sarajevo", b: "Izmir")
    return Int(n.a) + i.b
}
)yugo",
               {67, ""});
}

TEST_CASE("conditions stay in their extension", "[extensions][conditional]") {
    CHECK(errors(R"(import core
struct Sanduk<T> {
    let v: T
    func isti() -> Bool { return self.v == self.v }
}
extension Sanduk: core.Equatable where T: core.Equatable {}
)") == Codes{{"E0203", "self.v == self.v"}});
    CHECK(errors(R"(import core
struct Kutija<T>: core.Equatable where T: core.Equatable { let v: T }
func main() { let k = Kutija(v: 1.5) }
)")
              .front()
              .first == "E0250");
}

TEST_CASE("extension diagnostics", "[extensions][diagnostics]") {
    CHECK(errors("import core\nextension Int {}") == Codes{{"E0247", "Int"}});
    CHECK(errors("import core\nextension core.Buffer {}") == Codes{{"E0247", "core.Buffer"}});
    CHECK(errors("import core\nprotocol Most {}\nextension Most {}") == Codes{{"E0247", "Most"}});
    CHECK(
        errors("import core\nstruct Kula { let x: Int }\npublic extension Kula {}").front().first ==
        "E0247");
    CHECK(errors("import core\nextension Nepoznat {}") == Codes{{"E0201", "Nepoznat"}});
    auto c = compile("import core\nstruct Kula<T> { let x: T }\nextension Kula<Int> {}");
    REQUIRE_FALSE(c->ok());
    CHECK(first_error(*c).code == "E0247");
    CHECK(c->sources.text(first_error(*c).span) == "<Int>");
    REQUIRE(first_error(*c).fixes.size() == 1);
    CHECK(first_error(*c).fixes[0].replacement.empty());
    CHECK(errors("import core\nstruct Kula { let x: Int }\nextension Kula { let y: Int; deinit {}; "
                 "struct Vrata {}; typealias Broj = Int }") ==
          Codes{{"E0248", "let y: Int"},
                {"E0248", "{}"},
                {"E0248", "struct Vrata {}"},
                {"E0248", "typealias Broj = Int"}});
    c = compile(
        "import core\nstruct Kula { let x: Int; func f() {} }\nextension Kula { func f() {} }");
    CHECK(first_error(*c).code == "E0202");
    REQUIRE(first_error(*c).labels.size() == 1);
    CHECK(first_error(*c).labels[0].message == "previous declaration");
    CHECK(errors("import core\nstruct Kula: core.Equatable { let x: Int }\nextension Kula: "
                 "core.Equatable {}") == Codes{{"E0267", "core.Equatable"}});
    CHECK(errors("import core\nstruct Kula { let x: Int }\nextension Kula where T: core.Equatable "
                 "{}") == Codes{{"E0249", "T: core.Equatable"}});
    CHECK(
        errors("import core\nstruct Kula<T> { let x: T }\nextension Kula: core.Equatable where U: "
               "core.Equatable {}")
            .front() == std::pair<std::string, std::string>{"E0249", "U"});
    CHECK(errors("import core\nstruct Kula { let x: Int\n  func f() {}\n  extension Kula {}\n}")
              .front()
              .first == "E0247");
}

TEST_CASE("conditional conformance diagnostics", "[extensions][conditional][diagnostics]") {
    const std::string sanduk = R"(import core
import io
struct Sanduk<T> { let v: T }
extension Sanduk: core.Equatable where T: core.Equatable {}
extension Sanduk: core.Format where T: core.Format {}
extension Sanduk where T: core.Numeric {
    func dupli() -> T { return self.v + self.v }
    func uz<U>(_ other: U) -> T { return self.v }
}
struct Kula { let x: Int }
)";
    auto c = compile(sanduk + "func main() { let a = Sanduk(v: 1.5) == Sanduk(v: 2.5) }");
    CHECK(first_error(*c).code == "E0203");
    CHECK(first_error(*c).notes ==
          std::vector<std::string>{
              "'Main.Sanduk' is Equatable only where T: core.Equatable; 'f64' does not conform to "
              "core.Equatable",
              "floating values have no Equatable conformance because NaN is not equal to itself"});
    CHECK(first_error(*c).labels.back().message == "conditional conformance declared here");
    c = compile(sanduk + "func main() { let a = Sanduk(v: \"Ankara\").dupli() }");
    CHECK(first_error(*c).code == "E0254");
    CHECK(first_error(*c).message ==
          "'dupli' requires 'T: core.Numeric', which 'Main.Sanduk<StaticString>' does not satisfy");
    CHECK(first_error(*c).notes ==
          std::vector<std::string>{"'StaticString' does not conform to core.Numeric"});
    c = compile(sanduk + "func main() { let a = Sanduk(v: \"Ankara\").uz(67) }");
    CHECK(first_error(*c).code == "E0254");
    CHECK(first_error(*c).message ==
          "'uz' requires 'T: core.Numeric', which 'Main.Sanduk<StaticString>' does not satisfy");
    CHECK(first_error(*c).labels.back().message == "required by this extension");
    c = compile(sanduk + "func main() { let s = Sanduk(v: Kula(x: 1)); print(\"\\(s)\") }");
    CHECK(first_error(*c).code == "E0228");
    CHECK(first_error(*c).notes ==
          std::vector<std::string>{"'Main.Sanduk' is Format only where T: core.Format; 'Main.Kula' "
                                   "does not conform to core.Format"});
    c = compile(sanduk + "func main() { let m = core.hash_set<Sanduk<f64>>(capacity: 0) }");
    CHECK(first_error(*c).code == "E0250");
    c = compile("import core\nstruct Sanduk<T> { let v: T }\nextension Sanduk: core.Hashable where "
                "T: core.Equatable {}");
    CHECK(first_error(*c).code == "E0229");
    CHECK(first_error(*c).notes.front() ==
          "add 'T: core.Hashable' to the extension's where clause");
    CHECK(
        errors("import core\nstruct Sanduk<T> { let v: T }\nextension Sanduk: core.Equatable "
               "where T: core.Equatable {}\nextension Sanduk: core.Hashable where T: "
               "core.Hashable { func hash_into(_ h: inout core.Hasher) { self.v.hash_into(&h) } }")
            .front()
            .first == "E0229");
    c = compile("import core\nstruct Sanduk<T> { let v: T }\nextension Sanduk: core.Equatable "
                "where T: core.Equatable {\n    func equals(_ o: borrowing Self) -> Bool where T: "
                "core.Hashable { return true }\n}");
    CHECK(first_error(*c).code == "E0254");
    CHECK(first_error(*c).message == "the implementation of 'equals' requires a constraint that "
                                     "this conformance's condition does not imply");
}

TEST_CASE("collections compare, hash and print their elements", "[extensions][collections]") {
    execute_io(R"yugo(
import core
import io
import test
func main() -> Int {
    var a = core.buffer_from([1, 2, 3])
    let b = core.buffer_from([1, 2, 3])
    assert(a == b)
    a.append(4)
    assert(a != b)
    test.expect_equal(core.buffer_from([6, 7]), core.buffer_from([6, 7]))
    let niz = core.array_from([30, 7])
    assert(niz == core.array_from([30, 7]))
    var red = core.deque<Int>(capacity: 4)
    red.push_back(2)
    red.push_front(1)
    assert(red == core.deque_from([1, 2]))
    // Containers key maps; nested ones hash their counts.
    var po_baferu = core.hash_map<core.Buffer<Int>, Int>(capacity: 0)
    po_baferu[core.buffer_from([1, 2])] = 20
    var ugnijezdeni = core.hash_set<core.Buffer<core.Buffer<Int>>>(capacity: 0)
    let _ = ugnijezdeni.insert(core.buffer_from([core.buffer_from([1, 2]), core.buffer_from([3])]))
    let _ = ugnijezdeni.insert(core.buffer_from([core.buffer_from([1]), core.buffer_from([2, 3])]))
    var gradovi = core.hash_map<StaticString, Int>(capacity: 0)
    gradovi["Beograd"] = 30
    var isti = core.hash_map<StaticString, Int>(capacity: 0)
    isti["Beograd"] = 30
    assert(gradovi == isti)
    isti["Beograd"] = 31
    assert(gradovi != isti)
    var skup = core.hash_set<Int>(capacity: 0)
    let _ = skup.insert(7)
    assert(skup == core.hash_set_from([7]) && skup != core.hash_set_from([7, 8]))
    // Interpolation borrows; io.print_line would consume these owners.
    print("\(b)")
    print("\(niz)")
    print("\(red)")
    print("\(gradovi)")
    io.print_line(core.hash_map<Int, Int>(capacity: 0))
    print("\(skup)")
    io.print_line(core.buffer_from([(1, "Mostar"), (2, "Izmir")]))
    return po_baferu[core.buffer_from([1, 2])] + ugnijezdeni.count() + 45
}
)yugo",
               {67, "[1, 2, 3]\n[30, 7]\n[1, 2]\n[Beograd: 30]\n[:]\n[7]\n"
                    "[(1, Mostar), (2, Izmir)]\n"});
    auto c =
        compile("import core\nfunc main() { let a = core.buffer_from([1.5]); let b = a == a }");
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all().front().notes.front() ==
          "'core.Buffer' is Equatable only where T: Equatable; 'f64' does not conform to "
          "core.Equatable");
}

TEST_CASE("extensions add members and conformances from other files of the module",
          "[extensions][files]") {
    const Files kotor{{"0_kotor_dodaci.yugo", R"yugo(
import core
extension Kutija where T: core.Numeric & Copyable {
    func udvostruci() -> T { return self.v + self.v }
}
extension Kutija: core.Equatable where T: core.Equatable {}
extension Kutija: core.Format where T: core.Format {}
extension Carsija.Dukkan {
    func cijena() -> Int { return self.lira * 2 }
}
extension Pazar: core.Hashable {}
extension Grad {
    static func glavni() -> Grad { return .ankara }
    func mostovi() -> Int {
        switch self { case .beograd: return 60; case .ankara: return 7 }
    }
}
)yugo"},
                      {"kutija.yugo", R"yugo(
struct Kutija<T> { let v: T }
struct Carsija {
    struct Dukkan { let lira: Int }
}
struct Pazar {
    private let tezga: Int
    static func napravi(_ tezga: Int) -> Pazar { return Pazar(tezga: tezga) }
}
enum Grad { case beograd; case ankara }
)yugo"},
                      {"main.yugo", R"yugo(
import core
import io
func isti<U: core.Equatable>(_ a: borrowing Kutija<U>, _ b: borrowing Kutija<U>) -> Bool {
    return a == b
}
func main() -> Int {
    assert(Kutija(v: 7) == Kutija(v: 7) && Kutija(v: 7) != Kutija(v: 8) && isti(Kutija(v: 1),
                                                                               Kutija(v: 1)))
    assert(Pazar.napravi(67) == Pazar.napravi(67) && Pazar.napravi(67) != Pazar.napravi(66))
    var pijaca = core.hash_map<Pazar, Int>(capacity: 0)
    pijaca[Pazar.napravi(67)] = 4
    assert(#conforms(Kutija<Int>, core.Equatable) && !#conforms(Kutija<f64>, core.Equatable))
    io.print_line(Kutija(v: 67))
    return Kutija(v: 30).udvostruci() + Carsija.Dukkan(lira: 2).cijena() +
        Grad.beograd.mostovi() - Grad.glavni().mostovi() + pijaca[Pazar.napravi(67)] - 54
}
)yugo"}};
    execute_files(kotor, {67, "Kutija(v: 67)\n"});
}

TEST_CASE("an extension resolves names through its own file's imports", "[extensions][files]") {
    auto c = compile_files({{"kutija.yugo", "import core\nstruct Kutija { let v: Int }"},
                            {"dodaci.yugo", "extension Kutija: core.Equatable {}"},
                            {"main.yugo", "func main() -> Int { return 67 }"}});
    REQUIRE_FALSE(c->ok());
    auto errors = file_errors(*c);
    REQUIRE(errors.size() == 1);
    CHECK(errors[0] == std::tuple<std::string, std::string, std::string>{"E0251", "core.Equatable",
                                                                         "dodaci.yugo"});
    CHECK(c->diagnostics.all().front().notes ==
          std::vector<std::string>{"'core' is not imported in this file; add 'import core'"});
    c = compile_files({{"kutija.yugo", "import core\nstruct Kutija { let v: Int }"},
                       {"dodaci.yugo", "extension Kutija { func par() -> core.Hasher { return "
                                       "core.Hasher() } }"},
                       {"main.yugo", "func main() -> Int { return 67 }"}});
    REQUIRE_FALSE(c->ok());
    errors = file_errors(*c);
    REQUIRE_FALSE(errors.empty());
    CHECK(std::get<2>(errors.front()) == "dodaci.yugo");
}

TEST_CASE("private members stay in their file across extensions",
          "[extensions][files][diagnostics]") {
    const SourceInput kutija{"kutija.yugo", R"yugo(
struct Kutija {
    private let tezga: Int
    let javno: Int
    static func nova() -> Kutija { return Kutija(tezga: 60, javno: 7) }
}
private struct Tajna { let v: Int }
func main() -> Int { return Kutija.nova().javno + Kutija.nova().vidljivo() }
)yugo"};
    auto c = compile_files(
        {kutija,
         {"dodaci.yugo", "extension Kutija {\n    func vidljivo() -> Int { return "
                         "self.javno }\n    func skriveno() -> Int { return self.tezga }\n}"}});
    REQUIRE_FALSE(c->ok());
    auto errors = file_errors(*c);
    REQUIRE(errors.size() == 1);
    CHECK(errors[0] ==
          std::tuple<std::string, std::string, std::string>{"E0242", "self.tezga", "dodaci.yugo"});
    const auto& diagnostic = c->diagnostics.all().front();
    CHECK(diagnostic.notes == std::vector<std::string>{"'tezga' is private to 'kutija.yugo'; "
                                                       "remove 'private' to share it within the "
                                                       "module"});
    REQUIRE(diagnostic.fixes.size() == 1);
    CHECK_FALSE(diagnostic.fixes[0].machine_applicable);
    CHECK(c->sources.text(diagnostic.fixes[0].span) == "private ");
    CHECK(diagnostic.fixes[0].replacement.empty());
    c = compile_files(
        {{"kutija.yugo", "struct Kutija { let tezga: Int }\nfunc main() -> Int { return "
                         "Kutija(tezga: 67).skriveno() }"},
         {"dodaci.yugo", "extension Kutija { func skriveno() -> Int { return self.tezga } }"}});
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(c->ok());
    c = compile_files({kutija,
                       {"dodaci.yugo", "extension Kutija { func vidljivo() -> Int { "
                                       "return 0 } }\nextension Tajna {}"}});
    errors = file_errors(*c);
    REQUIRE(errors.size() == 1);
    CHECK(errors[0] ==
          std::tuple<std::string, std::string, std::string>{"E0242", "Tajna", "dodaci.yugo"});
    c = compile_files({kutija,
                       {"dodaci.yugo", "extension Kutija { private func vidljivo() -> "
                                       "Int { return 0 } }"}});
    errors = file_errors(*c);
    REQUIRE(errors.size() == 1);
    CHECK(std::get<0>(errors[0]) == "E0242");
    CHECK(std::get<2>(errors[0]) == "kutija.yugo");
}

TEST_CASE("one namespace and one conformance per protocol across files",
          "[extensions][files][diagnostics]") {
    auto c = compile_files(
        {{"most.yugo", "import core\nstruct Most: core.Equatable { let x: Int; func preko() -> "
                       "Int { return 67 } }\nfunc main() {}"},
         {"dodaci.yugo", "import core\nextension Most { func preko() -> Int { return 1 } }"}});
    REQUIRE_FALSE(c->ok());
    CHECK(first_error(*c).code == "E0202");
    CHECK(c->sources.file(first_error(*c).span.file).name == "dodaci.yugo");
    REQUIRE(first_error(*c).labels.size() == 1);
    CHECK(first_error(*c).labels[0].message == "previous declaration");
    CHECK(c->sources.file(first_error(*c).labels[0].span.file).name == "most.yugo");
    c = compile_files(
        {{"most.yugo", "import core\nstruct Most: core.Equatable { let x: Int }\nfunc main() {}"},
         {"dodaci.yugo", "import core\nextension Most: core.Equatable {}"}});
    auto errors = file_errors(*c);
    REQUIRE(errors.size() == 1);
    CHECK(errors[0] == std::tuple<std::string, std::string, std::string>{"E0267", "core.Equatable",
                                                                         "dodaci.yugo"});
    c = compile_files(
        {{"sanduk.yugo", "import core\nstruct Sanduk<T> { let v: T }\nextension Sanduk: "
                         "core.Equatable where T: core.Equatable {}\nfunc main() {}"},
         {"dodaci.yugo", "import core\nextension Sanduk: core.Hashable where T: core.Hashable { "
                         "func hash_into(_ h: inout core.Hasher) { self.v.hash_into(&h) } }"}});
    REQUIRE_FALSE(c->ok());
    CHECK(first_error(*c).code == "E0229");
}

TEST_CASE("only the declaring file asserts Send and Sync", "[extensions][files][diagnostics]") {
    const SourceInput zeton{"zeton.yugo", "struct Zeton { let x: Int }\nfunc main() {}"};
    auto c = compile_files({zeton, {"dodaci.yugo", "extension Zeton: !Send {}"}});
    auto errors = file_errors(*c);
    REQUIRE(errors.size() == 1);
    CHECK(errors[0] ==
          std::tuple<std::string, std::string, std::string>{"E0247", "Zeton", "dodaci.yugo"});
    const auto& diagnostic = c->diagnostics.all().front();
    CHECK(diagnostic.message ==
          "a Send or Sync assertion belongs in the file that declares 'Zeton'");
    REQUIRE(diagnostic.labels.size() == 1);
    CHECK(c->sources.file(diagnostic.labels[0].span.file).name == "zeton.yugo");
    c = compile_files({{"zeton.yugo", "struct Zeton { let x: Int }\nextension Zeton: !Send {}"},
                       {"main.yugo", "func main() {}"}});
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(c->ok());
}

TEST_CASE("other modules' types and aliases stay closed to extensions",
          "[extensions][files][diagnostics]") {
    const Libraries bazar{
        {"Bazar", {{"Bazar/han.yugo", "public struct Han { public let sobe: Int }"}}}};
    auto c = compile_files({{"main.yugo", "import Bazar\nextension Bazar.Han {}\nfunc main() {}"}},
                           bazar);
    REQUIRE_FALSE(c->ok());
    CHECK(first_error(*c).code == "E0247");
    CHECK(first_error(*c).message == "'Bazar.Han' is declared in another module");
    CHECK(first_error(*c).notes ==
          std::vector<std::string>{"only types declared in the same module can be extended"});
    c = compile_files(
        {{"most.yugo", "struct Most { let x: Int }\ntypealias Put = Most\nfunc main() "
                       "{}"},
         {"dodaci.yugo", "extension Put {}"}});
    REQUIRE_FALSE(c->ok());
    CHECK(first_error(*c).code == "E0247");
    CHECK(first_error(*c).message == "a type alias cannot be extended");
}

TEST_CASE("an extension in a target-selected file applies on that target",
          "[extensions][files][target]") {
    const Files sarajevo{
        {"kutija.yugo", "struct Kutija { let v: Int }\nfunc main() -> Int { return Kutija(v: "
                        "60).sistem() }"},
        {"kutija.linux.yugo", "extension Kutija { func sistem() -> Int { return self.v + 7 } }"},
        {"kutija.macos.yugo", "extension Kutija { func sistem() -> Int { return self.v + 6 } }"}};
    for (auto [triple, expected] : {std::pair<const char*, int>{"arm64-linux", 67},
                                    std::pair<const char*, int>{"arm64-macos", 66}}) {
        CompileOptions options;
        options.target.triple = triple;
        options.target.link_libc = true;
        auto c = yugo::compile(sarajevo, options);
        INFO(triple << c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        CHECK(mir::interpret(c->module).result == static_cast<uint64_t>(expected));
    }
}

TEST_CASE("conformances in other files bind associated requirements",
          "[extensions][files][associated-constants]") {
    const SourceInput brojac{"brojac.yugo", R"yugo(
protocol Bursa { const broj: Int }
struct Edirne { let x: Int }
struct Saray<T> { let v: T }
struct Brojac { var n: Int }
)yugo"};
    const SourceInput dodaci{"dodaci.yugo", R"yugo(
import core
extension Edirne: Bursa { const broj = 60 }
extension Saray: Bursa where T: Bursa { const broj = T.broj }
extension Saray: core.Equatable where T: core.Equatable {}
extension Brojac: core.Iterator {
    typealias Element = Int
    mutating func next() -> Optional<Int> {
        if self.n == 3 { return .none }
        self.n += 1
        return .some(self.n)
    }
}
)yugo"};
    execute_files({brojac, dodaci, {"main.yugo", R"yugo(
func mostar<L: Bursa>() -> Int { return L.broj }
func main() -> Int {
    var zbir = 0
    for broj in Brojac(n: 0) { zbir += broj }
    return mostar<Saray<Edirne>>() + zbir + 1
}
)yugo"}},
                  {67, ""});
    auto c = compile_files(
        {brojac,
         dodaci,
         {"main.yugo", "func provjera() -> Bool { return Saray(v: 1.5) == Saray(v: 1.5) "
                       "}\nfunc main() {}"}});
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = first_error(*c);
    CHECK(c->sources.file(diagnostic.span.file).name == "main.yugo");
    bool labelled = false;
    for (const auto& label : diagnostic.labels) {
        labelled |= label.message == "conditional conformance declared here" &&
                    c->sources.file(label.span.file).name == "dodaci.yugo";
    }
    CHECK(labelled);
}
