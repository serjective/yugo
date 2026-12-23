#include "collection_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes subscript_errors(const std::string& source, bool checking = true) {
    auto c = collection_test::compile_source(source, checking);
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

TEST_CASE("collections read and write through subscripts", "[subscripts]") {
    collection_test::execute(R"(
import core
func main() -> Int {
    let niz = core.array_from([60, 7, 0])
    var bafer = core.buffer_from([1, 2, 3])
    bafer[0] = 10
    bafer[1] += 5
    bafer[2] *= niz[1]
    var red = core.deque_from([6, 7])
    red.push_front(0)
    red[0] = red[1] + red[2]
    let i = u8(2)
    let r = borrow bafer[1]
    assert(bafer[0] == 10 && r.pointee == 7 && bafer[i] == 21 && red[0] == 13)
    return niz[0] + niz[1] + bafer[0] - bafer[1] - red[0] + 10
}
)");
}

TEST_CASE("subscript writes evaluate the right side before the access", "[subscripts]") {
    collection_test::execute(R"(
import core
struct Kesa: core.Add, core.AddAssign {
    var zlatnici: Int
    func add(_ other: borrowing Self) -> Self { return Kesa(zlatnici: self.zlatnici + other.zlatnici) }
    mutating func add_assign(_ other: borrowing Self) { self.zlatnici += other.zlatnici }
}
func main() -> Int {
    var b = core.buffer_from([1, 2, 3, 4])
    b[0] = b[1]
    b[b.count() - 1] = b[0] + b.count()
    b[1] += b[2]
    b[2] += b.count()
    var kese = core.buffer_from([Kesa(zlatnici: 60), Kesa(zlatnici: 7)])
    kese[0] += kese[1]
    kese[1] = kese[0] + kese[1]
    assert(b[0] == 2 && b[1] == 5 && b[2] == 7 && b[3] == 6)
    return kese[0].zlatnici + kese[1].zlatnici - 74 + b[2] - b[1] - 2
}
)");
}

TEST_CASE("subscripts compose with fields, nesting, methods and inout", "[subscripts]") {
    collection_test::execute(R"(
import core
struct Kamen {
    var tezina: Int
    mutating func dodaj(_ kg: Int) { self.tezina += kg }
}
func udvostruci(_ value: inout Int, _ faktor: Int) { value *= faktor }
func main() -> Int {
    var kamenje = core.buffer_from([Kamen(tezina: 1), Kamen(tezina: 2)])
    kamenje[0].tezina = 30
    kamenje[1].dodaj(kamenje.count())
    var mreza = core.buffer<core.Buffer<Int>>(capacity: 0)
    mreza.append(core.buffer_from([1, 2]))
    mreza.append(core.buffer_from([3, 4]))
    mreza[1][0] = 10
    mreza[0][1] += mreza[1][0]
    udvostruci(&mreza[1][1], mreza.count())
    let m = inout kamenje[0]
    m.pointee.tezina += 30
    for vrijednost in inout mreza[0] {
        vrijednost.pointee += 1
    }
    return kamenje[0].tezina + kamenje[1].tezina - mreza[0][1] + mreza[1][1] + mreza[0][0] + 6
}
)");
}

TEST_CASE("user collections and generic code use subscripts", "[subscripts]") {
    collection_test::execute(R"(
import core
import builtin
struct Rafovi: core.MutableIndexedCollection {
    typealias Element = Int
    var police: [Int; 4]
    func count() -> Int { return 4 }
    func at(_ index: Int) -> Ref<Int> from self {
        if index < 0 || index >= 4 { builtin.trap("rafovi index out of bounds") }
        return borrow self.police[index]
    }
    mutating func at_mut(_ index: Int) -> MutRef<Int> from self {
        if index < 0 || index >= 4 { builtin.trap("rafovi index out of bounds") }
        return inout self.police[index]
    }
}
func zbir<C: core.IndexedCollection>(_ c: borrowing C) -> Int where C.Element == Int {
    var ukupno = 0
    for i in 0..<c.count() {
        ukupno += c[i]
    }
    return ukupno
}
func postavi<C: core.MutableIndexedCollection>(_ c: inout C, _ value: C.Element) where C.Element: Copyable {
    for i in 0..<c.count() {
        c[i] = value
    }
}
func main() -> Int {
    var rafovi = Rafovi(police: [1, 2, 3, 4])
    rafovi[3] = 60
    var bafer = core.buffer_from([0, 0])
    postavi(&bafer, 3)
    return zbir(rafovi) + zbir(bafer) - 6 - 6 + 7
}
)");
}

TEST_CASE("subscripts trap out of bounds", "[subscripts]") {
    auto c = collection_test::compile_source(R"(
import core
func main() -> Int {
    var bafer = core.buffer_from([1, 2])
    let i = 2
    bafer[i] = 67
    return bafer[0]
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK_FALSE(result.ok());
    CHECK(result.error.find("out of bounds") != std::string::npos);
}

TEST_CASE("subscript diagnostics", "[subscripts][diagnostics]") {
    auto c = collection_test::compile_source(R"(import core
func main() { let niz = core.array_from([1, 2]); niz[0] = 67 }
)");
    REQUIRE_FALSE(c->ok());
    CHECK(first_diagnostic(*c).code == "E0206");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{
              "'core.Array<i64>' does not support assignment through subscripts: it does not "
              "conform to core.MutableIndexedCollection",
              "a core.Array is immutable; copy it into a core.Buffer with core.copy_to_buffer to "
              "change its elements"});
    CHECK(subscript_errors(R"(import core
func main() { let b = core.buffer_from([1, 2]); b[0] = 67 }
)") == Codes{{"E0206", "b[0]"}});
    c = collection_test::compile_source(R"(import core
struct Tacka { let x: Int }
func main() { let t = Tacka(x: 1); let x = t[0] }
)");
    CHECK(first_diagnostic(*c).message == "'Main.Tacka' cannot be indexed");
    c = collection_test::compile_source(R"(import core
func main() { let b = core.buffer_from([1, 2]); let r = borrow b; let x = r[0] }
)");
    CHECK(first_diagnostic(*c).notes.back() == "index the referenced collection: 'r.pointee[i]'");
    c = collection_test::compile_source(R"(import core
func f<C>(_ c: borrowing C) -> Int { return c[0] }
)");
    CHECK(first_diagnostic(*c).notes.back() ==
          "add 'C: core.IndexedCollection' to its generic parameter");
    CHECK(subscript_errors(R"(import core
noncopyable struct Kamen { let tezina: Int }
func main() { var b = core.buffer<Kamen>(capacity: 1); b.append(Kamen(tezina: 1)); let k = b[0] }
)")
              .front()
              .first == "E0220");
    CHECK(subscript_errors(R"(import core
func main() { var b = core.buffer_from([1, 2]); core.swap(&b[0], &b[1]) }
)")
              .front()
              .first == "E0211");
    CHECK(subscript_errors(R"(import core
func main() { var b = core.buffer_from([1, 2]); core.swap(&b[0], &b[1]) }
)",
                           false)
              .empty());
    CHECK(subscript_errors(R"(import core
const x = core.array_from([1])[0]
)")
              .front()
              .first == "E0351");
}

TEST_CASE("contiguous collections slice into spans", "[subscripts][slicing]") {
    collection_test::execute(R"(
import core
func main() -> Int {
    let niz = core.array_from([1, 2, 60, 7, 0])
    var bafer = core.buffer_from([5, 6, 7, 8])
    let sredina = niz[2..<4]
    let rep = niz[3...]
    let pocetak = bafer[..<2]
    var zbir = 0
    for x in borrow sredina {
        zbir += x.pointee
    }
    let prvi = pocetak[0] + rep.count
    let pisanje = inout bafer[1...2]
    pisanje[0] = 0
    pisanje[1] = 0
    core.swap_at(bafer.mutable_span(), 0, 3)
    core.swap_at(bafer.mutable_span(), 1, 1)
    assert(bafer[0] == 8 && bafer[1] == 0 && bafer[2] == 0 && bafer[3] == 5)
    return zbir + prvi - 7
}
)");
    CHECK(subscript_errors(R"(import core
func main() { let red = core.deque_from([1, 2]); let s = red[0..<1] }
)") == Codes{{"E0245", "red[0..<1]"}});
    CHECK(subscript_errors(R"(import core
func main() { let s = core.buffer_from([1, 2])[0..<1] }
)") == Codes{{"E0245", "core.buffer_from([1, 2])"}});
    auto c = collection_test::compile_source(R"(import core
func main() { var niz = core.array_from([1, 2]); let s = inout niz[0..<1] }
)");
    REQUIRE_FALSE(c->ok());
    CHECK(first_diagnostic(*c).code == "E0206");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{
              "'core.Array<i64>' does not conform to core.MutableContiguousCollection"});
    auto trapped = collection_test::compile_source(R"(import core
func main() -> Int { var b = core.buffer_from([1, 2]); core.swap_at(b.mutable_span(), 0, 2); return 0 }
)");
    REQUIRE(trapped->ok());
    CHECK(mir::interpret(trapped->module).error == "swap_at index out of bounds");
}

TEST_CASE("mutating receivers are accessed after the arguments", "[subscripts][borrowing]") {
    collection_test::execute(R"(
import core
struct Torba { var stvari: core.Buffer<Int> }
func main() -> Int {
    var b = core.buffer_from([60])
    b.append(b.count())
    b.append(b[0])
    var t = Torba(stvari: core.buffer_from([1]))
    t.stvari.append(t.stvari.count())
    var mreza = core.buffer<core.Buffer<Int>>(capacity: 0)
    mreza.append(core.buffer_from([1]))
    mreza[0].append(mreza.count())
    return b[0] + b[1] + b[2] - 60 + t.stvari[1] + mreza[0][1] + 4
}
)");
}

TEST_CASE("keyed subscripts read and update through HashMap", "[subscripts]") {
    collection_test::execute(R"(
import core
func udvostruci(_ value: inout Int, _ dodatak: Int) { value = value * 2 + dodatak }
func main() -> Int {
    var gradovi = core.hash_map<StaticString, Int>(capacity: 0)
    let _ = gradovi.insert("Beograd", 30)
    let _ = gradovi.insert("Ankara", 3)
    gradovi["Ankara"] += 2
    udvostruci(&gradovi["Beograd"], 0)
    let ankara = borrow gradovi["Ankara"]
    assert(ankara.pointee == 5)
    // Keyed then positional: the map's value is a buffer.
    var brojac = core.hash_map<Int, core.Buffer<Int>>(capacity: 0)
    let _ = brojac.insert(1, core.buffer_from([0]))
    brojac[1].append(2)
    brojac[1][0] = 30
    brojac[1][0] += brojac[1][1]
    return gradovi["Beograd"] + gradovi["Ankara"] + brojac[1][1] + brojac[1][0] - 32 +
        gradovi.count() - 2
}
)");
}

TEST_CASE("keyed subscripts trap on missing keys", "[subscripts]") {
    for (const char* access : {"let x = m[\"Izmir\"]", "m[\"Izmir\"].vijek += vrijednost()",
                               "dodaj(&m[\"Izmir\"])", "m[\"Izmir\"].vijek = vrijednost()"}) {
        auto c = collection_test::compile_source(std::string(R"(
import core
struct Tvrdjava { var vijek: Int }
func vrijednost() -> Int { print(67); return 67 }
func dodaj(_ t: inout Tvrdjava) { t.vijek += 1 }
func main() {
    var m = core.hash_map<StaticString, Tvrdjava>(capacity: 0)
    let _ = m.insert("Beograd", Tvrdjava(vijek: 15))
    )") + access + "\n}\n");
        INFO(access);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK(result.error == "hash map key not found");
        if (std::string(access).find("vrijednost") != std::string::npos) {
            CHECK(result.output == "67\n");
        }
    }
}

TEST_CASE("keyed accesses evaluate keys before the right side", "[subscripts]") {
    auto source = R"(
import core
func kljuc(_ k: Int) -> Int { print(k); return k }
func main() -> Int {
    var m = core.hash_map<Int, Int>(capacity: 0)
    let _ = m.insert(1, 2)
    let _ = m.insert(2, 30)
    m[kljuc(1)] += kljuc(3)
    m[1] += m[1]
    // A Copyable key is read before the outer access begins.
    m[m[1] - 8] += m.count()
    return m[1] + m[2] + 25
}
)";
    collection_test::execute(source);
    auto c = collection_test::compile_source(source);
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).output == "1\n3\n");
}

TEST_CASE("keyed subscripts borrow noncopyable keys", "[subscripts][borrowing]") {
    collection_test::execute(R"(
import core
noncopyable struct Pasos: core.Hashable {
    let broj: Int
}
noncopyable struct Tvrdjava {
    var vijek: Int
    deinit { print(self.vijek) }
}
struct Granica {
    var mapa: core.HashMap<Pasos, Int>
    let pasos: Pasos
    mutating func prelaz() { self.mapa[self.pasos] += 1 }
}
func main() -> Int {
    var tvrdjave = core.hash_map<Pasos, Tvrdjava>(capacity: 0)
    let _ = tvrdjave.insert(Pasos(broj: 1), Tvrdjava(vijek: 15))
    let pasos = Pasos(broj: 1)
    tvrdjave[pasos].vijek += 30
    tvrdjave[Pasos(broj: 1)].vijek += 20
    let vijek = tvrdjave[pasos].vijek
    var granica = Granica(mapa: core.hash_map<Pasos, Int>(capacity: 0), pasos: Pasos(broj: 7))
    let _ = granica.mapa.insert(Pasos(broj: 7), 1)
    granica.prelaz()
    return vijek + granica.mapa[Pasos(broj: 7)] + pasos.broj - 1
}
)");
}

TEST_CASE("generic code uses keyed subscripts", "[subscripts][generics]") {
    collection_test::execute(R"(
import core
func zbir<M: core.KeyedCollection>(_ m: borrowing M, _ a: borrowing M.Key, _ b: borrowing M.Key) -> Int where M.Value == Int {
    return m[a] + m[b]
}
func povecaj<M: core.MutableKeyedCollection>(_ m: inout M, _ k: borrowing M.Key) where M.Value == Int {
    m[k] += 7
}
func main() -> Int {
    var gradovi = core.hash_map<StaticString, Int>(capacity: 0)
    let _ = gradovi.insert("Beograd", 30)
    let _ = gradovi.insert("Ankara", 30)
    povecaj(&gradovi, "Ankara")
    return zbir(gradovi, "Beograd", "Ankara")
}
)");
}

TEST_CASE("keyed subscripts take precedence over positional ones", "[subscripts]") {
    auto declarations = std::string(R"(
import core
import builtin
// Indexed by position for generic algorithms, by name for '[]'.
struct Imenik: core.IndexedCollection, core.MutableKeyedCollection {
    typealias Element = Int
    typealias Key = StaticString
    typealias Value = Int
    var brojevi: [Int; 2]
    func count() -> Int { return 2 }
    func at(_ index: Int) -> Ref<Int> from self { return borrow self.brojevi[index] }
    func at_key(_ key: borrowing StaticString) -> Ref<Int> from self {
        if key == "prvi" { return borrow self.brojevi[0] }
        return borrow self.brojevi[1]
    }
    mutating func at_key_mut(_ key: borrowing StaticString) -> MutRef<Int> from self {
        if key == "prvi" { return inout self.brojevi[0] }
        return inout self.brojevi[1]
    }
}
func prvi<C: core.IndexedCollection>(_ c: borrowing C) -> C.Element where C.Element: Copyable {
    return c[0]
}
)");
    collection_test::execute(declarations + R"(
func main() -> Int {
    var imenik = Imenik(brojevi: [30, 7])
    imenik["drugi"] += 30
    return imenik["prvi"] + imenik.at(1).pointee + prvi(imenik) - 30
}
)");
    auto c = collection_test::compile_source(declarations + R"(
func main() { let imenik = Imenik(brojevi: [30, 7]); let x = imenik[0] }
)");
    REQUIRE_FALSE(c->ok());
    CHECK(first_diagnostic(*c).message == "expected 'StaticString', found 'i64'");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"call 'at(_:)' for positional access; core.KeyedCollection "
                                   "takes precedence for '[]'"});
}

TEST_CASE("keyed subscript diagnostics", "[subscripts][diagnostics]") {
    CHECK(subscript_errors(R"(import core
func main() { let m = core.hash_map<Int, Int>(capacity: 0); m[1] += 67 }
)") == Codes{{"E0206", "m[1]"}});
    auto c = collection_test::compile_source(R"(import core
struct Popis: core.KeyedCollection {
    typealias Key = Int
    typealias Value = Int
    let broj: Int
    func at_key(_ key: borrowing Int) -> Ref<Int> from self { return borrow self.broj }
}
func main() { var p = Popis(broj: 1); p[1] += 67 }
)");
    REQUIRE_FALSE(c->ok());
    CHECK(first_diagnostic(*c).code == "E0206");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"'Main.Popis' does not support assignment through subscripts: "
                                   "it does not conform to core.MutableKeyedCollection"});
    c = collection_test::compile_source(R"(import core
func f<M: core.KeyedCollection>(_ m: inout M, _ k: borrowing M.Key) where M.Value == Int { m[k] += 1 }
)");
    CHECK(first_diagnostic(*c).notes.back() ==
          "add 'M: core.MutableKeyedCollection' to its generic parameter");
    c = collection_test::compile_source(R"(import core
func main() { let m = core.hash_map<Int, Int>(capacity: 0); let x = m["Ankara"] }
)");
    CHECK(first_diagnostic(*c).message == "expected 'i64', found 'StaticString'");
    CHECK(c->sources.text(first_diagnostic(*c).labels.front().span) == "m");
    CHECK(first_diagnostic(*c).labels.front().message ==
          "'core.HashMap<i64, i64>' is indexed by key (core.KeyedCollection)");
    c = collection_test::compile_source(R"(import core
func main() { let m = core.hash_map<i32, Int>(capacity: 0); let k: Int = 1; let x = m[k] }
)");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"numeric conversions must be explicit"});
    c = collection_test::compile_source(R"(import core
func main() { var m = core.hash_map<Int, Int>(capacity: 0); core.swap(&m[1], &m[2]) }
)");
    CHECK(first_diagnostic(*c).code == "E0211");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"each subscript passed inout calls at_key_mut, which borrows "
                                   "the whole 'm' until the call returns"});
    CHECK(subscript_errors(R"(import core
func main() { var m = core.hash_map<Int, Int>(capacity: 0); core.swap(&m[1], &m[2]) }
)",
                           false)
              .empty());
    c = collection_test::compile_source(R"(import core
func main() { var d = core.deque<Int>(capacity: 0); core.swap(&d[0], &d[1]) }
)");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"each subscript passed inout calls at_mut, which borrows the "
                                   "whole 'd' until the call returns"});
    c = collection_test::compile_source(R"(import core
func main() { var b = core.buffer_from([1, 2]); core.swap(&b[0], &b[1]) }
)");
    CHECK(first_diagnostic(*c).notes.back() ==
          "swap two elements with core.swap_at(b.mutable_span(), i, j)");
    CHECK(subscript_errors(R"(import core
const x = core.hash_map<Int, Int>(capacity: 0)[1]
)")
              .front()
              .first == "E0351");
    CHECK(subscript_errors(R"(import core
noncopyable struct Kamen { let tezina: Int }
func main() { let m = core.hash_map<Int, Kamen>(capacity: 0); let k = m[1] }
)")
              .front()
              .first == "E0220");
    c = collection_test::compile_source(R"(import core
func f<C>(_ c: borrowing C, _ k: StaticString) -> Int { return c[k] }
)");
    CHECK(first_diagnostic(*c).notes.back() ==
          "add 'C: core.KeyedCollection' to its generic parameter");
}

TEST_CASE("keyed assignment inserts or replaces", "[subscripts]") {
    auto source = R"(
import core
noncopyable struct Tvrdjava {
    var vijek: Int
    deinit { print(self.vijek) }
}
func kljuc(_ k: StaticString) -> StaticString { print(1); return k }
func vrijednost() -> Int { print(2); return 30 }
func main() -> Int {
    var gradovi = core.hash_map<StaticString, Int>(capacity: 0)
    gradovi["Beograd"] = 60
    gradovi["Ankara"] = 7
    gradovi["Ankara"] = 3
    // The key, then the value, then the exclusive access of the map.
    gradovi[kljuc("Izmir")] = vrijednost()
    gradovi["Izmir"] = gradovi.count()
    var tvrdjave = core.hash_map<Int, Tvrdjava>(capacity: 0)
    tvrdjave[1] = Tvrdjava(vijek: 15)
    tvrdjave[1] = Tvrdjava(vijek: 1)
    return gradovi["Beograd"] + gradovi["Ankara"] + gradovi["Izmir"] + tvrdjave[1].vijek - 4 +
        gradovi.count() + 1
}
)";
    collection_test::execute(source);
    auto c = collection_test::compile_source(source);
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).output == "1\n2\n15\n1\n");
}

TEST_CASE("keyed assignment moves keys and values", "[subscripts][borrowing]") {
    collection_test::execute(R"(
import core
noncopyable struct Pasos: core.Hashable {
    let broj: Int
}
func postavi<M: core.MutableKeyedCollection>(_ m: inout M, _ k: M.Key, _ v: M.Value) {
    m[consume k] = consume v
}
func main() -> Int {
    var m = core.hash_map<Pasos, Int>(capacity: 0)
    m[Pasos(broj: 1)] = 50
    let drugi = Pasos(broj: 2)
    m[consume drugi] = 7
    postavi(&m, Pasos(broj: 3), 10)
    return m[Pasos(broj: 1)] + m[Pasos(broj: 2)] + m[Pasos(broj: 3)]
}
)");
    auto c = collection_test::compile_source(R"(import core
noncopyable struct Pasos: core.Hashable { let broj: Int }
func main() { var m = core.hash_map<Pasos, Int>(capacity: 0); let p = Pasos(broj: 1); m[p] = 67 }
)");
    REQUIRE_FALSE(c->ok());
    CHECK(first_diagnostic(*c).code == "E0220");
    CHECK(c->sources.text(first_diagnostic(*c).span) == "p");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{
              "'c[k] = v' moves the key into core.MutableKeyedCollection.set_at_key; write "
              "'c[consume k] = v', or change an existing value in place ('c[k] += v', "
              "'c[k].field = v')"});
    CHECK(subscript_errors(R"(import core
func main() { let m = core.hash_map<Int, Int>(capacity: 0); m[1] = 67 }
)") == Codes{{"E0206", "m[1]"}});
}

TEST_CASE("multi-index subscripts use tuple keys", "[subscripts]") {
    collection_test::execute(R"(
import core
struct Mreza: core.MutableKeyedCollection {
    typealias Key = (Int, Int)
    typealias Value = Int
    var polja: [Int; 4]
    func at_key(_ key: borrowing (Int, Int)) -> Ref<Int> from self {
        return borrow self.polja[key.0 * 2 + key.1]
    }
    mutating func at_key_mut(_ key: borrowing (Int, Int)) -> MutRef<Int> from self {
        return inout self.polja[key.0 * 2 + key.1]
    }
}
struct Kocka: core.KeyedCollection {
    typealias Key = (Int, Int, Int)
    typealias Value = Int
    let polja: [Int; 8]
    func at_key(_ key: borrowing (Int, Int, Int)) -> Ref<Int> from self {
        return borrow self.polja[key.0 * 4 + key.1 * 2 + key.2]
    }
}
struct Ploca: core.MutableKeyedCollection {
    typealias Key = (u8, u8)
    typealias Value = u8
    var polja: [u8; 4]
    func at_key(_ key: borrowing (u8, u8)) -> Ref<u8> from self {
        return borrow self.polja[Int(key.0) * 2 + Int(key.1)]
    }
    mutating func at_key_mut(_ key: borrowing (u8, u8)) -> MutRef<u8> from self {
        return inout self.polja[Int(key.0) * 2 + Int(key.1)]
    }
}
func main() -> Int {
    // Mreza relies on the default set_at_key, which replaces the value at the key.
    var g = Mreza(polja: [0, 0, 0, 0])
    g[0, 1] = 60
    g[1, 1] += 7
    g[(1, 0)] = g[0, 1]
    let k = (1, 1)
    let kocka = Kocka(polja: [0, 1, 2, 3, 4, 5, 6, 7])
    var ploca = Ploca(polja: [0, 0, 0, 0])
    ploca[1, 0] = 2
    return g[0, 1] + g[k] + g[1, 0] - 60 + kocka[1, 1, 1] - 7 + Int(ploca[1, 0]) - 2
}
)");
}

TEST_CASE("multi-index diagnostics", "[subscripts][diagnostics][recovery]") {
    CHECK(subscript_errors(R"(import core
func main() { let a = [1, 2, 3]; let x = a[0..<2, 1]; let y = a[0, ] }
)") == Codes{{"E0101", "0..<2"}, {"E0101", "]"}});
    auto c = collection_test::compile_source(R"(import core
func main() { let a = [[1, 2], [3, 4]]; let x = a[0, 1] }
)");
    CHECK(first_diagnostic(*c).message ==
          "'[[i64; 2]; 2]' takes one integer index, found '(i64, i64)'");
    CHECK(c->sources.text(first_diagnostic(*c).span) == "0, 1");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"index nested arrays one level at a time: 'a[i][j]'"});
    c = collection_test::compile_source(R"(import core
func main() { let b = core.buffer_from([1, 2]); let x = b[0, 1] }
)");
    CHECK(first_diagnostic(*c).message ==
          "'core.Buffer<i64>' takes one integer index, found '(i64, i64)'");
    CHECK(first_diagnostic(*c).notes ==
          std::vector<std::string>{"a multi-index or key subscript requires core.KeyedCollection "
                                   "(Key, Value, at_key(_:))"});
    const std::string mreza = R"(import core
struct Mreza: core.KeyedCollection {
    typealias Key = (Int, Int)
    typealias Value = Int
    let polja: [Int; 4]
    func at_key(_ key: borrowing (Int, Int)) -> Ref<Int> from self { return borrow self.polja[0] }
}
)";
    for (const char* access : {"g[0]", "g[0, 1, 2]"}) {
        c = collection_test::compile_source(mreza +
                                            "func main() { let g = Mreza(polja: [0, 0, "
                                            "0, 0]); let x = " +
                                            access + " }\n");
        INFO(access);
        CHECK(first_diagnostic(*c).code == "E0203");
        CHECK(first_diagnostic(*c).notes ==
              std::vector<std::string>{"the key has 2 components: write 'g[i, j]'"});
    }
}

TEST_CASE("subscript loops agree in every profile", "[subscripts]") {
    collection_test::execute(R"(
import core
func napuni(_ n: Int) -> core.Buffer<Int> {
    var b = core.buffer<Int>(capacity: n)
    for i in 0..<n { b.append(i) }
    return consume b
}
func uvecaj(_ b: inout core.Buffer<Int>, _ korak: Int) {
    for i in 0..<b.count() { b[i] += korak }
}
func main() -> Int {
    var b = napuni(10)
    var zbir = 0
    for i in 0..<b.count() { zbir += b[i] }
    for i in 0..<b.count() { b[i] = b[i] * 2 }
    uvecaj(&b, 1)
    assert(zbir == 45 && b[9] == 19)
    // Appends and pops change the storage between reads of its header.
    for _ in 0..<5 { b.append(b[b.count() - 1] + 1) }
    assert(b.count() == 15 && b[14] == 24)
    assert(b.try_reserve(capacity: 1000))
    b[0] = b[b.count() - 1]
    var skinuto = 0
    while let vrijednost = b.pop() { skinuto += vrijednost }
    assert(b.count() == 0 && skinuto > 0)
    // Zero-sized elements, handles stored in elements, shared payloads, a wrapped deque.
    var prazni = core.buffer<()>(capacity: 3)
    for _ in 0..<3 { prazni.append(()) }
    let _ = prazni[2]
    var mreza = core.buffer<core.Buffer<Int>>(capacity: 2)
    mreza.append(napuni(3))
    mreza.append(napuni(4))
    mreza[1][3] += mreza[0][2]
    let dijeljeni = core.array_from([core.shared(30), core.shared(7)])
    var red = core.deque<Int>(capacity: 4)
    red.push_back(1)
    red.push_back(2)
    red.push_front(3)
    red.push_front(4)
    var redom = 0
    for i in 0..<red.count() { redom = redom * 10 + red[i] }
    assert(redom == 4312)
    var brojac = core.hash_map<Int, Int>(capacity: 0)
    for k in 0..<8 { brojac[k] = 0 }
    for i in 0..<64 { brojac[i % 8] += 1 }
    return mreza[1][3] + dijeljeni[0].pointee + dijeljeni[1].pointee + brojac[3] - 8 + 23 +
        prazni.count() - 3 + 2
}
)");
}

TEST_CASE("subscripts trap out of bounds in both profiles", "[subscripts]") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (
            auto [source, message] : std::vector<std::pair<std::string, std::string>>{
                {"var b = core.buffer_from([1, 2]); for i in 0...b.count() { b[i] += 1 }",
                 "span index out of bounds"},
                {"let a = core.array_from([1, 2]); var t = 0; for i in 0...a.count() { t += a[i] }",
                 "span index out of bounds"},
                {"let d = core.deque_from([1, 2]); var t = 0; for i in 0...d.count() { t += d[i] }",
                 "deque index out of bounds"}}) {
            INFO(source);
            auto c = collection_test::compile_source(
                "import core\nfunc main() { " + source + " }\n", true, profile);
            REQUIRE(c->ok());
            CHECK(mir::interpret(c->module).error.find(message) != std::string::npos);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto object = directory.path() / "kapija.o";
                auto binary = directory.path() / "kapija";
                auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                         {OutputKind::Object, optimization, true});
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                REQUIRE(run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o",
                                     binary.string()})
                            .ok());
                auto run = run_process({binary.string()});
                CHECK(run.exit_code == 101);
                CHECK(run.err.find(message) != std::string::npos);
            }
#endif
        }
    }
}

#ifdef YUGO_HAS_LLVM
namespace {
std::string function_ir(const std::string& ir, std::string_view symbol) {
    auto needle = "@" + std::string(symbol) + "(";
    for (size_t start = ir.find(needle); start != std::string::npos;
         start = ir.find(needle, start + 1)) {
        auto line = ir.rfind('\n', start);
        line = line == std::string::npos ? 0 : line + 1;
        if (ir.compare(line, 7, "define ") == 0) {
            return ir.substr(line, ir.find("\n}", start) - line);
        }
    }
    return {};
}
}

TEST_CASE("overlapping SIMD loads share a proven read span bound", "[subscripts][codegen][simd]") {
    const std::string source = R"(
import raw
import simd
@export("C", name: "mostar_par")
unsafe func par(_ bajti: *u8, _ duzina: Int, _ pocetak: Int) -> u32 {
    if duzina < 0 { return 0 }
    let red = raw.read_span(bajti, count: duzina)
    if red.count < 9 || pocetak < 0 || pocetak > red.count - 9 { return 0 }
    let lijevo = simd.load<u8, 8>(red, at: pocetak)
    let desno = simd.load<u8, 8>(red, at: pocetak + 1)
    var zbir = u32(0)
    for i in 0..<8 { zbir &+= u32(lijevo.lanes[i]) &* u32(desno.lanes[i]) }
    return zbir
}
func main() -> Int { return 0 }
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        auto c = collection_test::compile_source(source, true, profile);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto emitted =
            emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 2, true});
        REQUIRE(emitted.success);
        auto body = function_ir(emitted.bytes, "mostar_par");
        REQUIRE(body.find("load ") != std::string::npos);
        CHECK(body.find("@_yugo_rt_trap(") == std::string::npos);
    }
}

TEST_CASE("subscript loops compile to span loads", "[subscripts][codegen]") {
    auto c = collection_test::compile_source(R"(
import core
func napuni(_ n: Int) -> core.Buffer<Int> {
    var b = core.buffer<Int>(capacity: n)
    for i in 0..<n { b.append(i) }
    return consume b
}
@export("C", name: "zbir_bafera") func zbirBafera(_ n: Int) -> Int {
    let b = napuni(n)
    var total = 0
    for i in 0..<b.count() { total = total &+ b[i] }
    return total
}
@export("C", name: "uvecaj_bafer") func uvecajBafer(_ n: Int) -> Int {
    var b = napuni(n)
    for i in 0..<b.count() { b[i] = b[i] &+ 67 }
    return b[n - 1]
}
@export("C", name: "zbir_niza") func zbirNiza(_ n: Int) -> Int {
    let a = core.freeze(napuni(n))
    var total = 0
    for i in 0..<a.count() { total = total &+ a[i] }
    return total
}
func main() -> Int {
    var red = core.deque_from([1, 2])
    red[0] += 1
    var mapa = core.hash_map<Int, Int>(capacity: 0)
    mapa[1] = 5
    return zbirBafera(3) + uvecajBafer(1) - 64 + zbirNiza(12) + red[0] - 2 + mapa[1] - 5
}
)",
                                             true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emit = [&](unsigned optimization) {
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::LLVM, optimization, true});
        REQUIRE(emitted.success);
        return emitted.bytes;
    };
    auto unoptimized = emit(0);
    for (auto symbol :
         {"_yugo_rt_storage_data", "_yugo_rt_storage_count", "_yugo_rt_storage_capacity",
          "_yugo_rt_shared_payload", "_yugo_rt_unique_payload"}) {
        INFO(symbol);
        CHECK(unoptimized.find("@" + std::string(symbol) + "(") == std::string::npos);
    }
    CHECK(unoptimized.find("!\"yugo control\"") != std::string::npos);
    auto optimized = emit(2);
    for (auto symbol : {"zbir_bafera", "uvecaj_bafer", "zbir_niza"}) {
        INFO(symbol);
        auto body = function_ir(optimized, symbol);
        REQUIRE_FALSE(body.empty());
        CHECK(body.find("vector.body") != std::string::npos);
    }
}

TEST_CASE("collection loops compile to span loops", "[subscripts][codegen]") {
    auto c = collection_test::compile_source(R"(
import core
func napuni(_ n: Int) -> core.Buffer<Int> {
    var b = core.buffer<Int>(capacity: n)
    for i in 0..<n { b.append(i) }
    return consume b
}
@export("C", name: "zbir_petlje") func zbirPetlje(_ n: Int) -> Int {
    let b = napuni(n)
    var total = 0
    for broj in b { total = total &+ broj }
    return total
}
@export("C", name: "uvecaj_petljom") func uvecajPetljom(_ n: Int) -> Int {
    var b = napuni(n)
    for broj in inout b { *broj = *broj &+ 67 }
    return b[n - 1]
}
@export("C", name: "zbir_niza_petljom") func zbirNizaPetljom(_ n: Int) -> Int {
    let a = core.freeze(napuni(n))
    var total = 0
    for broj in borrow a { total = total &+ *broj }
    return total
}
func main() -> Int {
    return zbirPetlje(3) + uvecajPetljom(1) - 64 + zbirNizaPetljom(12) - 66
}
)",
                                             true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emit = [&](unsigned optimization) {
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::LLVM, optimization, true});
        REQUIRE(emitted.success);
        return emitted.bytes;
    };
    auto unoptimized = emit(0);
    auto optimized = emit(2);
    for (auto symbol : {"zbir_petlje", "uvecaj_petljom", "zbir_niza_petljom"}) {
        INFO(symbol);
        auto body = function_ir(unoptimized, symbol);
        REQUIRE_FALSE(body.empty());
        CHECK(body.find("make_cursor") == std::string::npos);
        CHECK(body.find("_next") == std::string::npos);
        CHECK(function_ir(optimized, symbol).find("vector.body") != std::string::npos);
    }
}
#endif
