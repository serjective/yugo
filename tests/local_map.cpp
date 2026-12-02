#include "concurrency_support.h"

using namespace yugo;

TEST_CASE("local maps remove colliding keys and iterate surviving entries",
          "[local-map][regions][collections]") {
    concurrency_test::execute(R"(
import core
struct Bosna: core.Hashable {
    let broj: Int
    func equals(_ drugi: borrowing Self) -> Bool { return self.broj == drugi.broj }
    func hash_into(_ stanje: inout core.Hasher) { stanje.combine_uint(67) }
}
func main() -> Int {
    let drina = core.region()
    var mapa = drina.map<Bosna, Int>()
    assert(mapa.is_empty())
    assert(mapa.remove(Bosna(broj: 0)) == nil)
    var ukupno = 0
    for _unos in mapa.entries() { ukupno += 1 }
    assert(ukupno == 0)
    for broj in 0..<97 { mapa.insert(Bosna(broj: broj), broj + 67) }
    for broj in 0..<49 {
        guard let unos = mapa.remove(Bosna(broj: broj * 2)) else { return 1 }
        assert(unos.0.broj == broj * 2 && unos.1 == broj * 2 + 67)
    }
    assert(mapa.count() == 48)
    for broj in 0..<97 {
        assert(mapa.contains(Bosna(broj: broj)) == (broj % 2 != 0))
    }
    for broj in 0..<49 { mapa.insert(Bosna(broj: broj * 2), broj) }
    mapa.insert(Bosna(broj: 3), 67)
    var vidjeno = [false; 97]
    for unos in mapa.entries() {
        let broj = unos.key().pointee.broj
        assert(!vidjeno[broj])
        vidjeno[broj] = true
        assert(unos.value().pointee == (if broj == 3 { 67 } else {
            if broj % 2 == 0 { broj / 2 } else { broj + 67 }
        }))
        ukupno += 1
    }
    assert(ukupno == 97)
    var kursor = -1
    if case .some(_) = mapa.next_entry(&kursor) { return 2 }
    kursor = Int.max_value
    if case .some(_) = mapa.next_entry(&kursor) { return 3 }
    for broj in 0..<97 { let izvadjen = mapa.remove(Bosna(broj: broj)); drop(izvadjen) }
    assert(mapa.is_empty())
    mapa.insert(Bosna(broj: 67), 67)
    for unos in mapa.entries() { return unos.value().pointee }
    return 0
}
)");
}

TEST_CASE("fixed region maps reuse storage during deletion churn",
          "[local-map][regions][collections]") {
    concurrency_test::execute(R"(
import core
func main() -> Int {
    var kamen: [UInt; 512] = [0; 512]
    region drina(over: &kamen) {
        guard case .some(var mapa) = drina.handle().try_map_seeded<Int, Int>(
            capacity: 96, seed: core.HashSeed(low: 67, high: 7)) else { return 1 }
        var vidjeno = [false; 127]
        var vrednosti = [0; 127]
        var slucaj: UInt = 67
        for korak in 0..<2000 {
            slucaj = slucaj &* 1664525 &+ 1013904223
            let broj = Int((slucaj >> 8) % 127)
            if vidjeno[broj] {
                guard let unos = mapa.remove(broj) else { return 2 }
                assert(unos.0 == broj && unos.1 == vrednosti[broj])
                vidjeno[broj] = false
            } else if mapa.count() < 96 {
                switch mapa.try_insert(broj, korak) {
                case .ok(_): {}
                case .err(_): return 3
                }
                vidjeno[broj] = true
                vrednosti[broj] = korak
            }
            assert(mapa.capacity() == 96)
        }
        var ukupno = 0
        for broj in 0..<127 {
            assert(mapa.contains(broj) == vidjeno[broj])
            if vidjeno[broj] {
                guard let vrednost = mapa.get(broj) else { return 4 }
                assert(vrednost.pointee == vrednosti[broj])
                ukupno += 1
            }
        }
        var obidjeno = 0
        for unos in mapa.entries() {
            assert(vidjeno[unos.key().pointee])
            assert(unos.value().pointee == vrednosti[unos.key().pointee])
            obidjeno += 1
        }
        assert(ukupno == mapa.count() && obidjeno == ukupno)
    }
    return 67
}
)");
}

TEST_CASE("local map removal transfers ownership and cleans each payload once",
          "[local-map][regions][ownership]") {
    concurrency_test::execute(R"(
import core
var kljucevi: Int = 0
var vrednosti: Int = 0
struct Bosna: core.Hashable {
    let broj: Int
    func equals(_ drugi: borrowing Self) -> Bool { return self.broj == drugi.broj }
    func hash_into(_ stanje: inout core.Hasher) { stanje.combine_uint(67) }
    deinit { unsafe { kljucevi += 1 } }
}
@align(128) struct Edirne {
    let broj: Int
    let podaci: core.Buffer<Int>
    deinit { unsafe { vrednosti += 1 } }
}
func edirne(_ broj: Int) -> Edirne {
    var podaci = core.buffer<Int>(capacity: 1)
    podaci.append(broj)
    return Edirne(broj: broj, podaci: consume podaci)
}
func mostar() {
    let drina = core.region()
    var mapa = drina.map<Bosna, Edirne>(capacity: 48)
    for broj in 0..<48 { mapa.insert(Bosna(broj: broj), edirne(broj)) }
    for broj in 0..<24 {
        let kljuc = Bosna(broj: broj)
        guard let unos = mapa.remove(kljuc) else { return }
        let (stari, vrednost) = consume unos
        assert(stari.broj == broj && vrednost.broj == broj)
        assert(vrednost.podaci[0] == broj)
        if case .some(_) = mapa.remove(kljuc) { assert(false) }
    }
    for broj in 0..<24 { mapa.insert(Bosna(broj: broj), edirne(broj + 67)) }
    mapa.insert(Bosna(broj: 39), edirne(67))
    var ukupno = 0
    for unos in mapa.entries() {
        assert(unos.value().pointee.broj >= 20)
        assert(unos.value().pointee.podaci[0] == unos.value().pointee.broj)
        ukupno += 1
    }
    assert(ukupno == 48)
}

func main() -> Int {
    mostar()
    unsafe { assert(kljucevi == 97 && vrednosti == 73) }
    return 67
}
)");
}

TEST_CASE("local map removal handles zero sized values and preserves failed growth",
          "[local-map][regions][ownership]") {
    concurrency_test::execute(R"(
import core
var prazni: Int = 0
struct Bosna: core.Hashable {}
struct Prazno { deinit { unsafe { prazni += 1 } } }
func main() -> Int {
    {
        let drina = core.region()
        var mapa = drina.map<Int, Prazno>()
        for broj in 0..<48 { mapa.insert(broj, Prazno()) }
        for broj in 0..<24 {
            guard let _unos = mapa.remove(broj) else { return 1 }
        }
        var ukupno = 0
        for _unos in mapa.entries() { ukupno += 1 }
        assert(ukupno == 24)
        var kljucevi = drina.map<Bosna, Int>()
        kljucevi.insert(Bosna(), 67)
        guard let unos = kljucevi.remove(Bosna()) else { return 2 }
        assert(unos.1 == 67 && kljucevi.is_empty())
    }
    unsafe { assert(prazni == 48) }
    var kamen: [UInt; 48] = [0; 48]
    region drina(over: &kamen) {
        var mapa = drina.handle().map<Int, Int>(capacity: 6)
        for broj in 0..<6 { mapa.insert(broj, broj + 67) }
        switch mapa.try_insert(6, 73) {
        case .ok(_): return 3
        case .err(let par): assert(par.0 == 6 && par.1 == 73)
        }
        assert(mapa.count() == 6 && !mapa.contains(6))
        for broj in 0..<6 {
            guard let vrednost = mapa.get(broj) else { return 4 }
            assert(vrednost.pointee == broj + 67)
        }
        let izvadjen = mapa.remove(0)
        drop(izvadjen)
        mapa.insert(6, 73)
        assert(mapa.count() == 6 && mapa.contains(6))
    }
    return 67
}
)");
}

TEST_CASE("local map entries retain storage and support scoped values",
          "[local-map][regions][iteration][borrowing]") {
    concurrency_test::execute(R"(
import core
struct Kale { let broj: Int }
func mostar(_ drina: borrowing core.Region) -> Local<Kale> from drina {
    var mapa = drina.map<Int, Local<Kale>>()
    mapa.insert(7, drina.new(Kale(broj: 67)))
    {
        var kursor = mapa.entries()
        {
            guard let unos = kursor.next() else { return drina.new(Kale(broj: 0)) }
            assert(unos.key().pointee == 7)
            assert(unos.value().pointee.pointee.broj == 67)
        }
        if case .some(_) = kursor.next() { return drina.new(Kale(broj: 0)) }
    }
    guard let izvadjen = mapa.remove(7) else { return drina.new(Kale(broj: 0)) }
    let (_, kale) = consume izvadjen
    drop(mapa)
    return consume kale
}
func main() -> Int {
    let drina = core.region()
    let kale = mostar(drina)
    var mapa = drina.map<Int, Int>()
    mapa.insert(60, 60)
    mapa.insert(7, 7)
    var ukupno = 0
    for unos in mapa.entries().enumerate() { ukupno += unos.1.value().pointee }
    assert(ukupno == 67)
    for _unos in mapa.entries() { break }
    mapa.insert(1, 1)
    return kale.pointee.broj
}
)");
}

TEST_CASE("local map borrows prevent invalidation of live entries and iterators",
          "[local-map][regions][borrowing][diagnostics]") {
    const std::string uvod = R"(import core
struct Kale { let broj: Int; deinit { print(self.broj) } }
func main() -> Int {
    var drina = core.region()
    var mapa = drina.map<Int, Kale>()
    mapa.insert(7, Kale(broj: 67))
)";
    for (const auto& telo : {
             "let kursor = mapa.entries(); mapa.insert(8, Kale(broj: 60)); "
             "for unos in consume kursor { return unos.value().pointee.broj }",
             "let kursor = mapa.entries(); drop(mapa); "
             "for unos in consume kursor { return unos.value().pointee.broj }",
             "var kursor = mapa.entries(); guard let unos = kursor.next() else { return 1 }; "
             "drop(kursor); let izvadjen = mapa.remove(7); drop(izvadjen); return "
             "unos.value().pointee.broj",
             "var kursor = mapa.entries(); guard let unos = kursor.next() else { return 1 }; "
             "drop(kursor); drina.reset(); return unos.key().pointee",
             "for unos in mapa.entries() { mapa.insert(8, Kale(broj: 60)); return "
             "unos.value().pointee.broj }",
             "var kursor = mapa.entries(); guard let unos = kursor.next() else { return 1 }; "
             "let sledeci = kursor.next(); return unos.value().pointee.broj",
         }) {
        INFO(telo);
        for (bool provera : {true, false}) {
            auto beograd = concurrency_test::compile(uvod + telo + "\nreturn 0\n}", provera);
            INFO(beograd->diagnostics.render_text(beograd->sources));
            REQUIRE(beograd->ok() == !provera);
            if (provera) {
                CHECK(beograd->diagnostics.all().front().code == "E0211");
            }
        }
    }
}
