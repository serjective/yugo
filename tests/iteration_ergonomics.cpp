#include "concurrency_support.h"

using namespace yugo;

TEST_CASE("copied loops preserve sources and bind mutable local values",
          "[ergonomics][iteration]") {
    collection_test::execute(R"(
import core
func sarajevo(_ bosna: ReadSpan<Int>) -> Int {
    var zbir = 0
    for broj in bosna { zbir += broj }
    return zbir
}
func skopje<C: core.Iterable>(_ niz: borrowing C) -> Int where C.Element == Int {
    var zbir = 0
    for broj in niz { zbir += broj }
    return zbir
}
func main() -> Int {
    var belgrade = [60, 7]
    for var broj in belgrade { broj += 1; assert(broj > 7) }
    assert(belgrade[0] == 60)
    assert(sarajevo(core.read_span(belgrade)) == 67)
    var zbir = 0
    for broj in core.read_span(belgrade) { zbir += broj }
    assert(zbir == 67)
    for broj in borrow core.read_span(belgrade) { assert(*broj > 0) }
    for broj in inout core.write_span(&belgrade) { *broj += 1 }
    for broj in belgrade[0..<1] { assert(broj == 61) }
    assert(skopje(core.buffer_from([60, 7])) == 67)
    assert(skopje(core.deque_from([60, 7])) == 67)
    assert(skopje(core.array_from([60, 7])) == 67)
    assert(skopje(core.hash_set_from([60, 7])) == 67)
    var krug = 0
    for var nis in 0..<3 { nis = 67; krug += 1; assert(nis == 67) }
    assert(krug == 3)
    let prazno: [Int; 0] = []
    for _ in prazno { assert(false) }
    return 67
}
)");
}

TEST_CASE("loop tuples follow each ownership mode", "[ergonomics][iteration]") {
    collection_test::execute(R"(
import core
struct Kapi { let broj: Int; deinit {} }
func main() -> Int {
    var parovi = [(60, (7, 0))]
    for (kotor) in [67] { assert(kotor == 67) }
    for (kotor,) in [(67,)] { assert(kotor == 67) }
    for () in [()] {}
    for (nis, (izmir, _)) in parovi { assert(nis + izmir == 67) }
    for let (nis, (izmir, _)) in borrow parovi { assert(*nis + *izmir == 67) }
    for (nis, (izmir, _)) in inout parovi { *nis += 1; *izmir -= 1 }
    for var (nis, (izmir, _)) in parovi { nis -= 1; izmir += 1; assert(nis == 60 && izmir == 7) }
    for (nis, (izmir, _)) in consume parovi { assert(nis == 61 && izmir == 6) }
    let vlasnici = [(Kapi(broj: 67), Kapi(broj: 7))]
    for (kapija, _) in consume vlasnici { assert(kapija.broj == 67) }
    var gradovi = core.hash_map<Int, Int>(capacity: 0)
    gradovi[60] = 7
    for (kljuc, broj) in gradovi { assert(kljuc + broj == 67) }
    for (kljuc, broj) in borrow gradovi { assert(*kljuc + *broj == 67) }
    assert(gradovi[60] == 7)
    return 67
}
)");
}

TEST_CASE("safe dereference has the pointee permissions", "[ergonomics][pointers]") {
    collection_test::execute(R"(
import core
struct Grad { var broj: Int; mutating func dodaj() { self.broj += 1 } }
func sarajevo(_ grad: Ref<Grad>) -> Int { return (*grad).broj }
func main() -> Int {
    var belgrade = Grad(broj: 60)
    let pogled = inout belgrade
    (*pogled).dodaj()
    *pogled = Grad(broj: 67)
    assert(sarajevo(borrow belgrade) == 67)
    var istanbul = core.unique(Grad(broj: 60))
    (*istanbul).dodaj()
    assert((*istanbul).broj == 61)
    let kopija = *istanbul
    (*istanbul).broj = 67
    assert(kopija.broj == 61)
    let ankara = core.shared(67)
    assert(*ankara == 67)
    return 67
}
)");
}

TEST_CASE("iteration ergonomics reject implicit moves and invalid bindings",
          "[ergonomics][iteration][diagnostics]") {
    const std::vector<std::pair<std::string, std::string>> cases{
        {"struct Nis { deinit {} } func kotor(_ nis: borrowing [Nis; 1]) { for mostar in nis {} }",
         "E0220"},
        {"func kotor<T>(_ nis: borrowing [T; 1]) { for mostar in nis {} }", "E0220"},
        {"struct Nis { deinit {} } func kotor(_ nis: borrowing [(Int, Nis); 1]) { "
         "for (mostar, _) in nis {} }",
         "E0220"},
        {"struct Nis { deinit {} } func kotor(_ nis: borrowing [Nis; 1]) { for _ in nis {} }",
         "E0220"},
        {"func kotor() { for (nis, izmir) in [67] {} }", "E0223"},
        {"func kotor() { for (nis, izmir) in 0..<3 {} }", "E0223"},
        {"func kotor() { const for var nis in 0..<3 {} }", "E0352"},
        {"@verify func kotor() { for var nis in 0..<3 {} }", "E0400"},
        {"func kotor() { for (let nis, var izmir) in [(60, 7)] {} }", "E0223"},
        {"func kotor(_ nis: Ref<Int>) { *nis = 67 }", "E0206"},
        {"func kotor(_ nis: Shared<Int>) { *nis = 67 }", "E0206"},
        {"func kotor(_ nis: Int) { let izmir = *nis }", "E0203"},
        {"func kotor(_ nis: *Int) { let izmir = *nis }", "E0210"},
        {"func kotor(_ nis: Unique<Int>) { let izmir = consume *nis }", "E0220"},
        {"func kotor() -> yields Int { yield 67 } func main() { let ankara = kotor(); for mostar "
         "in ankara {} }",
         "E0258"},
    };
    for (const auto& [source, code] : cases) {
        for (bool checking : {true, false}) {
            auto c = collection_test::compile_source("import core\n" + source, checking);
            INFO(source);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            REQUIRE_FALSE(c->diagnostics.all().empty());
            CHECK(c->diagnostics.all()[0].code == code);
        }
    }
}

TEST_CASE("iteration sources and copied owners have scoped cleanup", "[ergonomics][iteration]") {
    collection_test::execute(R"(
import core
var mostar_drops: Int = 0
struct Kapija { let broj: Int; deinit { unsafe { mostar_drops += 1 } } }
func sarajevo(_ pozivi: inout Int) -> core.Buffer<Int> {
    pozivi += 1
    return core.buffer_from([60, 7])
}
func nis() -> Int? {
    for kapija in core.array_from([core.shared(Kapija(broj: 67)), core.shared(Kapija(broj: 7))]) {
        assert((*kapija).broj == 67)
        let kraj: Int? = nil
        let _ = kraj?
    }
    return .some(0)
}
func main() -> Int {
    var pozivi = 0
    var zbir = 0
    for broj in sarajevo(&pozivi) { zbir += broj }
    assert(pozivi == 1 && zbir == 67)
    for broj in sarajevo(&pozivi).span() { assert(broj > 0) }
    assert(pozivi == 2)
    for pogled in borrow sarajevo(&pozivi).span() { assert(*pogled > 0); break }
    assert(pozivi == 3)
    let izmir = 67
    var pogledi = core.buffer<Ref<Int>>(capacity: 1)
    pogledi.append(borrow izmir)
    for pogled in pogledi.span() { assert(*pogled == 67) }
    let kraj = nis()
    assert(kraj == nil)
    unsafe { assert(mostar_drops == 2) }
    spolja: for (prvi, drugi) in [(60, 7), (1, 2)] {
        for _ in [0] {
            assert(prvi + drugi == 67)
            break spolja
        }
    }
    var krug = 0
    spolja: for var (prvi, drugi) in [(60, 7), (7, 60)] {
        prvi += drugi
        krug += 1
        for _ in [0] { assert(prvi == 67); continue spolja }
    }
    assert(krug == 2)
    return 67
}
)");
}

TEST_CASE("standard contiguous collections iterate their spans", "[ergonomics][iteration]") {
    collection_test::execute(R"(
import core
import bare
var ohrid_drops: Int = 0
struct Kapija { let broj: Int; deinit { unsafe { ohrid_drops += 1 } } }
noncopyable struct Kula { var visina: Int }
struct Unazad: core.ContiguousCollection, core.Iterable {
    typealias Element = Int
    typealias Cursor = Int
    let brojevi: [Int; 3]
    func count() -> Int { return 3 }
    func at(_ index: Int) -> Ref<Int> from self { return borrow self.brojevi[index] }
    func span() -> ReadSpan<Int> from self { return core.read_span(self.brojevi) }
    func make_cursor() -> Int { return 3 }
    func next(_ cursor: inout Int) -> Optional<Ref<Int>> from self {
        if cursor <= 0 { return .none }
        cursor -= 1
        return .some(self.at(cursor))
    }
}
func sarajevo(_ pozivi: inout Int) -> core.Buffer<Int> {
    pozivi += 1
    return core.buffer_from([60, 7])
}
func main() -> Int {
    var bafer = core.buffer_from([1, 2, 3, 4])
    var redom = 0
    for broj in bafer { redom = redom * 10 + broj }
    assert(redom == 1234)
    for broj in inout bafer { *broj *= 2 }
    var zbir = 0
    for broj in borrow bafer { zbir += *broj }
    assert(zbir == 20)
    var pozivi = 0
    zbir = 0
    for broj in sarajevo(&pozivi) { zbir += broj }
    assert(pozivi == 1 && zbir == 67)
    let prazan = core.buffer<Int>(capacity: 0)
    for _ in prazan { assert(false) }
    var parovi = 0
    spolja: for a in bafer {
        for b in bafer {
            if b > a { continue spolja }
            if a > 6 { break spolja }
            parovi += 1
        }
    }
    assert(parovi == 6)
    zbir = 0
    for broj in core.array_from([60, 7]) { zbir += broj }
    assert(zbir == 67)
    let mesta = core.buffer_from([(60, "Ohrid"), (7, "Bitola")])
    zbir = 0
    for (broj, _) in mesta { zbir += broj }
    assert(zbir == 67)
    var kule = core.buffer<Kula>(capacity: 2)
    kule.append(Kula(visina: 59))
    kule.append(Kula(visina: 6))
    for kula in inout kule { kula.pointee.visina += 1 }
    zbir = 0
    for kula in borrow kule { zbir += kula.pointee.visina }
    assert(zbir == 67)
    let kapije = core.buffer_from([core.shared(Kapija(broj: 60)), core.shared(Kapija(broj: 7))])
    zbir = 0
    for kapija in kapije { zbir += (*kapija).broj }
    assert(zbir == 67)
    unsafe { assert(ohrid_drops == 0) }
    drop(kapije)
    unsafe { assert(ohrid_drops == 2) }
    var mali = bare.FixedVector<Int, 4>.empty()
    let _ = mali.push(6)
    let _ = mali.push(7)
    for broj in inout mali { *broj *= 10 }
    zbir = 0
    for broj in mali { zbir += broj }
    assert(zbir == 130)
    redom = 0
    for broj in Unazad(brojevi: [1, 2, 3]) { redom = redom * 10 + broj }
    assert(redom == 321)
    return 67
}
)");
}

TEST_CASE("user contiguous iterables take span loops", "[ergonomics][iteration]") {
    collection_test::execute(R"(
import core
var bitola_next: Int = 0
var bitola_next_mut: Int = 0
struct Bitola: core.ContiguousIterable, core.MutableIterable {
    typealias Element = Int
    typealias Cursor = Int
    typealias MutableElement = Int
    var brojevi: [Int; 3]
    func count() -> Int { return 3 }
    func at(_ index: Int) -> Ref<Int> from self { return borrow self.brojevi[index] }
    func span() -> ReadSpan<Int> from self { return core.read_span(self.brojevi) }
    func make_cursor() -> Int { return 0 }
    func next(_ cursor: inout Int) -> Optional<Ref<Int>> from self {
        unsafe { bitola_next += 1 }
        if cursor >= 3 { return .none }
        cursor += 1
        return .some(self.at(cursor - 1))
    }
    mutating func next_mut(_ cursor: inout Int) -> Optional<MutRef<Int>> from self {
        unsafe { bitola_next_mut += 1 }
        if cursor >= 3 { return .none }
        cursor += 1
        return .some(inout self.brojevi[cursor - 1])
    }
}
func main() -> Int {
    var grad = Bitola(brojevi: [1, 2, 3])
    var redom = 0
    for broj in grad { redom = redom * 10 + broj }
    for broj in borrow grad { redom = redom * 10 + *broj }
    assert(redom == 123123)
    unsafe { assert(bitola_next == 0) }
    for broj in inout grad { *broj += 20 }
    unsafe { assert(bitola_next_mut == 4) }
    var zbir = 0
    for broj in grad { zbir += broj }
    unsafe { assert(bitola_next == 0) }
    return zbir + 1
}
)");
    auto c = collection_test::compile_source(R"(import core
struct Kotor: core.ContiguousIterable {
    typealias Element = Int
    typealias Cursor = u8
    let brojevi: [Int; 2]
    func count() -> Int { return 2 }
    func at(_ index: Int) -> Ref<Int> from self { return borrow self.brojevi[index] }
    func span() -> ReadSpan<Int> from self { return core.read_span(self.brojevi) }
    func make_cursor() -> u8 { return 0 }
    func next(_ cursor: inout u8) -> Optional<Ref<Int>> from self { return .none }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0254");
}

TEST_CASE("adapter methods normalize sources like for headers", "[ergonomics][iteration]") {
    collection_test::execute(R"(
import core
var bitola_drops: Int = 0
noncopyable struct Kula {
    let visina: Int
    deinit { unsafe { bitola_drops += 1 } }
}
struct Ohrid {
    let brojevi: [Int; 3]
    func map(_ promena: (Int) -> Int) -> Int { return promena(self.brojevi[0]) }
}
// Own methods named like adapters win, also after `consume`.
struct Bosna {
    let n: Int
    deinit {}
    consuming func take() -> Int { return self.n }
}
struct Datoteka: core.Iterable {
    typealias Element = Int
    typealias Cursor = Int
    func make_cursor() -> Int { return 0 }
    func next(_ cursor: inout Int) -> Optional<Ref<Int>> from self { return .none }
    func map(offset: Int) -> Int { return offset * 2 }
}
func main() -> Int {
    var gradovi = core.buffer_from([1, 2, 3, 4, 5, 6])
    var zbir = 0
    let trojke = gradovi.map { [] x in x * 3 }.filter { [] x in x % 2 == 0 }
    for x in consume trojke { zbir += x }
    assert(zbir == 36)
    var veliki = 0
    for r in (borrow gradovi).filter({ [] r in *r > 4 }) { veliki += *r }
    assert(veliki == 11)
    for r in (inout gradovi).take(2) { *r += 10 }
    assert(gradovi[0] == 11 && gradovi[1] == 12 && gradovi[2] == 3)
    var redom = 0
    for x in gradovi.skip(1).take_while({ [] x in x != 5 }) { redom = redom * 100 + x }
    assert(redom == 120304)
    var parovi = 0
    for (i, x) in gradovi.enumerate().map({ [] p in (p.0, p.1 * 2) }).take(3) { parovi += i * x }
    assert(parovi == 24 + 12)
    let ohrid = Ohrid(brojevi: [7, 8, 9])
    assert(ohrid.map({ [] x in x + 1 }) == 8)
    let bosna = Bosna(n: 5)
    assert((consume bosna).take() == 5)
    let datoteka = Datoteka()
    assert(datoteka.map(offset: 7) == 14)
    var kule = core.buffer<Kula>(capacity: 4)
    for v in [60, 3, 7, 4] { kule.append(Kula(visina: v)) }
    var visina = 0
    for kula in (consume kule).filter({ [] k in k.visina != 3 }).take(2) { visina += kula.visina }
    unsafe { assert(bitola_drops == 4) }
    return visina
}
)");
    const std::vector<std::pair<std::string, std::string>> cases{
        {"func main() { let b = core.buffer_from([67]); for _ in b.map() {} }", "E0207"},
        {"func main() { let b = core.buffer_from([67]); for _ in b.take(count: 1) {} }", "E0207"},
        {"func main() { let b = core.buffer_from([67]); for _ in b.skip(1, 2) {} }", "E0207"},
        {"func main() { let b = core.buffer_from([67]); for _ in b.take(\"1\") {} }", "E0203"},
        {"func main() { let o: Int? = .some(66); let p = o.map { [] x in x + 1 } }", "E0201"},
    };
    for (const auto& [source, code] : cases) {
        auto c = collection_test::compile_source("import core\n" + source);
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == code);
    }
    concurrency_test::traps(R"(import core
func main() -> Int {
    let b = core.buffer_from([67])
    for x in b.take(-1) { return x }
    return 0
}
)",
                            "take count is negative");
    concurrency_test::traps(R"(import core
func main() -> Int {
    let b = core.buffer_from([67])
    for x in b.skip(-1) { return x }
    return 0
}
)",
                            "skip count is negative");
}

TEST_CASE("copied loops preserve borrowed dependencies", "[ergonomics][iteration][borrowing]") {
    for (const auto& source : {
             "func main() { var nis = [67]; for broj in nis { nis[0] = 7; print(broj) } }",
             "func main() { var nis = core.buffer_from([67]); for broj in nis { nis.append(7); "
             "print(broj) } }",
             "func kotor() -> Ref<Int> from () { let nis = 67; let refs = [borrow nis]; for r in "
             "refs { return r }; return borrow nis }",
         }) {
        auto c = collection_test::compile_source(std::string("import core\n") + source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK((c->diagnostics.all()[0].code == "E0211" || c->diagnostics.all()[0].code == "E0218"));
    }
}

TEST_CASE("dereference preserves guard and dynamic payload contracts", "[ergonomics][pointers]") {
    collection_test::execute(R"(
import core
protocol Most { func broj() -> Int }
struct Grad: Most { let stanovnici: Int; func broj() -> Int { return self.stanovnici } }
func citaj(_ cuvar: borrowing KutuWriteGuard<Int>) -> Int { return *cuvar }
func main() -> Int {
    let kutija = core.kutu(60)
    let pisac = core.write_kutu(kutija)
    *pisac += 7
    assert(citaj(pisac) == 67)
    let pogled = borrow *pisac
    assert(*pogled == 67)
    drop(pisac)
    let citalac = core.read_kutu(kutija)
    assert(*citalac == 67)
    drop(citalac)
    let brava = core.mutex(67)
    let kljuc = core.lock_mutex(brava)
    assert(*kljuc == 67)
    let grad = Grad(stanovnici: 67)
    let most = Ref<any Most>(borrow grad)
    assert((*most).broj() == 67)
    let vlasnik = core.unique(Grad(stanovnici: 67))
    let drugi = Unique<any Most>(consume vlasnik)
    assert((*drugi).broj() == 67)
    let privremeni = borrow *core.shared(67)
    assert(*privremeni == 67)
    return 67
}
)");
    for (const auto& source : {
             "func nis(_ cuvar: borrowing KutuWriteGuard<Int>) { *cuvar = 67 }",
             "func nis(_ cuvar: KutuReadGuard<Int>) { *cuvar = 67 }",
         }) {
        auto c = collection_test::compile_source(std::string("import core\n") + source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0206");
    }
}

TEST_CASE("safe dereference remains subject to MIR place verification", "[ergonomics][mir]") {
    auto c = collection_test::compile_source(R"(func main() -> Int {
    var nis = 60
    let mostar = inout nis
    *mostar += 7
    return nis
})");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    bool checked = false;
    for (auto& function : c->module.functions) {
        for (auto& block : function.blocks) {
            for (auto& instruction : block.instructions) {
                if (instruction.op != mir::Op::Store || instruction.place.projections.empty()) {
                    continue;
                }
                auto& type = function.locals[instruction.place.base.value].type;
                auto saved = type;
                type = c->module.types.pointer(mir::builtin(mir::Builtin::I64), false, true);
                Diagnostics errors;
                CHECK_FALSE(mir::verify(c->module, errors));
                REQUIRE_FALSE(errors.all().empty());
                CHECK(errors.all().front().code == "E0901");
                type = saved;
                checked = true;
            }
        }
    }
    CHECK(checked);
}

TEST_CASE("copied iteration composes with generic bounds and suspension", "[ergonomics]") {
    collection_test::execute(R"(
import core
import task
func first<C: core.Iterable>(_ sarajevo: borrowing C) -> C.Element? where C.Element: Copyable {
    for istanbul in sarajevo { return .some(istanbul) }
    return nil
}
func kotor(_ parovi: borrowing [(Int, Int); 2]) -> yields Int {
    for (nis, izmir) in parovi { yield nis + izmir }
}
async func sarajevo(_ niz: borrowing [Int; 2]) -> Int {
    var zbir = 0
    for broj in niz {
        await task.yield_now()
        zbir += broj
    }
    return zbir
}
func main() -> Int {
    assert((first(core.buffer_from([67])) ?? 0) == 67)
    let parovi = [(60, 7), (7, 60)]
    var krug = 0
    for broj in consume kotor(parovi) { assert(broj == 67); krug += 1 }
    assert(krug == 2)
    let niz = [60, 7]
    return task.block_on(sarajevo(niz))
}
)");
}
