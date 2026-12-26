#include "collection_support.h"

using namespace yugo;

TEST_CASE("field defaults construct values and constants in declaration order",
          "[field-defaults]") {
    collection_test::execute(R"(
const OSNOVA: Int = 60
const func izmir(_ broj: Int = 7) -> Int { return OSNOVA + broj }
enum Grad { case sarajevo, istanbul }
struct Opcije {
    let broj: Int = izmir()
    var radi: Bool = true
    var grad: Grad = .sarajevo
    let mozda: Int? = nil
    var niz: [Int; 2] = [60, 7]
    let par: (Int, Int) = (60, 7)
}
struct Torba<T> { let oznaka: Int = 67; var predmet: T; let kraj: Int = 7 }
struct Gnezdo { let opcije: Opcije = Opcije(radi: false) }
const KOTOR: Opcije = Opcije(grad: .istanbul)
const func mostar() -> Opcije { return Opcije(broj: 67) }
const NIS: Opcije = mostar()
func plovdiv(_ opcije: borrowing Opcije = Opcije()) -> Int { return opcije.broj }
func main() -> Int {
    var sarajevo = Opcije()
    sarajevo.niz[0] = 7
    assert(Opcije().niz[0] == 60)
    assert(Opcije(radi: false).broj == 67)
    assert(Opcije(broj: 7, radi: false).broj == 7)
    switch KOTOR.grad { case .istanbul: assert(true); case .sarajevo: assert(false) }
    assert(NIS.broj == 67)
    assert((sarajevo.mozda ?? 67) == 67)
    assert(sarajevo.par.0 + sarajevo.par.1 == 67)
    assert(!Gnezdo().opcije.radi)
    let istanbul = Torba(predmet: 60)
    assert(istanbul.oznaka == 67 && istanbul.predmet + istanbul.kraj == 67)
    let skopje = Torba<Int>(predmet: 67, kraj: 0)
    assert(skopje.predmet == 67)
    return plovdiv()
}
)");
}

TEST_CASE("optional nil remains constant in nested defaults and constant expressions",
          "[field-defaults][defaults][metaprogramming]") {
    collection_test::execute(R"(
struct Skopje { let broj: Int }
const MOSTAR: Int? = nil
const func izmir(_ broj: Int? = nil) -> Int? { return broj }
const KOTOR: Int? = izmir(nil)
struct Sarajevo {
    let prazno: Int? = (nil)
    let par: (Int?, Int) = (nil, 67)
    let niz: [Int?; 2] = [nil, .some(67)]
    let grad: Skopje? = nil
    let kraj: Int? = izmir()
}
const NIS: Sarajevo = Sarajevo()
func beograd(_ broj: Int? = MOSTAR, par: (Int?, Int) = (nil, 67),
             niz: [Int?; 2] = [nil, .some(67)], grad: Skopje? = nil) -> Int {
    if case .none = par.0 {} else { assert(false) }
    if case .none = niz[0] {} else { assert(false) }
    if case .none = grad {} else { assert(false) }
    assert((niz[1] ?? 0) == 67)
    return broj ?? par.1
}
func main() -> Int {
    const PLOVDIV: Int? = (nil)
    assert((PLOVDIV ?? 67) == 67 && (KOTOR ?? 67) == 67)
    if case .none = NIS.prazno {} else { assert(false) }
    if case .none = NIS.par.0 {} else { assert(false) }
    if case .none = NIS.niz[0] {} else { assert(false) }
    if case .none = NIS.grad {} else { assert(false) }
    if case .none = NIS.kraj {} else { assert(false) }
    assert(NIS.par.1 == 67 && (NIS.niz[1] ?? 0) == 67)
    assert((izmir(.some(67)) ?? 0) == 67)
    assert(beograd(.some(60)) == 60)
    return beograd()
}
)");
}

TEST_CASE("raw pointer fields default to typed nulls and accept explicit addresses",
          "[field-defaults][pointers]") {
    collection_test::execute(R"(
@repr("C") struct Mostar {
    var prolaz: *mut Void = nil
    let izvor: *Int = (nil)
    var cilj: *mut Int = nil
}
struct Torba<T> { let prolaz: *mut Void = nil; let teret: T }
func main() -> Int {
    let sarajevo = Mostar()
    assert(sarajevo.prolaz == nil && sarajevo.izvor == nil && sarajevo.cilj == nil)
    let skopje = Torba(teret: 60)
    assert(skopje.prolaz == nil)
    var izmir = 7
    unsafe {
        let kotor = Mostar(izvor: &skopje.teret, cilj: &izmir)
        assert(kotor.prolaz == nil)
        *kotor.cilj += *kotor.izvor
    }
    assert(Mostar().cilj == nil)
    return izmir
}
)");
}

TEST_CASE("owning optional field defaults retain ordinary cleanup and evaluation order",
          "[field-defaults]") {
    collection_test::execute(R"(
import core
var mostar_padovi: Int = 0
var nis_red: Int = 0
struct Cvor {
    let broj: Int
    var levo: Unique<Cvor>? = nil
    var desno: Unique<Cvor>? = (nil)
    deinit { unsafe { mostar_padovi += 1 } }
}
struct Par { let prvi: Int; let srednji: Int = 0; let drugi: Int }
func sarajevo(_ broj: Int) -> Int { unsafe { nis_red = nis_red * 10 + broj }; return broj }
func skopje() {
    var koren = Cvor(broj: 67)
    if case .none = borrow koren.levo {} else { assert(false) }
    koren.levo = .some(core.unique(Cvor(broj: 60)))
    koren.desno = .some(core.unique(Cvor(broj: 7)))
    koren.levo = nil
    unsafe { assert(mostar_padovi == 1) }
    let izmir = consume koren
    assert(izmir.broj == 67)
}
func main() -> Int {
    skopje()
    unsafe { assert(mostar_padovi == 3) }
    let par = Par(prvi: sarajevo(6), drugi: sarajevo(7))
    unsafe { assert(nis_red == 67) }
    assert(par.srednji == 0)
    let koren = Cvor(broj: 67, desno: .some(core.unique(Cvor(broj: 7))))
    return koren.broj
}
)");
}

TEST_CASE("empty owning optional defaults build a fresh value for each omission",
          "[field-defaults][defaults]") {
    collection_test::execute(R"(
import core
var nis_padovi: Int = 0
struct Cvor {
    let broj: Int
    deinit { unsafe { nis_padovi += 1 } }
}
struct Definicije { let slojevi: core.Array<Cvor> }
struct Kontekst {
    let definicije: Definicije? = .none
    var cvor: Optional<Unique<Cvor>> = Optional<Unique<Cvor>>.none
    let oznaka: Int = 67
}
func slojevi(definicije: Optional<Definicije> = .none) -> Int {
    if let vrednosti = definicije { return vrednosti.slojevi.count() }
    return 0
}
func pozajmi(_ definicije: borrowing Definicije? = nil) -> Int {
    if let vrednosti = borrow definicije { return vrednosti.pointee.slojevi.count() }
    return 60
}
func izmir<T: Copyable>(_ vrednost: T, cvor: Unique<Cvor>? = .none) -> T {
    if let c = borrow cvor { assert(c.pointee.pointee.broj == 67) }
    return vrednost
}
struct Grad {
    let ime: Int
    func broj(cvor: Unique<Cvor>? = .none, _ dodatak: Int = 0) -> Int {
        if let c = borrow cvor { return c.pointee.pointee.broj + dodatak }
        return self.ime + dodatak
    }
    static func napravi(cvor: Unique<Cvor>? = nil) -> Grad {
        if let c = borrow cvor { return Grad(ime: c.pointee.pointee.broj) }
        return Grad(ime: 60)
    }
}
func main() -> Int {
    assert(slojevi() == 0 && pozajmi() == 60)
    let vojvodina = Definicije(slojevi: core.array_from([Cvor(broj: 6), Cvor(broj: 7)]))
    let beograd: Definicije? = .some(consume vojvodina)
    assert(pozajmi(beograd) == 2)
    assert(slojevi(definicije: consume beograd) == 2)
    unsafe { assert(nis_padovi == 2) }
    let sarajevo = Grad.napravi()
    assert(sarajevo.broj() == 60 && sarajevo.broj(7) == 67)
    assert(sarajevo.broj(cvor: .some(core.unique(Cvor(broj: 60))), 7) == 67)
    unsafe { assert(nis_padovi == 3) }
    assert(Grad.napravi(cvor: .some(core.unique(Cvor(broj: 67)))).ime == 67)
    unsafe { assert(nis_padovi == 4) }
    var kontekst = Kontekst()
    if case .none = borrow kontekst.definicije {} else { assert(false) }
    kontekst.cvor = .some(core.unique(Cvor(broj: 67)))
    let istanbul: Unique<Cvor>? = .some(core.unique(Cvor(broj: 67)))
    assert(izmir(true) && izmir(7, cvor: consume istanbul) == 7)
    unsafe { assert(nis_padovi == 5) }
    return izmir(kontekst.oznaka)
}
)");
}

TEST_CASE("field defaults preserve scoped values layouts and explicit builders",
          "[field-defaults]") {
    collection_test::execute(R"(
scoped struct Pogled { let oznaka: Int = 67; let broj: Ref<Int> }
@repr("C") struct Most { var jedan: u8 = 7; var dva: Int = 60 }
struct Sarajevo {
    const OSNOVA: Int = 67
    let broj: Int = OSNOVA
    struct Kvart { let broj: Int = 67 }
}
func main() -> Int {
    let broj = 67
    let pogled = Pogled(broj: borrow broj)
    assert(pogled.oznaka == *pogled.broj)
    let most = Most()
    assert(Int(most.jedan) + most.dva == 67)
    assert(Sarajevo().broj == 67 && Sarajevo.Kvart().broj == 67)
    let gradnja = #builder(Most)
    #field(gradnja, 0) = 7
    #field(gradnja, 1) = 60
    let drugi = #finish(gradnja)
    return drugi.dva + Int(drugi.jedan)
}
)");
}

TEST_CASE("field default errors are checked in unused and overridden declarations",
          "[field-defaults][diagnostics]") {
    const std::vector<std::pair<std::string, std::string>> sarajevo{
        {"struct Nis { let broj: Int = true }", "E0203"},
        {"func izmir() -> Int { return 67 } struct Nis { let broj: Int = izmir() }", "E0239"},
        {"struct Nis<T> { let broj: T? = nil }", "E0239"},
        {"struct Nis<T> { var most: *mut T = nil }", "E0239"},
        {"struct Nis { let most: *Int = .none }", "E0239"},
        {"struct Nis { let most: (Int) -> Int = nil }", "E0239"},
        {"struct Nis { var most: *mut Void = nil } const IZMIR: Nis = Nis()", "E0351"},
        {"func nis(most: *mut Void = nil) {}", "E0239"},
        {"struct Nis<T> { let broj: Int = #size_of(T) }", "E0239"},
        {"struct Nis { var vlasnik: Unique<Int> = core.unique(67) }", "E0239"},
        {"struct Nis { var vlasnik: Unique<Int>? = .some(core.unique(67)) }", "E0239"},
        {"func nis(vlasnik: Unique<Int>? = .some(core.unique(67))) {}", "E0239"},
        {"func izmir() -> Unique<Int>? { return nil } func nis(vlasnik: Unique<Int>? = izmir()) {}",
         "E0239"},
        {"func nis<T>(vlasnik: Unique<T>? = nil) {}", "E0239"},
        {"func nis(vlasnik: inout Unique<Int>? = nil) {}", "E0239"},
        {"func nis(vlasnik: Unique<Int> = nil) {}", "E0239"},
        {"enum Grad { case none } func nis(vlasnik: Unique<Int>? = Grad.none) {}", "E0203"},
        {"const func nis(vlasnik: Unique<Int>? = nil) -> Int { return 67 }\n"
         "const IZMIR: Int = nis()",
         "E0351"},
        {"struct Nis { let vlasnik: Unique<Int>? = nil } const IZMir: Nis = Nis()", "E0351"},
        {"struct Nis { let broj: Int = self.drugi; let drugi: Int = 67 }", "E0201"},
        {"struct Nis { let broj: Int = Nis().broj }", "E0239"},
        {"struct Nis { let broj: Int = Izmir().broj } "
         "struct Izmir { let broj: Int = Nis().broj }",
         "E0239"},
        {"@repr(\"C\") union Nis { var broj: Int = 67 }", "E0239"},
        {"struct Nis { let broj: Int = true } func main() { let izmir = Nis(broj: 67) }", "E0203"},
        {"struct Nis { let prvi: Int; let drugi: Int = 7 } func main() { let izmir = Nis() }",
         "E0207"},
        {"struct Nis { let prvi: Int = 60; let drugi: Int = 7 } "
         "func main() { let izmir = Nis(drugi: 7, prvi: 60) }",
         "E0207"},
        {"struct Nis { let broj: Int = 67 } func main() { let izmir = Nis(broj: 67, broj: 7) }",
         "E0207"},
        {"struct Nis { let broj: Int = 67 } func main() { let izmir = Nis(kotor: 67) }", "E0207"},
        {"struct Nis { let broj: Int = 67 } func main() { let izmir = Nis(67) }", "E0207"},
        {"struct Nis { let broj: Int = 67 } func main() { var izmir = Nis(); izmir.broj = 7 }",
         "E0206"},
        {"struct Nis { let broj: Int = 67 } func main() { "
         "let izmir = #builder(Nis); let kotor = #finish(izmir) }",
         "E0221"},
    };
    for (const auto& [izmir, code] : sarajevo) {
        for (bool checking : {true, false}) {
            auto c = collection_test::compile_source("import core\n" + izmir, checking);
            INFO(izmir);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            auto found = std::find_if(c->diagnostics.all().begin(), c->diagnostics.all().end(),
                                      [&](const auto& d) { return d.code == code; });
            CHECK(found != c->diagnostics.all().end());
            CHECK(c->diagnostics.render_json(c->sources).find(code) != std::string::npos);
        }
    }

    auto mostar =
        collection_test::compile_source("struct Most { let nis: Int; let izmir: Int = 7 } "
                                        "func main() { let kotor = Most() }");
    REQUIRE_FALSE(mostar->ok());
    const auto& greska = mostar->diagnostics.all().front();
    REQUIRE(greska.code == "E0207");
    CHECK(mostar->sources.text(greska.span) == "Most()");
    REQUIRE(greska.labels.size() == 1);
    CHECK(mostar->sources.text(greska.labels[0].span) == "let nis");

    auto ohrid = collection_test::compile_source(
        "import core\nfunc nis(vlasnik: Unique<Int>? = .some(core.unique(67))) {}\n"
        "func main() { nis(); nis() }");
    REQUIRE_FALSE(ohrid->ok());
    REQUIRE(ohrid->diagnostics.all().size() == 1);
    const auto& vlasnik = ohrid->diagnostics.all().front();
    CHECK(vlasnik.code == "E0239");
    CHECK(ohrid->sources.text(vlasnik.span) == ".some(core.unique(67))");
    CHECK(vlasnik.message == "'Optional<Unique<i64>>' has no compile-time constants, so this "
                             "parameter can only default to its empty case, nil or .none");

    auto skopje = collection_test::compile_source("struct Nis<T> { let broj: Int = #size_of(T) }");
    REQUIRE_FALSE(skopje->ok());
    const auto& zavisnost = skopje->diagnostics.all().front();
    CHECK(zavisnost.code == "E0239");
    CHECK(skopje->sources.text(zavisnost.span) == "#size_of(T)");

    auto ankara = collection_test::compile_source(
        "func most() -> *Int { return nil } struct Nis { let broj: *Int = most() } "
        "func main() { _ = Nis(broj: nil); _ = Nis() }");
    REQUIRE_FALSE(ankara->ok());
    REQUIRE(ankara->diagnostics.all().size() == 1);
    const auto& pokazivac = ankara->diagnostics.all().front();
    CHECK(pokazivac.code == "E0239");
    CHECK(ankara->sources.text(pokazivac.span) == "most()");
    CHECK(pokazivac.message == "a raw pointer field can only default to nil");
}

TEST_CASE("defaulted private fields still require construction access", "[field-defaults]") {
    CompileOptions nis;
    nis.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"grad.yugo", R"(const OSNOVA: Int = 7
public struct Grad {
    private let sifra: Int = 67
    public let broj: Int = OSNOVA
    public static func napravi() -> Self { return Self() }
})"}},
                {}};
    };
    auto sarajevo = compile_for_host(
        {{"main.yugo", "import grad\nfunc main() { let nis = grad.Grad() }"}}, nis);
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE_FALSE(sarajevo->ok());
    CHECK(sarajevo->diagnostics.render_text(sarajevo->sources).find("private") !=
          std::string::npos);
    auto istanbul = compile_for_host(
        {{"main.yugo", "import grad\nfunc main() -> Int { return grad.Grad.napravi().broj + 60 }"}},
        nis);
    INFO(istanbul->diagnostics.render_text(istanbul->sources));
    REQUIRE(istanbul->ok());
    CHECK(mir::interpret(istanbul->module).result == 67);
}

TEST_CASE("default construction keeps complete MIR aggregate contracts", "[field-defaults][mir]") {
    auto sarajevo = collection_test::compile_source(R"(
struct Most { let nis: Int = 60; let izmir: Int = 7; var prolaz: *mut Void = nil }
func main() -> Int { let mostar = Most(); return mostar.nis + mostar.izmir })");
    REQUIRE(sarajevo->ok());
    bool provereno = false;
    bool nula = false;
    auto neispravno = [&] {
        Diagnostics greske;
        CHECK_FALSE(mir::verify(sarajevo->module, greske));
        REQUIRE_FALSE(greske.all().empty());
        CHECK(greske.all()[0].code == "E0901");
    };
    auto& kotor = sarajevo->module.functions[sarajevo->module.main.value];
    for (auto& blok : kotor.blocks) {
        for (auto& korak : blok.instructions) {
            if (korak.op == mir::Op::Constant &&
                sarajevo->module.types[kotor.locals[korak.result.value].type].kind ==
                    mir::TypeKind::Pointer) {
                REQUIRE(korak.integer == 0);
                korak.integer = 67;
                neispravno();
                korak.integer = 0;
                nula = true;
            }
            if (korak.op != mir::Op::Construct || korak.operands.size() != 3) {
                continue;
            }
            auto kraj = korak.operands.back();
            korak.operands.pop_back();
            neispravno();
            korak.operands.push_back(kraj);
            provereno = true;
        }
    }
    CHECK(provereno);
    CHECK(nula);
}

TEST_CASE("field default dependencies include forward declarations and caller isolation",
          "[field-defaults]") {
    collection_test::execute(R"(
struct Most { let broj: Int = izmir(); let par: Par = Par() }
struct Par { let broj: Int = OSNOVA }
const OSNOVA: Int = 67
const func izmir() -> Int { return OSNOVA }
typealias Kapija = Most
func main() -> Int {
    let OSNOVA = 7
    let sarajevo = Kapija()
    assert(sarajevo.par.broj == 67 && OSNOVA == 7)
    return sarajevo.broj
}
)");
}
