#include "closure_support.h"
#include <algorithm>

using namespace yugo;
using namespace closure_test;

namespace {
const std::string views = R"(
protocol View {
    associatedtype State
    func click(_ stanje: inout Self.State)
}
struct Dugme<S, F: Call<(inout S) -> Void>>: View {
    typealias State = S
    let radnja: F
    func click(_ stanje: inout S) { self.radnja(&stanje) }
}
func izmir(_ korak: Int) -> some View<State = Int> {
    return Dugme<Int, _>(radnja: { [korak] (broj: inout Int) -> Void in broj += korak })
}
)";

const std::string places = R"(
protocol Yer { func konum() -> Int }
struct Han: Yer {
    let tutar: Int
    func konum() -> Int { return self.tutar }
}
func izmir() -> some Yer { return Han(tutar: 67) }
)";

void rejected(const std::string& program, std::string_view code, bool checking = true) {
    auto c = closure_compile(program + "\nfunc main() {}\n", checking);
    INFO(program);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    const auto& errors = c->diagnostics.all();
    auto found = std::find_if(errors.begin(), errors.end(),
                              [&](const auto& error) { return error.code == code; });
    REQUIRE(found != errors.end());
    CHECK(found->span.file.value != 0);
    if (code == "E0311" || code == "E0314" || code == "E0205") {
        CHECK_FALSE(found->labels.empty());
    }
    CHECK(c->diagnostics.render_json(c->sources).find(code) != std::string::npos);
}
} // namespace

TEST_CASE("opaque components specialize to direct calls and inline closure storage", "[opaque]") {
    auto source = views + R"(
func main() -> Int {
    var broj = 60
    let dugme: #result_type(of: izmir) = izmir(7)
    dugme.click(&broj)
    return broj
}
)";
    closure_result(source);
    auto c = closure_compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto& module = c->module;
    CHECK(module.witnesses.size() == 1);
    size_t calls = 0;
    mir::Function* factory = nullptr;
    for (auto& function : module.functions) {
        if (function.name == "Main.izmir") {
            factory = &function;
        }
        for (const auto& block : function.blocks) {
            for (const auto& instruction : block.instructions) {
                calls += instruction.op == mir::Op::Call;
                CHECK(instruction.op != mir::Op::DynamicCall);
                CHECK(instruction.op != mir::Op::IndirectCall);
                CHECK(instruction.op != mir::Op::DynamicErase);
                CHECK(instruction.op != mir::Op::OwnerAllocate);
            }
        }
    }
    CHECK(calls >= 3);
    REQUIRE(factory);
    CHECK(module.types[factory->result].kind == mir::TypeKind::Record);
    factory->result = mir::builtin(mir::Builtin::Bool);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(module, diagnostics));
    REQUIRE_FALSE(diagnostics.all().empty());
    CHECK(diagnostics.all().front().code == "E0901");
}

TEST_CASE("opaque identities survive generic storage, owner and method substitutions and erasure",
          "[opaque]") {
    closure_result("import core\n" + views + R"(
struct Saray<T> { let ev: T }
struct Pano<V: View> {
    let kok: V
    func cocuk<W: View>(_ ev: W) -> some View<State = V.State> where W.State == V.State {
        return consume ev
    }
}
func edirne<T: View>(_ ev: borrowing T, _ broj: inout T.State) { ev.click(&broj) }
func main() -> Int {
    var broj = 60
    let pano = Pano(kok: izmir(1))
    let saray = Saray(ev: pano.cocuk(izmir(2)))
    edirne(saray.ev, &broj)
    let dugme = izmir(2)
    let pogled = Ref<any View<State = Int>>(borrow dugme)
    pogled.pointee.click(&broj)
    let vlasnik = core.unique(izmir(3))
    let van = Unique<any View<State = Int>>(consume vlasnik)
    van.pointee.click(&broj)
    return broj
}
)");
}

TEST_CASE("opaque callable modes, forwarding and destruction use the actual environment",
          "[opaque]") {
    closure_result(R"(
struct Kule { let sayi: Int; deinit { print(self.sayi) } }
struct Mostar<T> { let ev: T }
func bursa(_ sayi: Int) -> some Call<() -> Int> { return saray(sayi) }
func saray(_ sayi: Int) -> some Call<() -> Int> {
    let deniz = Kule(sayi: sayi)
    return { [deniz = consume deniz] () -> Int in return deniz.sayi }
}
func nis() -> some CallMut<() -> Int> {
    return { [var broj = 60] mutating () -> Int in broj += 7; return broj }
}
func skopje<T>(_ ev: T) -> some CallOnce<() -> T> {
    return { [ev = consume ev] consuming () -> T in return consume ev }
}
func main() -> Int {
    var kale = bursa(60)
    kale = bursa(67)
    let mostar = Mostar(ev: consume kale)
    var kapija = nis()
    assert(kapija() == mostar.ev())
    let han = skopje(67)
    return (consume han)()
}
)",
                   "60\n67\n");
}

TEST_CASE("opaque mapped iterators can use the default step implementation", "[opaque]") {
    closure_result(R"(
import core
func konya(_ adim: Int) -> some core.Iterator<Element = Int> {
    let dizi = [60]
    return (consume dizi).map({ [adim] (sayi: Int) -> Int in return sayi + adim })
}
func main() -> Int {
    var toplam = 0
    for sayi in konya(7) { toplam += sayi }
    return toplam
}
)");
}

TEST_CASE("reflection through tuple fields preserves only opaque contracts", "[opaque]") {
    closure_result(views + R"(
func mostar() -> some View<State = Int> { return izmir(7) }
func saray<C>(_ kok: borrowing C) {
    const for i in 0..<#field_count(C) {
        const if #conforms(#field_type(C, i), View) {
            print(#type_name(#field_type(C, i)))
            print(#kind(#field_type(C, i)))
            assert(!#conforms(#field_type(C, i), Copyable))
            assert(!#is_send(#field_type(C, i)))
            assert(!#is_sync(#field_type(C, i)))
        }
    }
}
func main() -> Int {
    let par = (izmir(7), mostar(), 67)
    saray(par)
    return 67
}
)",
                   "some View<State = i64> (Main.izmir)\nopaque\nsome View<State = i64> "
                   "(Main.mostar)\nopaque\n");
}

TEST_CASE("opaque applications are rigid across producers, type and size arguments", "[opaque]") {
    auto source = places + R"(
func van<T: Yer>(_ ev: T) -> some Yer { return consume ev }
func konya<const N: Int>() -> some Yer { return Han(tutar: N) }
func saray<T: Yer>(_ ev: T, _ han: T) -> Int { return ev.konum() + han.konum() }
func nis() -> some Yer & Copyable & Send & Sync { return Han(tutar: 7) }
func tekirdag(_ broj: Int) -> some Yer {
    if broj == 0 { return Han(tutar: 60) }
    let han = tekirdag(broj - 1)
    return Han(tutar: han.konum() + 7)
}
)";
    closure_result(source + R"(
func main() -> Int {
    let kule = nis()
    assert(saray(kule, kule) == 14)
    assert(saray(konya<7>(), konya<7>()) == 14)
    assert(tekirdag(1).konum() == 67)
    let han = van(van(izmir()))
    return han.konum()
}
)");
    for (auto args :
         {"izmir(), nis()", "konya<7>(), konya<60>()", "van(izmir()), van(Han(tutar: 67))"}) {
        rejected(source + "func rize() { print(saray(" + args + ")) }", "E0250");
    }
}

TEST_CASE("opaque definitions reject unsupported positions, unconstrained returns and cycles",
          "[opaque][diagnostics]") {
    for (const auto& [extra, code] : std::vector<std::pair<std::string, std::string>>{
             {"func van(_ ev: some Yer) {}", "E0310"},
             {"struct Saray { let ev: some Yer }", "E0310"},
             {"protocol Kent { func van() -> some Yer }", "E0310"},
             {"func van() -> Optional<some Yer> { return .none }", "E0310"},
             {"func van() -> some Yer & Copyable & Copyable { return izmir() }", "E0310"},
             {"async func van() -> some Yer { return izmir() }", "E0310"},
             {"const func van() -> some Yer { return izmir() }", "E0310"},
             {"@export func van() -> some Yer { return izmir() }", "E0310"},
             {"@verify func van() -> Int { let ev = izmir(); return ev.konum() }", "E0310"},
             {"func van<T>(_ ev: T) -> some Yer { const if #conforms(T, Yer) { "
              "return consume ev } else { return izmir() } }",
              "E0310"},
             {"struct Saray<T> { let ev: T }\nprotocol Kent { func yap() -> Saray<Self> }\n"
              "func van<T: Kent>(_ ev: T) -> some Kent { return consume ev }",
              "E0310"},
             {"func van(_ ev: Bool) -> some Call<() -> Int> { "
              "if ev { return { [] () -> Int in return 67 } }; "
              "return { [] () -> Int in return 67 } }",
              "E0311"},
             {"func van() -> some Yer { while true {} }", "E0312"},
             {"func van() -> some Yer { return }", "E0208"},
             {"func van() -> some Yer {}", "E0208"},
             {"func van<T>(_ ev: T) -> some Yer { return consume ev }", "E0313"},
             {"func van() -> some Yer & Send { return izmir() }", "E0313"},
             {"func van() -> some Yer & Copyable { return izmir() }", "E0313"},
             {"func van() -> some Yer & Sync { return izmir() }", "E0313"},
             {"func van() -> some Yer { return van() }", "E0314"},
             {"func van() -> some Yer { return edirne() }\n"
              "func edirne() -> some Yer { return van() }",
              "E0314"},
             {"func van<T>(_ ev: T) -> some Yer { return van((consume ev, 67)) }", "E0314"},
             {"struct Saray<T>: Yer { let ev: T; func konum() -> Int { return 67 } }\n"
              "func van() -> some Yer { return Saray(ev: van()) }",
              "E0205"},
             {"func van() -> some Call<() -> Int> { let ev = van(); "
              "return { [ev = consume ev] () -> Int in return ev() } }",
              "E0205"},
             {"func van(_ ev: borrowing Int) -> some Call<() -> Int> { "
              "return { [ev = borrow ev] () -> Int in return ev.pointee } }",
              "E0217"},
             {"func van() -> some Yer & ?Owned { return izmir() }", "E0217"},
             {"func van(_ ev: borrowing Int) -> some Yer from ev { return izmir() }", "E0217"},
             {"func van() { let ev = izmir(); print(ev.tutar) }", "E0201"},
             {"func van() { print(#size_of(#result_type(of: izmir))) }", "E0353"},
             {"func van() { print(#field_type(#result_type(of: izmir), 0)) }", "E0353"},
         }) {
        rejected(places + extra, code);
    }
    for (auto contract :
         {"View", "View<State = Bool>", "View<State = Int, State = Int>", "View<Grad = Int>"}) {
        rejected(views + "func van() -> some " + contract + " { return izmir(7) }", "E0313");
    }
    for (bool checking : {false, true}) {
        rejected(places + "func van() { let ev = izmir(); let kule = ev; print(kule.konum()) }",
                 "E0220", checking);
        rejected(places + "func van() { let ev = izmir(); let kule = consume ev; "
                          "print(ev.konum()); print(kule.konum()) }",
                 "E0221", checking);
    }
}

TEST_CASE("opaque construction effects are independent of public identity", "[opaque][effects]") {
    const std::string clock = places + R"(
effect Saat { func oku() -> Int }
struct Sabit: Saat { func oku() -> Int { return 67 } }
)";
    closure_result(clock + R"(
func ankara() -> some Yer uses Saat { return Han(tutar: Saat.oku()) }
func main() -> Int {
    provide Saat = Sabit() {
        let han = ankara()
        return han.konum()
    }
}
)");
    rejected(clock + R"(
func ankara() -> some Call<() -> Int> uses Saat {
    let saat = Saat.oku()
    return { [saat] () -> Int in return saat }
}
)",
             "E0310");
}

TEST_CASE("opaque types preserve generic requirements, direct Self and inherited projections",
          "[opaque]") {
    closure_result(R"(
protocol Kent {
    associatedtype Ad
    func oku() -> Self.Ad
    func yenile() -> Self
    func gonder<T>(_ ev: T) -> T
}
protocol Yer: Kent, Copyable {}
struct Han: Yer {
    typealias Ad = Int
    func oku() -> Int { return 60 }
    func yenile() -> Self { return self }
    func gonder<T>(_ ev: T) -> T { return consume ev }
}
extension Han {
    func van() -> some Yer<Ad = Int> { return self }
}
func bursa() -> some Call<(Int) -> Int> & Copyable {
    return { [sayi = 7] (n) in n + sayi }
}
func some(_ sayi: Int) -> Int { return sayi }
func main() -> Int {
    let ev = Han().van()
    let han = ev
    let izmir = han.yenile()
    let skopje = bursa()
    return some(skopje(izmir.gonder(han.oku())))
}
)");
}

TEST_CASE("equal physical payloads keep distinct logical destructor specializations", "[opaque]") {
    closure_result(places + R"(
func nis() -> some Yer { return Han(tutar: 67) }
struct Cami<T> { let ev: T; deinit { print(#type_name(T)) } }
func bursa() -> #result_type(of: izmir) { return izmir() }
func main() -> Int {
    let saray = Cami(ev: bursa())
    let kale = Cami(ev: nis())
    assert(kale.ev.konum() == saray.ev.konum())
    return 67
}
)",
                   "some Yer (Main.nis)\nsome Yer (Main.izmir)\n");
}

TEST_CASE("opaque results cannot be strengthened through specialization or erasure",
          "[opaque][diagnostics]") {
    rejected(places + R"(
func boyut<T>(_ ev: borrowing T) -> Int { return #size_of(T) }
func edirne() { let ev = (67, izmir()); print(boyut(ev)) }
)",
             "E0353");
    rejected(places + R"(
func van() {
    let ev = izmir()
    let han = Ref<any Yer & Send>(borrow ev)
    print(han.pointee.konum())
}
)",
             "E0256");
    rejected(places + R"(
struct Dogu<T> { let ev: T }
extension Dogu: Yer where T: Copyable { func konum() -> Int { return 67 } }
func van<T>(_ ev: T) -> some Yer { return Dogu(ev: consume ev) }
)",
             "E0313");
    rejected(places + R"(
@verify func van<T>(_ ev: borrowing T) -> Int { return 67 }
func edirne() { let ev = izmir(); print(van(ev)) }
)",
             "E0310");
    rejected(places + "func van() -> some Yer { while true {}; return izmir() }", "E0312");
    rejected("import core\n" + places + R"(
struct Kule<T>: Yer { let ev: Unique<T>; func konum() -> Int { return 67 } }
func van() -> some Yer { return Kule(ev: core.unique(van())) }
)",
             "E0314");
}

TEST_CASE("MIR verifies concrete receivers and cleanup for opaque calls", "[opaque][mir]") {
    auto c = closure_compile(R"(
protocol Yer { func oku() -> Int }
struct Han: Yer {
    let sayi: Int
    func oku() -> Int { return self.sayi }
    deinit { print(self.sayi) }
}
func izmir() -> some Yer { return Han(sayi: 67) }
func main() -> Int { let kale = izmir(); return kale.oku() }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto& main = c->module.functions[c->module.main.value];
    bool changed = false;
    SECTION("missing receiver") {
        for (auto& block : main.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Call && in.operands.size() == 1) {
                    in.operands.clear();
                    changed = true;
                }
            }
        }
    }
    SECTION("missing destructor") {
        for (auto& block : main.blocks) {
            changed |= std::erase_if(block.instructions, [&](const auto& in) {
                           return in.op == mir::Op::Drop &&
                                  main.locals[in.place.base.value].name == "kale";
                       }) != 0;
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    REQUIRE_FALSE(diagnostics.all().empty());
    CHECK(diagnostics.all().front().code == "E0901");
}

TEST_CASE("opaque definition depth is bounded in both declaration orders", "[opaque]") {
    for (bool forward : {false, true}) {
        std::string chain;
        for (int i = 0; i < 260; ++i) {
            auto index = forward ? 259 - i : i;
            auto previous = index ? "kule" + std::to_string(index - 1) : "izmir";
            chain += "func kule" + std::to_string(index) + "() -> some Yer { return " + previous +
                     "() }\n";
        }
        rejected(places + chain, "E0252");
    }
}
