#include "collection_support.h"
#include "yugo/format.h"

using namespace yugo;

TEST_CASE("readonly scoped protocols support defaults generic calls and borrowed dispatch",
          "[scoped-protocols][protocols][borrowing]") {
    collection_test::execute(R"(
protocol Balkan: ?Owned {
    func broj() -> Int
    func pogled() -> Ref<Int> from self
    func zbir() -> Int { return self.broj() + self.pogled().pointee }
}
protocol Bosna: Balkan { func sedam() -> Int { return 7 } }
protocol Esit: ?Owned { func same(_ other: borrowing Self) -> Bool }
noncopyable scoped struct Sarajevo: Bosna, Esit {
    let vrednost: Ref<Int>
    func same(_ other: borrowing Self) -> Bool {
        return self.vrednost.pointee == other.vrednost.pointee
    }
    func broj() -> Int { return 30 }
    func pogled() -> Ref<Int> from self { return self.vrednost }
}
struct Mostar: Balkan {
    let vrednost: Int
    func broj() -> Int { return 30 }
    func pogled() -> Ref<Int> from self { return borrow self.vrednost }
}
func edirne<T: ?Owned & Esit>(_ grad: borrowing T) -> Bool { return grad.same(grad) }
func nis<T: ?Owned & Balkan>(_ vrednost: borrowing T) -> Int {
    return vrednost.zbir()
}
func dalyan(_ grad: borrowing any Balkan) -> Int { return grad.zbir() }
func main() -> Int {
    let izmir = 30
    let sarajevo = Sarajevo(vrednost: borrow izmir)
    assert(edirne(sarajevo))
    assert(nis(sarajevo) == 60)
    assert(nis(Mostar(vrednost: 30)) == 60)
    let bosna = Ref<any Bosna>(borrow sarajevo)
    let balkan = Ref<any Balkan>(bosna)
    assert(dalyan(balkan.pointee) == 60)
    return balkan.pointee.zbir() + bosna.pointee.sedam()
}
)");
}

TEST_CASE("text views format directly through generics interpolation and derived records",
          "[scoped-protocols][formatting]") {
    collection_test::execute(R"yugo(
import core
import text
scoped struct Kotor: core.Format { let grad: text.View }
func main() -> Int {
    let grad = text.literal("Čačak")
    let kotor = Kotor(grad: grad)
    let izlaz = text.format("\(grad)|\(kotor)|\(text.literal(""))",
                            allocator: core.system_allocator())
    guard let prikaz = core.ok(consume izlaz) else { return 1 }
    assert(text.equal(prikaz.view(), text.literal("Čačak|Kotor(grad: Čačak)|")))
    return 67
}
)yugo");
}

TEST_CASE("scoped protocol declarations and conformance shapes are mandatory",
          "[scoped-protocols][diagnostics]") {
    for (const auto& [source, code] : std::vector<std::pair<std::string, std::string>>{
             {"protocol Nis: ?Owned, ?Owned {}", "E0251"},
             {"protocol Nis: ?Owned { mutating func broj() }", "E0251"},
             {"protocol Nis: ?Owned { consuming func broj() }", "E0102"},
             {"protocol Nis: ?Owned { static func broj() }", "E0251"},
             {"protocol Nis: ?Owned { associatedtype Broj: ?Owned }", "E0254"},
             {"effect Nis: ?Owned { func broj() -> Int }", "E0251"},
             {"protocol Nis {} protocol Bosna: ?Owned, Nis {}", "E0251"},
             {"protocol Nis: ?Owned { func broj() -> MutRef<Int> from self }", "E0251"},
             {R"(protocol Nis: ?Owned { func broj() -> Int }
                 scoped struct Bosna: Nis { let pogled: MutRef<Int>
                     func broj() -> Int { return self.pogled.pointee } })",
              "E0251"},
             {R"(protocol Nis { func broj() -> Int }
                 scoped struct Bosna: Nis { let pogled: Ref<Int>
                     func broj() -> Int { return self.pogled.pointee } })",
              "E0217"}}) {
        for (bool checking : {false, true}) {
            auto compilation = collection_test::compile_source(source, checking);
            INFO(source);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            REQUIRE_FALSE(compilation->ok());
            CHECK(compilation->diagnostics.all().front().code == code);
            CHECK(compilation->diagnostics.all().front().span.file);
            CHECK(compilation->diagnostics.render_json(compilation->sources).find(code) !=
                  std::string::npos);
        }
    }
}

TEST_CASE("formatter preserves scoped protocol opt ins", "[scoped-protocols][fmt]") {
    auto result = format::format_source("nis.yugo", "protocol Nis:?Owned{func broj()->Int}\n");
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    CHECK(result->text == "protocol Nis: ?Owned {\n    func broj() -> Int\n}\n");
    auto again = format::format_source("nis.yugo", result->text);
    REQUIRE(again->ok());
    CHECK(result->text == again->text);
}

TEST_CASE("scoped conditional witnesses and owned associated types compose",
          "[scoped-protocols][generics][associated]") {
    collection_test::execute(R"(
protocol Balkan: ?Owned {
    associatedtype Broj
    func broj() -> Self.Broj
}
scoped struct Sarajevo: Balkan {
    typealias Broj = Int
    let vrednost: Ref<Int>
    func broj() -> Int { return self.vrednost.pointee }
}
scoped struct Kotor<T: ?Owned> { let grad: T }
extension Kotor: Balkan where T: Balkan, T.Broj == Int {
    typealias Broj = Int
    func broj() -> Int { return self.grad.broj() }
}
func mostar<T: ?Owned & Balkan>(_ grad: borrowing T) -> T.Broj { return grad.broj() }
func main() -> Int {
    let izmir = 67
    let kotor = Kotor(grad: Sarajevo(vrednost: borrow izmir))
    assert(mostar(kotor) == 67)
    let erasure = Ref<any Balkan<Broj = Int>>(borrow kotor)
    return erasure.pointee.broj()
}
)");
}

TEST_CASE("scoped protocol calls retain descriptor and backing storage dependencies",
          "[scoped-protocols][borrowing][diagnostics]") {
    const std::string declarations = R"(
protocol Balkan: ?Owned { func pogled() -> Ref<Int> from self }
scoped struct Sarajevo: Balkan {
    let vrednost: Ref<Int>
    func pogled() -> Ref<Int> from self { return self.vrednost }
}
func mostar<T: ?Owned & Balkan>(_ grad: borrowing T) -> Ref<Int> from grad {
    return grad.pogled()
}
)";
    for (const auto& body : {
             R"(func main() -> Int {
                 var izmir = 67
                 let sarajevo = Sarajevo(vrednost: borrow izmir)
                 let nis = mostar(sarajevo)
                 izmir = 7
                 return nis.pointee
             })",
             R"(func main() -> Int {
                 let izmir = 67
                 let sarajevo = Sarajevo(vrednost: borrow izmir)
                 let nis = mostar(sarajevo)
                 drop(sarajevo)
                 return nis.pointee
             })",
             R"(func main() -> Int {
                 let izmir = 67
                 let sarajevo = Sarajevo(vrednost: borrow izmir)
                 let bosna = Ref<any Balkan>(borrow sarajevo)
                 let nis = bosna.pointee.pogled()
                 drop(sarajevo)
                 return nis.pointee
             })",
             R"(func main() -> Int {
                 let izmir = 67
                 let sarajevo = Sarajevo(vrednost: borrow izmir)
                 let poziv = mostar<Sarajevo>
                 let nis = poziv(sarajevo)
                 drop(sarajevo)
                 return nis.pointee
             })",
             R"(func nis(_ izmir: Ref<Int>) -> Ref<any Balkan> from izmir {
                 let sarajevo = Sarajevo(vrednost: izmir)
                 return Ref<any Balkan>(borrow sarajevo)
             })",
             R"(func main() -> Int {
                 var izmir = 67
                 let sarajevo = Sarajevo(vrednost: borrow izmir)
                 let bosna = Ref<any Balkan>(borrow sarajevo)
                 izmir = 7
                 return bosna.pointee.pogled().pointee
             })"}) {
        for (bool checking : {false, true}) {
            auto compilation = collection_test::compile_source(declarations + body, checking);
            INFO(body);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            CHECK(compilation->ok() == !checking);
        }
    }
}

TEST_CASE("scoped protocol erasure stays readonly and generic owned defaults remain",
          "[scoped-protocols][diagnostics]") {
    const std::string declarations = R"(
protocol Balkan: ?Owned { func broj() -> Int }
scoped struct Sarajevo: Balkan {
    let vrednost: Ref<Int>
    func broj() -> Int { return self.vrednost.pointee }
}

)";
    for (const auto& body : {
             R"(func main() {
                 let izmir = 67
                 var sarajevo = Sarajevo(vrednost: borrow izmir)
                 let bosna = MutRef<any Balkan>(inout sarajevo)
             })",
             R"(func mostar<T: Balkan>(_ grad: borrowing T) -> Int { return grad.broj() }
                 func main() {
                     let izmir = 67
                     let sarajevo = Sarajevo(vrednost: borrow izmir)
                     print(mostar(sarajevo))
                 })"}) {
        for (bool checking : {false, true}) {
            auto compilation = collection_test::compile_source(declarations + body, checking);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            CHECK_FALSE(compilation->ok());
        }
    }
}

TEST_CASE("scoped interface contracts reject malformed MIR", "[scoped-protocols][mir]") {
    auto compilation = collection_test::compile_source(R"(
protocol Balkan: ?Owned { func broj() -> Ref<Int> from self }
scoped struct Sarajevo: Balkan {
    let vrednost: Ref<Int>
    func broj() -> Ref<Int> from self { return self.vrednost }
}
func main() -> Int {
    let izmir = 67
    let sarajevo = Sarajevo(vrednost: borrow izmir)
    let bosna = Ref<any Balkan>(borrow sarajevo)
    return bosna.pointee.broj().pointee
}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto reject = [&](auto mutation) {
        auto module = compilation->module;
        mutation(module);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE_FALSE(diagnostics.all().empty());
        CHECK(diagnostics.all().front().code == "E0901");
    };
    reject([](auto& module) {
        auto method = module.interfaces[1].methods[1];
        module.functions[method.value].borrow_contract.lending_sources = {0, 0};
    });
    reject([](auto& module) {
        auto method = module.interfaces[1].methods[1];
        module.functions[method.value].borrow_contract.referent_sources = {0};
    });
    reject([](auto& module) { module.interfaces[1].scoped_views = false; });
    reject([](auto& module) {
        auto method = module.interfaces[1].methods[1];
        module.functions[method.value].parameters[0].convention = mir::Convention::Inout;
    });
    reject([](auto& module) {
        auto type = module.witnesses[1].concrete;
        auto& field = module.types.record(type).fields[0];
        field.type = module.types.pointer(mir::builtin(mir::Builtin::I64), true, true);
    });
}

TEST_CASE("scoped text formatting preserves sink failures and readonly containers",
          "[scoped-protocols][formatting][collections]") {
    collection_test::execute(R"yugo(
import core
import text
struct Nis: core.Sink {
    mutating func put(_ grad: ReadSpan<u8>) -> Result<(), core.FormatError> {
        return .err(core.FormatError(code: 67))
    }
}
func main() -> Int {
    let grad = text.literal("İzmir")
    var nis = Nis()
    let sink = MutRef<any core.Sink>(inout nis)
    let prikaz = Ref<any core.Format>(borrow grad)
    switch prikaz.pointee.format(&sink.pointee) {
        case .ok(_): return 1
        case .err(let problem): assert(problem.code == 67)
    }
    var gradovi = core.buffer<text.View>(capacity: 2)
    gradovi.append(grad)
    let nis_tekst = text.literal("Niš")
    gradovi.append(nis_tekst)
    let izlaz = text.format(consume gradovi, allocator: core.system_allocator())
    guard let tekst = core.ok(consume izlaz) else { return 2 }
    assert(text.equal(tekst.view(), text.literal("[İzmir, Niš]")))
    let par = (grad, Optional<text.View>.some(grad))
    let drugi = text.format(par, allocator: core.system_allocator())
    guard let tekst2 = core.ok(consume drugi) else { return 3 }
    assert(text.equal(tekst2.view(), text.literal("(İzmir, .some(İzmir))")))
    return 67
}
)yugo");
}
TEST_CASE("scoped protocol defaults and unused conditional witnesses are checked",
          "[scoped-protocols][diagnostics]") {
    for (const auto& source : {
             R"(protocol Balkan: ?Owned {
                 func broj() -> Ref<Int> from self { let izmir = 67; return borrow izmir }
             })",
             R"(protocol Balkan: ?Owned { func broj() -> Ref<Int> from self }
                 scoped struct Kotor<T: ?Owned> { let grad: T }
                 extension Kotor: Balkan where T: Balkan {
                     func broj() -> Ref<Int> from self {
                         let izmir = 67; return borrow izmir
                     }
                 })"}) {
        for (bool checking : {false, true}) {
            auto compilation = collection_test::compile_source(source, checking);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            CHECK(compilation->ok() == !checking);
        }
    }
}

TEST_CASE("generic scoped function values and labelled contracts retain their modes",
          "[scoped-protocols][functions][components]") {
    collection_test::execute(R"(
protocol Balkan: ?Owned { func broj() -> Ref<Int> from self }
scoped struct Sarajevo: Balkan {
    let vrednost: Ref<Int>
    func broj() -> Ref<Int> from self { return self.vrednost }
}
func mostar<T: ?Owned & Balkan>(_ grad: borrowing T, _ nis: Ref<Int>)
    -> (Ref<Int>, Ref<Int>) from (.0: grad, .1: nis) {
    return (grad.broj(), nis)
}
func ohrid<T: ?Owned & Balkan>(_ grad: borrowing T, _ nis: Ref<Int>) -> Int {
    let poziv = mostar<T>
    let par = poziv(grad, nis)
    let skopje = { [] (sarajevo: borrowing T) -> Ref<Int> from sarajevo in
        return sarajevo.broj()
    }
    assert(skopje(grad).pointee == 60)
    return par.0.pointee + par.1.pointee
}
func main() -> Int {
    let izmir = 60
    let nis = 7
    let sarajevo = Sarajevo(vrednost: borrow izmir)
    return ohrid(sarajevo, borrow nis)
}
)");
}

TEST_CASE("scoped protocols keep associated constants and borrowed Self generic",
          "[scoped-protocols][associated]") {
    collection_test::execute(R"(
protocol Balkan: ?Owned {
    const dodatak: Int = 7
    func self_view() -> Ref<Self> from self
    func broj() -> Int
}
scoped struct Sarajevo: Balkan {
    let grad: Ref<Int>
    func self_view() -> Ref<Self> from self { return borrow self }
    func broj() -> Int { return self.grad.pointee }
}
func mostar<T: ?Owned & Balkan>(_ grad: borrowing T) -> Int {
    return grad.self_view().pointee.broj() + T.dodatak
}
func main() -> Int {
    let izmir = 60
    let sarajevo = Sarajevo(grad: borrow izmir)
    return mostar(sarajevo)
}
)");
}
