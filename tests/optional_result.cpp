#include "closure_support.h"
#include "yugo/cfg/scoped.h"
#include "yugo/ide.h"

using namespace yugo;
using namespace closure_test;

namespace {
void rejected(const std::string& source, const std::string& code, bool borrow_only = false) {
    for (bool checking : {false, true}) {
        auto c = closure_compile(source, checking);
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        if (borrow_only && !checking) {
            REQUIRE(c->ok());
            continue;
        }
        REQUIRE_FALSE(c->ok());
        bool found = false;
        for (const auto& diagnostic : c->diagnostics.all()) {
            found |= diagnostic.code == code;
            CHECK(diagnostic.code != "E0901");
            if (diagnostic.code == code) {
                CHECK(diagnostic.span.file.value != 0);
                CHECK(diagnostic.span.end > diagnostic.span.begin);
                if (code == "E0269") {
                    CHECK_FALSE(diagnostic.notes.empty());
                }
            }
        }
        CHECK(found);
        CHECK(c->diagnostics.render_json(c->sources).find(code) != std::string::npos);
    }
}
}

TEST_CASE("optional and result helpers preserve branches and infer callback payloads",
          "[optional-result]") {
    closure_result(R"(
import core
func skopje(_ broj: Int) -> Int { return broj + 7 }
func bursa<T: Copyable>(_ beograd: T?) -> T? {
    return core.flat_map(beograd) { [] broj in .some(broj) }
}
func main() -> Int {
    let beograd: Int? = .some(60)
    let prazno: Int? = .none
    assert(core.is_some(beograd) && core.is_none(prazno))
    assert(bursa(beograd) == beograd)
    assert(core.map(beograd, skopje) == .some(67))
    assert(core.map(prazno) { [] broj in broj + 7 } == .none)
    assert(core.flat_map(beograd) { [] broj in .some(broj + 7) } == .some(67))
    assert(core.flat_map(prazno) { [] broj in .some(broj + 7) } == .none)
    assert(core.flat_map<Int, Int, _>(beograd) { [] broj in .none } == .none)
    assert(core.filter(beograd) { [] broj in broj == 60 } == beograd)
    assert(core.filter(beograd) { [] broj in broj == 7 } == .none)
    assert(core.filter(prazno) { [] broj in broj == 7 } == .none)
    let dobro = core.ok_or(beograd, false)
    let lose = core.ok_or(prazno, true)
    assert(core.is_ok(dobro) && core.is_err(lose))
    assert(core.map_ok(dobro) { [] broj in broj + 7 } == .ok(67))
    assert(core.map_ok(lose) { [] broj in broj + 7 } == .err(true))
    assert(core.map_error(lose) { [] greska in return if greska { 7 } else { 0 } } == .err(7))
    assert(core.map_error(dobro) { [] greska in return if greska { 7 } else { 0 } } == .ok(60))
    assert(core.and_then(dobro) { [] broj in .ok(broj + 7) } == .ok(67))
    assert(core.and_then(lose) { [] broj in .ok(broj + 7) } == .err(true))
    assert(core.or_else(lose) { [] greska in return if greska { .err(7) } else { .err(0) } } == .err(7))
    assert(core.or_else(dobro) { [] greska in return if greska { .err(7) } else { .err(0) } } == .ok(60))
    assert(core.ok(dobro) == beograd && core.is_none(core.ok(lose)))
    assert(core.err(lose) == .some(true) && core.is_none(core.err(dobro)))
    assert(core.ok_or_else(beograd) { [] in 7 } == .ok(60))
    assert(core.ok_or_else(prazno) { [] in 7 } == .err(7))
    return 67
}
)");
}

TEST_CASE("partial wrapper inference joins all returns including nested and nullary cases",
          "[optional-result]") {
    closure_result(R"(
import core
func sarajevo<T, C: CallOnce<(Int) -> Optional<T?>>>(_ mostar: C) -> Optional<T?> {
    return (consume mostar)(60)
}
func main() -> Int {
    let beograd: Int? = .some(60)
    let nis = core.flat_map(beograd) { [] broj in
        if broj == 0 { return .none }
        return .some(broj + 7)
    }
    let sivas = core.flat_map(beograd) { [] broj in
        if broj > 0 { return .some(broj + 7) }
        return nil
    }
    let kotor = core.flat_map(beograd) { [] broj in return if broj == 0 { .none } else { .some(broj + 7) } }
    let edirne = core.flat_map(beograd) { [] broj in return switch broj {
        case 0: .none
        default: .some(broj + 7)
    } }
    let dobro: Result<Int, Bool> = .ok(60)
    let izmir = core.and_then(dobro) { [] broj in
        if broj == 0 { return .err(false) }
        return .ok(broj + 7)
    }
    let tuzla = core.or_else(dobro) { [] greska in
        if greska { return .ok(67) }
        return .err(7)
    }
    let bihac = core.flat_map(beograd) { [] broj in
        if broj == 0 { return .none }
        return .some(Optional.some(broj + 7))
    }
    assert(nis == sivas && sivas == kotor && kotor == edirne && edirne == .some(67))
    assert(izmir == .ok(67) && tuzla == .ok(60) && bihac == .some(.some(67)))
    assert(sarajevo { [] broj in .some(.some(broj + 7)) } == bihac)
    return 67
}
)");
}

TEST_CASE("partial callback inference keeps recursive caller parameters rigid",
          "[optional-result]") {
    closure_result(R"(
import core
func mostar<V>() -> V? { return .none }
func sarajevo<T: Copyable, U: Copyable>(_ broj: T, _ pogled: (T) -> U?, _ kraj: Bool) -> U? {
    if kraj { return pogled(broj) }
    return sarajevo(broj, { [] (ankara: T) in mostar<U>() }, true)
}
func beograd(_ broj: Int) -> Int? { return .some(broj) }
func main() -> Int { assert(sarajevo(67, beograd, false) == .none); return 67 }
)");
}

TEST_CASE("helpers consume noncopyable payloads and callbacks exactly once",
          "[optional-result][ownership]") {
    closure_result(R"(
import core
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
func main() -> Int {
    let beograd: Kapija? = .some(Kapija(broj: 1))
    assert(core.is_some(beograd) && !core.is_none(beograd))
    let sarajevo = Kapija(broj: 2)
    let prvi = core.map(consume beograd) { [consume sarajevo] consuming broj in
        assert(broj.broj == 1 && sarajevo.broj == 2)
        return 67
    }
    assert(prvi == .some(67))
    let prazno: Kapija? = .none
    let mostar = Kapija(broj: 3)
    let drugi = core.map(consume prazno) { [consume mostar] consuming broj in
        assert(false)
        return broj.broj + mostar.broj
    }
    assert(core.is_none(drugi))
    let treci: Kapija? = .some(Kapija(broj: 4))
    let cetvrti = core.filter(consume treci) { [] broj in broj.broj == 4 }
    assert(core.is_some(cetvrti))
    drop(cetvrti)
    let peti: Kapija? = .some(Kapija(broj: 5))
    assert(core.is_none(core.filter(consume peti) { [] broj in broj.broj != 5 }))
    let sesti: Int? = .some(67)
    let sedmi = core.ok_or(sesti, Kapija(broj: 6))
    assert(core.is_ok(sedmi))
    drop(sedmi)
    let osmi: Result<Kapija, Kapija> = .err(Kapija(broj: 7))
    assert(core.is_err(osmi))
    let deveti = core.ok(consume osmi)
    drop(deveti)
    return 67
}
)",
                   "2\n1\n3\n4\n5\n6\n7\n");
}

TEST_CASE("lazy helpers skip callback bodies and preserve ordinary capture evaluation",
          "[optional-result]") {
    closure_result(R"(
import core
struct Kapija { let broj: Int; deinit { print(self.broj) } }
func mostar() -> Kapija { print(60); return Kapija(broj: 7) }
func main() -> Int {
    var ankara = 0
    let beograd: Int? = .some(67)
    let prazno: Int? = .none
    assert(core.ok_or_else(beograd) { [inout ankara] mutating in ankara.pointee += 1; return 7 } == .ok(67))
    assert(ankara == 0)
    assert(core.ok_or_else(prazno) { [inout ankara] mutating in ankara.pointee += 1; return 7 } == .err(7))
    assert(ankara == 1)
    let dobro: Result<Int, Int> = .ok(67)
    let lose: Result<Int, Int> = .err(7)
    assert(core.or_else(dobro) { [inout ankara] mutating greska in ankara.pointee += greska; return .err(false) } == .ok(67))
    assert(ankara == 1)
    assert(core.or_else(lose) { [inout ankara] mutating greska in ankara.pointee += greska; return .err(false) } == .err(false))
    assert(ankara == 8)
    let kraj = core.ok_or_else(beograd) { [kapija = mostar()] consuming () in return kapija.broj }
    assert(kraj == .ok(67))
    return 67
}
)",
                   "60\n7\n");
}

TEST_CASE("result transforms and extraction move noncopyable payloads without leaks",
          "[optional-result][ownership]") {
    closure_result(R"(
import core
struct Kapija { let broj: Int; deinit { print(self.broj) } }
func main() -> Int {
    let beograd: Kapija? = .some(Kapija(broj: 1))
    let sarajevo = core.flat_map(consume beograd) { [] broj in .some(consume broj) }
    drop(sarajevo)
    for ankara in 0..<2 {
        let nis: Result<Kapija, Kapija> = if ankara == 0 { .ok(Kapija(broj: 2)) } else { .err(Kapija(broj: 3)) }
        let sivas = core.map_ok(consume nis) { [] broj in consume broj }
        drop(sivas)
        let kotor: Result<Kapija, Kapija> = if ankara == 0 { .ok(Kapija(broj: 4)) } else { .err(Kapija(broj: 5)) }
        let edirne = core.and_then(consume kotor) { [] broj in .ok(consume broj) }
        drop(edirne)
        let izmir: Result<Kapija, Kapija> = if ankara == 0 { .ok(Kapija(broj: 6)) } else { .err(Kapija(broj: 7)) }
        let tuzla = core.map_error(consume izmir) { [] greska in consume greska }
        drop(tuzla)
        let bihac: Result<Kapija, Kapija> = if ankara == 0 { .ok(Kapija(broj: 8)) } else { .err(Kapija(broj: 9)) }
        let konya = core.or_else(consume bihac) { [] greska in .err(consume greska) }
        drop(konya)
        let pula: Result<Kapija, Kapija> = if ankara == 0 { .ok(Kapija(broj: 10)) } else { .err(Kapija(broj: 11)) }
        let split = core.err(consume pula)
        drop(split)
    }
    return 67
}
)",
                   "1\n2\n4\n6\n8\n10\n3\n5\n7\n9\n11\n");
}

TEST_CASE("helpers specialize lifetime contracts for mixed owned and read only payloads",
          "[optional-result][borrowing]") {
    closure_result(R"(
import core
func main() -> Int {
    let beograd = 67
    let pogled: Ref<Int>? = .some(borrow beograd)
    let nis = core.map(pogled) { [] (broj: Ref<Int>) -> Ref<Int> from broj in broj }
    let sivas = core.flat_map(nis) { [] (broj: Ref<Int>) -> Ref<Int>? from broj in .some(broj) }
    let kotor = core.filter(sivas) { [] broj in broj.pointee == 67 }
    let edirne = core.ok_or(kotor, 7)
    let izmir = core.map_ok(edirne) { [] (broj: Ref<Int>) -> Ref<Int> from broj in broj }
    let tuzla = core.and_then(izmir) { [] (broj: Ref<Int>) -> Result<Ref<Int>, Int> from broj in .ok(broj) }
    let bihac = core.map_error(tuzla) { [] greska in greska == 7 }
    let konya = core.or_else(bihac) { [] (greska: Bool) -> Result<Ref<Int>, Int> from () in .err(7) }
    let niksic: Int? = .none
    let pula = core.ok_or(niksic, borrow beograd)
    let split = core.map_error(pula) { [] (greska: Ref<Int>) -> Ref<Int> from greska in greska }
    let prizren = core.ok_or_else(niksic) { [] () -> Ref<Int>? from () in .none }
    assert(core.is_err(prizren))
    return (core.ok(konya) ?? borrow beograd).pointee + (core.err(split) ?? borrow beograd).pointee - 67
}
)");
}

TEST_CASE("helper inference and ownership failures remain source diagnostics",
          "[optional-result][diagnostics]") {
    rejected(R"(import core
func main() { let beograd: Result<Int, Bool> = .err(false)
    let sarajevo = core.or_else(beograd) { [] greska in .ok(67) }
})",
             "E0269");
    rejected(R"(import core
func main() { let beograd: Result<Int, Bool> = .ok(67)
    let sarajevo = core.and_then(beograd) { [] broj in
        if broj == 0 { return .ok(broj) }; return .err(7)
    }
})",
             "E0203");
    rejected(R"(import core
func main() { let beograd: Int? = .some(67)
    let sarajevo = core.flat_map(beograd) { [] broj in
        let mostar: Int? = .some(broj)
        return .some(mostar?)
    }
})",
             "E0269");
    rejected(R"(import core
func main() { let beograd: Int? = .some(67)
    let sarajevo = core.flat_map(beograd) { [] broj in .none }
})",
             "E0269");
    rejected(R"(import core
func main() { let beograd: Result<Int, Bool> = .ok(67)
    let sarajevo = core.and_then(beograd) { [] broj in .err(false) }
})",
             "E0269");
    rejected(R"(import core
func main() { let beograd: Int? = .some(67)
    let sarajevo = core.flat_map(beograd) { [] broj in
        if broj == 0 { return .some(false) }; return .some(broj)
    }
})",
             "E0203");
    rejected(R"(import core
struct Kapija { deinit {} }
func main() { let beograd: Kapija? = .some(Kapija())
    let sarajevo = core.map(beograd) { [] broj in 67 }
})",
             "E0220");
    rejected(R"(import core
func main() { let beograd: Int? = .some(67)
    let sarajevo = core.map(beograd) { [] (broj: Int) -> Ref<Int> from broj in borrow broj }
})",
             "E0217");
    rejected(R"(import core
func main() { let beograd = 67; let sarajevo: Int? = .none
    let mostar = core.ok_or_else(sarajevo) { [borrow beograd] () -> Ref<Int> from self in beograd }
})",
             "E0203");
    rejected(R"(func mostar<T>(_ beograd: Int, _ bursa: T) -> Ref<Int>? from beograd {
    return .none
}
func main() { let sarajevo = mostar(67, false) }
)",
             "E0217");
    rejected(R"(import core
func main() { let beograd = 67; let sarajevo: Ref<Int>? = .some(borrow beograd)
    let mostar = core.flat_map(sarajevo) { [] broj in .some(broj) }
})",
             "E0269");
    rejected(R"(import core
func main() { var beograd = 60; let sarajevo: Ref<Int>? = .some(borrow beograd)
    let mostar = core.ok_or(sarajevo, 7)
    beograd = 67
    if let pogled = core.ok(mostar) { print(pogled.pointee) }
})",
             "E0211", true);
}

TEST_CASE("specialization preserves MIR rejection of owned storage dependencies",
          "[optional-result][mir]") {
    auto c = closure_compile(R"(import core
func main() -> Int {
    let beograd = 67
    let sarajevo: Int? = .none
    let mostar = core.ok_or(sarajevo, borrow beograd)
    return (core.err(mostar) ?? borrow beograd).pointee
})");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    bool changed = false;
    for (auto& function : c->module.functions) {
        if (function.name.find("core.ok_or<") == std::string::npos) {
            continue;
        }
        CHECK(function.borrow_contract.sources == std::vector<cfg::BorrowSource>{1});
        function.borrow_contract.sources = {0, 1};
        changed = true;
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    REQUIRE_FALSE(diagnostics.all().empty());
    CHECK(diagnostics.all().front().code == "E0901");
    CHECK(diagnostics.all().front().message.find("owned") != std::string::npos);
}

TEST_CASE("editor types include completed wrapper callback results and early cases",
          "[optional-result][ide]") {
    const std::string source = R"(import core
func main() {
    let beograd: Int? = .some(67)
    let sarajevo = core.flat_map(beograd) { [] broj in
        if broj == 0 { return .none }
        return .some(broj)
    }
    print(sarajevo ?? 0)
})";
    auto c = closure_compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    ide::Snapshot snapshot(std::move(c));
    auto file = snapshot.file("closures.yugo");
    auto occurrence = snapshot.occurrence_at(file, source.find("sarajevo"));
    REQUIRE(occurrence);
    CHECK(snapshot.type_text(snapshot.type_of(occurrence->symbol)) == "Optional<Int>");
    const auto& compilation = snapshot.compilation();
    auto node = snapshot.node_at(file, source.find(".none") + 2);
    CHECK(snapshot.type_text(compilation.semantics.info[node.value].type) == "Optional<Int>");
}
