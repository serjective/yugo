#include "borrow_harness.h"
#include "collection_support.h"
#include "yugo/mir.h"

using namespace yugo;
using namespace yugo::test;
using E = BorrowExpectation;

namespace {
const std::string prelude = R"(func makeIzmir() -> Int { return 67 }
func read(_ x: borrowing Int) -> Int { return x }
func view(_ x: borrowing Int) -> Ref<Int> from x { return borrow x }
)";
}

TEST_CASE("borrowed computed values live in hidden statement temporaries",
          "[temporaries][borrowing]") {
    const std::vector<BorrowCase> cases{
        {"mostar call", prelude + "func main() -> Int { return read(makeIzmir()) }", E::ValidBoth,
         "", 67},
        {"extended let", prelude + R"(func main() -> Int {
            let v = view(makeIzmir()); return v.pointee })",
         E::ValidBoth, "", 67},
        {"extended var", prelude + R"(func main() -> Int {
            var v = view(makeIzmir()); let other = 7; print(v.pointee); v = borrow other
            return v.pointee + 60 })",
         E::ValidBoth, "", 67},
        {"borrow expression", prelude + R"(func main() -> Int {
            let r = borrow makeIzmir(); return r.pointee })",
         E::ValidBoth, "", 67},
        {"tuple binding", prelude + R"(
            func both(_ a: borrowing Int) -> (Ref<Int>, Int) from a { return (borrow a, 7) }
            func main() -> Int { let (r, n) = both(60); return r.pointee + n })",
         E::ValidBoth, "", 67},
        {"borrowed receiver", R"(struct Mostar { let n: Int; func get() -> Int { return self.n } }
            func main() -> Int { return Mostar(n: 67).get() })",
         E::ValidBoth, "", 67},
        {"member of a computed value", R"(struct Pair { let a: Int; let b: Int }
            func read(_ x: borrowing Int) -> Int { return x }
            func main() -> Int { return read(Pair(a: 60, b: 7).a) + 7 })",
         E::ValidBoth, "", 67},
        {"noncopyable member of a computed value", R"(struct Bosna { let n: Int; deinit {} }
            struct Par { var b: Bosna; let k: Int }
            func read(_ b: borrowing Bosna) -> Int { return b.n }
            func main() -> Int { return read(Par(b: Bosna(n: 60), k: 7).b) + 7 })",
         E::ValidBoth, "", 67},
        {"receiver of a noncopyable member", R"(struct Bosna { let n: Int; deinit {}
                func get() -> Int { return self.n } }
            struct Par { var b: Bosna; let k: Int }
            func main() -> Int { return Par(b: Bosna(n: 67), k: 0).b.get() })",
         E::ValidBoth, "", 67},
        {"copyable read below a noncopyable member", R"(struct Bosna { let n: Int; deinit {} }
            struct Unutra { var b: Bosna; let n: Int }
            struct Spolja { var u: Unutra }
            func main() -> Int { return Spolja(u: Unutra(b: Bosna(n: 7), n: 60)).u.n + 7 })",
         E::ValidBoth, "", 67},
        {"noncopyable element and tuple member of computed values", R"(struct Bosna { let n: Int
                deinit {}; func get() -> Int { return self.n } }
            func niz() -> [Bosna; 2] { return [Bosna(n: 60), Bosna(n: 7)] }
            func par() -> (Bosna, Int) { return (Bosna(n: 6), 1) }
            func read(_ b: borrowing Bosna) -> Int { return b.n }
            func main() -> Int { return read(niz()[0]) + niz()[1].get() + par().0.n - 6 })",
         E::ValidBoth, "", 67},
        {"extended borrow of a noncopyable member", R"(struct Bosna { let n: Int; deinit {} }
            struct Par { var b: Bosna; let k: Int }
            func main() -> Int { let r = borrow Par(b: Bosna(n: 67), k: 0).b; return r.pointee.n })",
         E::ValidBoth, "", 67},
        {"move out of a computed value's member", R"(struct Bosna { let n: Int; deinit {} }
            struct Par { var b: Bosna; let k: Int }
            func main() -> Int { let b = Par(b: Bosna(n: 67), k: 0).b; return b.n })",
         E::MandatoryViolation, "E0220"},
        {"owned argument from a computed array", R"(struct Bosna { let n: Int; deinit {} }
            func niz() -> [Bosna; 2] { return [Bosna(n: 60), Bosna(n: 7)] }
            func take(_ b: Bosna) -> Int { return b.n }
            func main() -> Int { return take(niz()[0]) })",
         E::MandatoryViolation, "E0220"},
        {"condition temporary lives through the body", prelude + R"(
            func find(_ x: borrowing Int) -> Optional<Ref<Int>> from x { return .some(borrow x) }
            func main() -> Int { if let r = find(makeIzmir()) { return r.pointee }; return 0 })",
         E::ValidBoth, "", 67},
        {"propagation in the same statement", prelude + R"(
            func check(_ x: borrowing Int) -> Result<Int, Int> {
                if x == 67 { return .ok(x) }; return .err(x) }
            func run() -> Result<Int, Int> { let v = check(makeIzmir())?; return .ok(v) }
            func main() -> Int { switch run() { case .ok(let v): return v; case .err(let e):
                return e } })",
         E::ValidBoth, "", 67},
        {"iteration over a borrowed temporary", R"(
            func numbers() -> [Int; 3] { return [60, 5, 2] }
            func main() -> Int { var total = 0; for x in borrow numbers() { total += x.pointee }
                return total })",
         E::ValidBoth, "", 67},
        {"escape by assignment", prelude + R"(func main() {
            let outer = 7; var r = borrow outer; r = view(makeIzmir()); print(r.pointee) })",
         E::BorrowViolation, "E0211"},
        {"escape into an outer variable", prelude + R"(func main() {
            let outer = 7; var r = borrow outer
            if true { r = view(makeIzmir()) }
            print(r.pointee) })",
         E::BorrowViolation, "E0211"},
        {"return escapes a temporary", prelude + R"(
            func escape() -> Optional<Ref<Int>> from () { return .some(view(makeIzmir())) })",
         E::BorrowViolation, "E0218"},
        {"inout temporary argument", R"(func bump(_ x: inout Int) { x += 1 }
            func makeIzmir() -> Int { return 67 }
            func main() { bump(&makeIzmir()) })",
         E::MandatoryViolation, "E0216"},
        {"mutating temporary receiver", R"(struct Counter { var n: Int
                mutating func increment() { self.n += 1 } }
            func main() { Counter(n: 66).increment() })",
         E::MandatoryViolation, "E0216"},
        {"exclusive borrow of a temporary", prelude + R"(func main() {
            let r = inout makeIzmir(); r.pointee = 7 })",
         E::MandatoryViolation, "E0216"},
        {"mutable iteration over a temporary", R"(func numbers() -> [Int; 3] { return [60, 5, 2] }
            func main() { for x in inout numbers() { x.pointee += 1 } })",
         E::MandatoryViolation, "E0216"},
        {"borrow of a Void call", "func main() -> Int { let r = borrow print(2); return 67 }",
         E::MandatoryViolation, "E0203"},
        {"deferred borrow of a Void call",
         "func main() -> Int { defer { borrow print(67) }; return 67 }", E::MandatoryViolation,
         "E0203"},
        {"exclusive borrow of a Void call", "func main() { let r = inout print(2) }",
         E::MandatoryViolation, "E0203"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("borrowed temporaries are destroyed at the statement end or after their binding",
          "[temporaries][borrowing][native]") {
    check_native_parity(R"(struct Bosnia { let n: Int; deinit { print(self.n) } }
func make(_ n: Int) -> Bosnia { return Bosnia(n: n) }
func peek(_ b: borrowing Bosnia) -> Ref<Int> from b { return borrow b.n }
func count(_ b: borrowing Bosnia) -> Int { return b.n }
func main() -> Int {
    let first = make(1)
    print(count(make(3)))
    let v = peek(make(2))
    print(v.pointee)
    return 67
})",
                        67, "3\n3\n2\n2\n1\n");
}

TEST_CASE("noncopyable parts of computed values are borrowed in place",
          "[temporaries][borrowing][native]") {
    check_native_parity(R"(struct Bosna {
    let n: Int
    deinit { print(self.n) }
    func get() -> Int { return self.n }
}
struct Par { var b: Bosna; var c: Bosna }
func make(_ n: Int) -> Par { return Par(b: Bosna(n: n), c: Bosna(n: n + 1)) }
func peek(_ b: borrowing Bosna) -> Ref<Int> from b { return borrow b.n }
func main() -> Int {
    let whole = make(1)
    print(make(3).b.get() * 10)
    let v = peek(make(5).c)
    print(v.pointee * 10)
    return whole.b.n + 66
})",
                        67, "30\n4\n3\n60\n6\n5\n2\n1\n");
    collection_test::execute(R"(import core
var nis_padovi: Int = 0
struct Cvor {
    let broj: Int
    deinit { unsafe { nis_padovi += 1 } }
}
struct Unutra { var bafer: core.Buffer<Int>; var cvor: Cvor; let broj: Int }
struct Paket { var unutra: Unutra; var vlasnik: Unique<Cvor> }
func napravi() -> Paket {
    var bafer = core.buffer<Int>(capacity: 4)
    bafer.append(60)
    bafer.append(7)
    return Paket(unutra: Unutra(bafer: consume bafer, cvor: Cvor(broj: 7), broj: 60),
                 vlasnik: core.unique(Cvor(broj: 67)))
}
func rezultat() -> Result<Paket, Int> { return .ok(napravi()) }
func mozda() -> Paket? { return .some(napravi()) }
func iz_rezultata() -> Result<Int, Int> { return .ok(rezultat()?.unutra.bafer.count()) }
func iz_opcije() -> Int? { return .some(mozda()?.unutra.bafer.count()) }
func pregledaj(_ c: borrowing Cvor) -> Int { return c.broj }
func pogled() -> Int {
    let p = borrow napravi().unutra.cvor
    unsafe { assert(nis_padovi == 6) }
    return p.pointee.broj
}
func main() -> Int {
    assert(napravi().unutra.bafer.count() == 2)
    unsafe { assert(nis_padovi == 2) }
    assert(napravi().unutra.broj + pregledaj(napravi().unutra.cvor) == 67)
    unsafe { assert(nis_padovi == 6) }
    assert(pogled() == 7 && napravi().vlasnik.pointee.broj == 67)
    unsafe { assert(nis_padovi == 10) }
    switch iz_rezultata() {
    case .ok(let broj): assert(broj == 2)
    case .err(let _greska): assert(false)
    }
    assert((iz_opcije() ?? 0) == 2)
    unsafe { assert(nis_padovi == 14) }
    return 67
}
)");
}

TEST_CASE("moving a noncopyable part out of a temporary is a source error",
          "[temporaries][diagnostics]") {
    auto c = borrow_compile(R"(struct Bosna { let n: Int; deinit {} }
struct Par { var b: Bosna; let k: Int }
func make() -> Par { return Par(b: Bosna(n: 67), k: 0) }
func main() -> Int { let b = make().b; return b.n })",
                            true);
    REQUIRE_FALSE(c->ok());
    REQUIRE(c->diagnostics.all().size() == 1);
    const auto& moved = c->diagnostics.all()[0];
    CHECK(moved.code == "E0220");
    CHECK(c->sources.text(moved.span) == "make().b");
    CHECK(moved.message == "'Main.Bosna' cannot be moved out of a temporary value; partial field "
                           "moves are not supported");
    REQUIRE(moved.labels.size() == 1);
    CHECK(c->sources.text(moved.labels[0].span) == "make()");
    REQUIRE_FALSE(moved.notes.empty());
    CHECK(moved.notes[0].find("borrow it where it is") != std::string::npos);
    CHECK(c->diagnostics.render_json(c->sources).find("E0220") != std::string::npos);
    const std::string kutija =
        "struct Kutija<T> { let v: T }\n"
        "func kutija<T>(_ v: T) -> Kutija<T> { return Kutija(v: consume v) }\n";
    auto generic =
        borrow_compile(kutija + "func izvuci<T>(_ v: T) -> T { return kutija(consume v).v }", true);
    REQUIRE_FALSE(generic->ok());
    REQUIRE(generic->diagnostics.all().size() == 1);
    CHECK(generic->diagnostics.all()[0].code == "E0220");
    REQUIRE(generic->diagnostics.all()[0].notes.size() == 2);
    CHECK(generic->diagnostics.all()[0].notes[1] ==
          "if copying is part of this function's contract, declare 'T: Copyable'");
    auto bounded = borrow_compile(kutija + "func izvuci<T: Copyable>(_ v: T) -> T { return "
                                           "kutija(consume v).v }\nfunc main() -> Int { return "
                                           "izvuci(67) }",
                                  true);
    INFO(bounded->diagnostics.render_text(bounded->sources));
    REQUIRE(bounded->ok());
    CHECK(mir::interpret(bounded->module).result == 67);
}

TEST_CASE("borrowed temporaries are hidden, named and diagnosed precisely",
          "[temporaries][borrowing][diagnostics]") {
    auto c = borrow_compile(prelude + "func main() -> Int { let v = view(makeIzmir()); return "
                                      "v.pointee }",
                            false);
    REQUIRE(c->ok());
    bool hidden = false;
    for (const auto& function : c->module.functions) {
        for (const auto& local : function.locals) {
            if (local.name.starts_with("$borrow")) {
                hidden = true;
                CHECK(local.origin == cfg::LocalOrigin::Synthesized);
            }
        }
    }
    CHECK(hidden);
    auto escape = borrow_compile(prelude + R"(func main() {
    let outer = 7
    var r = borrow outer
    r = view(makeIzmir())
    print(r.pointee)
})",
                                 true);
    REQUIRE_FALSE(escape->ok());
    const auto& diagnostic = escape->diagnostics.all()[0];
    CHECK(diagnostic.code == "E0211");
    CHECK(diagnostic.message == "a borrowed temporary is destroyed here while a view of it is "
                                "still needed");
    REQUIRE_FALSE(diagnostic.notes.empty());
    CHECK(diagnostic.notes.back().find("bind it with 'let'") != std::string::npos);
    auto json = escape->diagnostics.render_json(escape->sources);
    CHECK(json.find("borrowed temporary") != std::string::npos);
    auto inout = borrow_compile("func bump(_ x: inout Int) { x += 1 }\nfunc main() { bump(&(60 + "
                                "7)) }",
                                true);
    REQUIRE_FALSE(inout->ok());
    CHECK(inout->diagnostics.all()[0].code == "E0216");
    REQUIRE_FALSE(inout->diagnostics.all()[0].notes.empty());
    CHECK(inout->diagnostics.all()[0].notes[0].find("'var'") != std::string::npos);
}

TEST_CASE("borrowed temporaries survive an await in their statement",
          "[temporaries][borrowing][native]") {
    collection_test::execute(R"(import core
import task
async func sarajevo(_ values: borrowing [Int; 3]) -> Int {
    await task.yield_now()
    return values[0] + values[1] + values[2]
}
func numbers() -> [Int; 3] { return [60, 5, 2] }
async func istanbul() -> Int { return await sarajevo(numbers()) }
func main() -> Int { return task.block_on(istanbul()) })");
}

TEST_CASE("a borrowed switch subject's temporary is released by early exits from its arms",
          "[temporaries][borrowing][native][patterns]") {
    check_native_parity(R"(struct Kapija { let id: Int; deinit { print(self.id) } }
enum Most { case otvoren(Kapija); case zatvoren }
func napravi(_ id: Int) -> Most { if id > 0 { return .otvoren(Kapija(id: id)) }; return .zatvoren }
func pogledaj(_ id: Int) -> Int {
    switch borrow napravi(id) {
    case .otvoren(let k): return k.pointee.id
    case .zatvoren: return 0
    }
}
func petlja() -> Int {
    var n = 0
    var i = 0
    while i < 4 {
        i += 1
        switch borrow napravi(i - 2) {
        case .otvoren(let k): if k.pointee.id == 2 { break }; n += k.pointee.id
        case .zatvoren: continue
        }
    }
    return n
}
func main() -> Int { return pogledaj(60) + petlja() + 6 })",
                        67, "60\n1\n2\n");
}
