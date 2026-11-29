#include "borrow_harness.h"
#include "yugo/backend.h"
#include "yugo/cfg/loans.h"

using namespace yugo;
using namespace yugo::test;
using E = BorrowExpectation;

TEST_CASE("borrow states forget temporary presence after its final possible drop",
          "[borrowing][expansion][bytecode]") {
    std::string source = R"(
import builtin
func classify(_ bytes: ReadSpan<u8>) -> Int {
    var index = 0
    var total = 0
    while index < bytes.count {
        let value = bytes[index]
)";
    for (int value = 1; value <= 12; ++value) {
        source += "if value == " + std::to_string(value) + " { total += " + std::to_string(value) +
                  " }\n";
    }
    source += R"(
        index += 1
    }
    return total
}
func main() -> Int {
    let bytes: [u8; 6] = [7, 12, 12, 12, 12, 12]
    return classify(builtin.read_span<u8, 6>(bytes))
}
)";
    check_borrow_case({"loop dispatch", source, E::ValidBoth, "", 67});
    check_borrow_case({"conditional storage still ends", R"(
        func bad(_ flag: Bool) {
            let outer = 67
            var view = borrow outer
            if flag { let inner = 7; view = borrow inner }
            print(view.pointee)
        })",
                       E::BorrowViolation, "E0211"});
}

TEST_CASE("borrow harness covers descriptor rebinding and correlated paths",
          "[borrowing][expansion]") {
    const std::vector<BorrowCase> cases{
        {"strong update", R"(func main() -> Int { var x = 1; let y = 67;
            var r = borrow x; r = borrow y; x = 7; return r.pointee })",
         E::ValidBoth, "", 67},
        {"old aliases keep their origin", R"(func main() { var x = 1; let y = 67;
            var r = borrow x; let alias = r; r = borrow y; x = 7; print(alias.pointee) })",
         E::BorrowViolation, "E0211"},
        {"exclusive whole transfer", R"(func main() -> Int { var x = 1; var y = 60;
            var r = inout x; r = inout y; r.pointee += 7; return r.pointee })",
         E::ValidBoth, "", 67},
        {"old exclusive reborrow", R"(func main() { var x = 1; var y = 60;
            var r = inout x; let alias = borrow r.pointee; r = inout y; x = 7;
            print(alias.pointee) })",
         E::BorrowViolation, "E0211"},
        {"repeated branch correlation", R"(func f(_ flag: Bool) -> Int {
            var x = 60; var y = 7; var r = borrow x;
            if flag { r = borrow y }
            if flag { x = 67 } else { y = 67 }
            return r.pointee
        }
        func main() -> Int { return f(false) + f(true) })",
         E::ValidBoth, "", 67},
        {"mutation destroys correlation", R"(func f(_ flag: Bool) {
            var x = 60; var y = 7; var r = borrow x; var condition = flag;
            if condition { r = borrow y }; condition = !condition;
            if condition { x = 67 } else { y = 67 }; print(r.pointee)
        })",
         E::BorrowViolation, "E0211"},
        {"branch absence has no payload loan", R"(func maybe(_ flag: Bool, _ x: borrowing Int)
            -> Optional<Ref<Int>> from x { if flag { return .some(borrow x) }; return .none }
            func f(_ flag: Bool) -> Int { var x = 60; let r = maybe(flag, x);
                switch r { case .none: x = 67; return x; case .some(let v): return v.pointee }
            }; func main() -> Int { return f(false) })",
         E::ValidBoth, "", 67},
        {"loop replacement", R"(func main() -> Int { var x = 1; var y = 67;
            var r = borrow x; var i = 0;
            while i < 3 { r = borrow y; x = i; print(r.pointee); i += 1 }
            return y })",
         E::ValidBoth, "", 67},
        {"loop old alias survives", R"(func f(_ n: Int) { var x = 1; let y = 67;
            var r = borrow x; let old = r; var i = 0;
            while i < n { r = borrow y; x = i; i += 1 }; print(old.pointee)
        })",
         E::BorrowViolation, "E0211"},
        {"span rebinding", R"(import builtin
            func main() -> Int { var a = [1, 2]; let b = [67, 7];
                var span = builtin.read_span<Int, 2>(a);
                span = builtin.read_span<Int, 2>(b); a[0] = 7; return span[0] })",
         E::ValidBoth, "", 67},
        {"exclusive span rebinding", R"(import builtin
            func main() -> Int { var a = [1, 2]; var b = [60, 7];
                var span = builtin.write_span<Int, 2>(&a);
                span = builtin.write_span<Int, 2>(&b); span[0] += span[1]; return span[0] })",
         E::ValidBoth, "", 67},
        {"mutable payload pattern", R"(func main() -> Int { let x = 1; let y = 67;
            let wrapped: Optional<Ref<Int>> = .some(borrow x);
            switch wrapped { case .none: return 1;
                case .some(var r): r = borrow y; return r.pointee } })",
         E::ValidBoth, "", 67},
        {"mutable tuple destructuring", R"(func main() -> Int { let x = 1; let y = 67;
            var (r, n) = (borrow x, 7); r = borrow y; return r.pointee })",
         E::ValidBoth, "", 67},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("borrow harness covers scoped records arrays and uniform contracts",
          "[borrowing][expansion]") {
    const std::vector<BorrowCase> cases{
        {"record components", R"(scoped struct View { let r: Ref<Int>; let count: Int }
            func main() -> Int { var x = 60; let v = View(r: borrow x, count: 7);
            print(v.r.pointee); x += v.count; return x })",
         E::ValidBoth, "", 67},
        {"nested arrays and fields", R"(scoped struct View { let refs: [Ref<Int>; 2] }
            func main() -> Int { var x = 60; let y = 7; let v = View(refs: [borrow x, borrow y]);
            print(v.refs[0].pointee); x = 67; return x + v.refs[1].pointee - 7 })",
         E::ValidBoth, "", 67},
        {"array slots are not referents", R"(func main() { var x = 67;
            let refs = [borrow x, borrow x]; print(refs[0].pointee); x = 7;
            print(refs[1].pointee) })",
         E::BorrowViolation, "E0211"},
        {"exclusive descriptors in arrays", R"(func main() -> Int { var x = 60; var y = 7;
            let refs = [inout x, inout y]; refs[0].pointee += refs[1].pointee;
            return refs[0].pointee })",
         E::ValidBoth, "", 67},
        {"multiple sources", R"(scoped struct Pair { let a: Ref<Int>; let b: Ref<Int> }
            func pair(_ a: borrowing Int, _ b: borrowing Int) -> Pair from (b, a) {
                return Pair(a: borrow a, b: borrow b)
            }
            func main() -> Int { let x = 60; let y = 7; let p = pair(x, y);
                return p.a.pointee + p.b.pointee })",
         E::ValidBoth, "", 67},
        {"uniform call boundary", R"(func pair(_ a: borrowing Int, _ b: borrowing Int)
            -> (Ref<Int>, Ref<Int>) from (a, b) { return (borrow a, borrow b) }
            func main() { var x = 60; var y = 7; let p = pair(x, y); x = 67; print(p.1.pointee) })",
         E::BorrowViolation, "E0211"},
        {"from excludes locals", R"(func f(_ a: borrowing Int, _ b: borrowing Int)
            -> Ref<Int> from (a, b) { let x = 67; return borrow x })",
         E::BorrowViolation, "E0218"},
        {"duplicate source",
         "func f(_ x: borrowing Int) -> Ref<Int> from (x, x) { return borrow x }",
         E::MandatoryViolation, "E0217"},
        {"unknown source", "func f(_ x: borrowing Int) -> Ref<Int> from (x, y) { return borrow x }",
         E::MandatoryViolation, "E0217"},
        {"owned source",
         "func f(_ x: Int, _ y: borrowing Int) -> Ref<Int> from (x, y) { return borrow y }",
         E::MandatoryViolation, "E0217"},
        {"owned result", "func f(_ x: Int) -> Int from x { return x }", E::MandatoryViolation,
         "E0217"},
        {"independent result", "func f(_ x: borrowing Int) -> Ref<Int> from () { return borrow x }",
         E::BorrowViolation, "E0218"},
        {"mutable field", "scoped struct Tirana { var r: Ref<Int> }", E::ValidBoth},
        {"method",
         "scoped struct Sarajevo { let r: Ref<Int>; func get() -> Int { return self.r.pointee } }",
         E::ValidBoth},
        {"deinit", "scoped struct Bad { let n: Int; deinit {} }", E::MandatoryViolation, "E0217"},
        {"noncopyable metadata", "struct R { deinit {} }; scoped struct Held { let r: R }",
         E::ValidBoth},
        {"guard field", "scoped struct Bad { let r: KutuReadGuard<Int> }", E::MandatoryViolation,
         "E0217"},
        {"guard array", "func f(_ r: [KutuReadGuard<Int>; 2]) {}", E::MandatoryViolation, "E0217"},
        {"mutable wrapper",
         "func main() -> Int { let x = 67; var r: Optional<Ref<Int>> = .some(borrow x); r = .none; "
         "return x }",
         E::ValidBoth, "", 67},
        {"borrowed aggregate of views",
         "scoped struct V { let r: Ref<Int> }; func f(_ v: borrowing V) {}", E::ValidBoth},
        {"no borrowed bare descriptor", "func f(_ v: borrowing Ref<Int>) {}", E::MandatoryViolation,
         "E0217"},
        {"extended borrowed temporary",
         "func f(_ x: borrowing Int) -> Ref<Int> from x { return borrow x }; func main() -> Int { "
         "let r = f(67); return r.pointee }",
         E::ValidBoth, "", 67},
        {"descriptor element writes",
         "func main() { let x = 67; let refs = [borrow x]; refs[0] = borrow x }",
         E::MandatoryViolation, "E0206"},
        {"scoped enum", "scoped enum Held { case value(Int) }", E::ValidBoth},
        {"view payload heap owner",
         "scoped struct V { let r: Ref<Int> }; func f(_ owner: Shared<V>) {}", E::ValidBoth},
        {"exclusive view payload heap owner",
         "scoped struct V { let r: MutRef<Int> }; func f(_ owner: Shared<V>) {}",
         E::MandatoryViolation, "E0270"},
        {"weak view payload", "scoped struct V { let r: Ref<Int> }; func f(_ owner: Weak<V>) {}",
         E::MandatoryViolation, "E0270"},
        {"exclusive array partial move",
         "func main() { var x = 67; let refs = [inout x]; let r = consume refs[0] }",
         E::MandatoryViolation},
        {"exclusive descriptor copy", "func main() { var x = 67; var r = inout x; let alias = r }",
         E::MandatoryViolation},
        {"whole array transfer", R"(func main() -> Int { var x = 67; let refs = [inout x];
            let moved = consume refs; return moved[0].pointee })",
         E::ValidBoth, "", 67},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("borrow harness covers integer index snapshots and equality facts",
          "[borrowing][expansion]") {
    const std::string prefix = "func add(_ a: inout Int, _ b: inout Int) { a += b }\n";
    const std::vector<BorrowCase> cases{
        {"explicit inequality", prefix + R"(func f(_ i: Int, _ j: Int) -> Int {
            var a = [60, 7]; if i != j { add(&a[i], &a[j]) }; return a[0]
        }; func main() -> Int { return f(0, 1) })",
         E::ValidBoth, "", 67},
        {"negated equality", prefix + R"(func f(_ i: Int, _ j: Int) {
            var a = [60, 7]; if !(i == j) { add(&a[i], &a[j]) }
        })",
         E::ValidBoth},
        {"early return", prefix + R"(func f(_ i: Int, _ j: Int) {
            var a = [60, 7]; if i == j { return }; add(&a[i], &a[j])
        })",
         E::ValidBoth},
        {"short circuit", prefix + R"(func f(_ i: Int, _ j: Int, _ flag: Bool) {
            var a = [60, 7]; if flag && i != j { add(&a[i], &a[j]) }
        })",
         E::ValidBoth},
        {"unknown indices", prefix + R"(func f(_ i: Int, _ j: Int) {
            var a = [60, 7]; add(&a[i], &a[j])
        })",
         E::BorrowViolation, "E0211"},
        {"same indices", prefix + R"(func main() { var a = [60, 7]; add(&a[0], &a[0]) })",
         E::BorrowViolation, "E0211"},
        {"assignment invalidates inequality", prefix + R"(func f(_ i: Int, _ j: Int) {
            var a = [60, 7]; var k = i; if k != j { k = j; add(&a[k], &a[j]) }
        })",
         E::BorrowViolation, "E0211"},
        {"inout call invalidates inequality",
         prefix + R"(func change(_ x: inout Int, _ y: Int) { x = y }
            func f(_ i: Int, _ j: Int) { var a = [60, 7]; var k = i;
                if k != j { change(&k, j); add(&a[k], &a[j]) }
        })",
         E::BorrowViolation, "E0211"},
        {"captured index survives reassignment", R"(func f(_ i: Int, _ j: Int) {
            var a = [60, 7]; var k = i; if k != j {
                let r = borrow a[k]; k = j; a[k] = 67; print(r.pointee)
            }
        })",
         E::ValidBoth},
        {"loop capture rejects stale indices", R"(func main() { var a = [60, 7]; var k = 0;
            var r = borrow a[0]; while k < 2 {
                r = borrow a[k]; a[1] = 67; print(r.pointee); k += 1
            }
        })",
         E::BorrowViolation, "E0211"},
        {"subspan index differs from parent coordinate", R"(import builtin
            func main() { var a = [60, 7]; let span = builtin.write_span<Int, 2>(&a);
                let (left, right) = builtin.split_write<Int>(consume span, 1);
                let r = borrow right[0]; a[1] = 67; print(r.pointee)
            })",
         E::BorrowViolation, "E0211"},
        {"two subspan index spaces", R"(import builtin
            func tail(_ s: WriteSpan<Int>) -> ReadSpan<Int> from s {
                let (left, right) = builtin.split_write<Int>(consume s, 1);
                return builtin.read_only<Int>(consume right)
            }
            func main() { var a = [60, 7]; let span = tail(builtin.write_span<Int, 2>(&a));
                let r = borrow span[0]; a[1] = 67; print(r.pointee)
            })",
         E::BorrowViolation, "E0211"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("borrow scalar facts hold only for certainly selected components",
          "[borrowing][expansion]") {
    const std::string prefix = "func add(_ a: inout Int, _ b: inout Int) { a += b }\n";
    const std::vector<BorrowCase> cases{
        {"sarajevo unknown-index scalar", prefix + R"(func sarajevo(_ i: Int) -> Int {
            var a = [4, 7]; a[i] = 5; var b = [0, 0, 0, 0, 67, 0];
            add(&b[a[0]], &b[4]); return b[4]
        }; func main() -> Int { return sarajevo(1) })",
         E::BorrowViolation, "E0211"},
        {"sarajevo symbolic-index scalar", prefix + R"(func sarajevo(_ i: Int) -> Int {
            var a = [4, 7]; a[i] = 5; var b = [0, 0, 0, 0, 67, 0];
            add(&b[a[i]], &b[4]); return b[5]
        }; func main() -> Int { return sarajevo(1) })",
         E::ValidBoth, "", 67},
        {"constructed elements stay distinct", prefix + R"(func main() -> Int {
            let a = [4, 7]; var b = [0, 0, 0, 0, 60, 0, 0, 7];
            add(&b[a[0]], &b[a[1]]); return b[4]
        })",
         E::ValidBoth, "", 67},
        {"unrelated element read is uncertain", prefix + R"(func f(_ i: Int) -> Int {
            var a = [4, 7]; a[i] = 5; var b = [0, 0, 0, 0, 0, 0, 0, 0];
            add(&b[a[1]], &b[7]); return b[7]
        })",
         E::BorrowViolation, "E0211"},
        {"known distinct index keeps other elements", prefix + R"(func f(_ i: Int) -> Int {
            var a = [4, 7]; var b = [0, 0, 0, 0, 60, 7, 0, 0];
            if i != 0 { a[i] = 5; add(&b[a[0]], &b[5]) }; return b[4]
        }; func main() -> Int { return f(1) })",
         E::ValidBoth, "", 67},
        {"equality identifies the written element", prefix + R"(func f(_ i: Int) -> Int {
            var a = [4, 7]; a[i] = 5; var b = [0, 0, 0, 0, 67, 0];
            if i == 0 { add(&b[a[0]], &b[4]) }; return b[5]
        }; func main() -> Int { return f(0) })",
         E::ValidBoth, "", 67},
        {"repeated initializer is not a per-element fact", prefix + R"(func f(_ i: Int) {
            var a = [4; 2]; a[i] = 5; var b = [0, 0, 0, 0, 0, 0];
            add(&b[a[0]], &b[5])
        })",
         E::BorrowViolation, "E0211"},
        {"retired index snapshot", prefix + R"(func main() {
            var a = [4, 7]; var i = 0; while i < 2 { a[i] = 5; i += 1 };
            var b = [0, 0, 0, 0, 0, 0]; add(&b[a[0]], &b[5])
        })",
         E::BorrowViolation, "E0211"},
        {"retired tag snapshot", R"(func add(_ a: inout Int, _ b: inout Int) { a += b }
            func main() { var a: [Optional<Int>; 2] = [.some(4), .some(7)]; var i = 1;
                while i < 2 { a[i] = .none; i += 1 }
                var b = [0, 0, 0, 0, 0, 0, 0, 0]
                if let x = a[0] { add(&b[x], &b[4]) }
            })",
         E::BorrowViolation, "E0211"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("borrow analysis reports deterministic work and rejects exhausted budgets",
          "[borrowing][expansion][mir]") {
    auto c = borrow_compile("func main() -> Int { let x = 67; let r = borrow x; return r.pointee }",
                            false);
    REQUIRE(c->ok());
    for (const auto& timing : c->timings) {
        CHECK(timing.phase != "borrow-contracts");
        CHECK(timing.phase != "borrow-check");
    }
    auto before = mir::dump(c->module);
    cfg::borrow::Report first, second;
    Diagnostics diagnostics;
    REQUIRE(cfg::check_borrows(c->module, diagnostics, &first));
    REQUIRE(cfg::check_borrows(c->module, diagnostics, &second));
    CHECK(first.states == second.states);
    CHECK(first.work == second.work);
    CHECK(first.states > 0);
    CHECK(first.loans > 0);
    CHECK(mir::dump(c->module) == before);
    cfg::borrow::Limits limits;
    limits.states = 2;
    Diagnostics exhausted;
    CHECK_FALSE(cfg::check_borrows(c->module, exhausted, nullptr, limits));
    REQUIRE(exhausted.all().size() == 1);
    CHECK(exhausted.all()[0].code == "E0900");
    CHECK(mir::dump(c->module) == before);
    auto plain = borrow_compile("func main() -> Int { return 67 }", false);
    REQUIRE(plain->ok());
    cfg::borrow::Report empty;
    REQUIRE(cfg::check_borrows(plain->module, diagnostics, &empty));
    CHECK(empty.states == 0);
    CHECK(empty.work == 0);
}

TEST_CASE("borrow array facts scale with selected components rather than extent",
          "[borrowing][expansion]") {
    std::optional<cfg::borrow::Report> previous;
    for (auto extent : {16, 1000000}) {
        auto c = borrow_compile("func first(_ refs: [Ref<Int>; " + std::to_string(extent) +
                                    "]) -> Ref<Int> from refs { return refs[0] }",
                                false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        cfg::borrow::Report report;
        Diagnostics diagnostics;
        REQUIRE(cfg::check_borrows(c->module, diagnostics, &report));
        if (previous) {
            CHECK(report.states == previous->states);
            CHECK(report.loans == previous->loans);
            CHECK(report.cells == previous->cells);
        }
        previous = report;
    }
}

TEST_CASE("MIR independently validates borrowing contracts and descriptor storage",
          "[borrowing][expansion][mir]") {
    const auto source = R"(scoped struct View { let r: Ref<Int> }
        func view(_ a: borrowing Int, _ b: borrowing Int) -> View from (a, b) {
            return View(r: borrow a)
        }
        func main() { let a = 67; let b = 7; let v = view(a, b); print(v.r.pointee) })";
    for (unsigned mutation = 0; mutation < 6; ++mutation) {
        auto c = borrow_compile(source, false);
        REQUIRE(c->ok());
        auto function =
            std::find_if(c->module.functions.begin(), c->module.functions.end(),
                         [](const auto& function) { return !function.borrow_contract.empty(); });
        REQUIRE(function != c->module.functions.end());
        if (mutation == 0) {
            function->borrow_contract.sources.clear();
        } else if (mutation == 1) {
            function->borrow_contract.sources = {0, 0};
        } else if (mutation == 2) {
            function->borrow_contract.sources = {1, 0};
        } else if (mutation == 3) {
            function->borrow_contract.sources = {67};
        } else if (mutation == 4) {
            c->module.types.record(function->result).destructor = mir::FunctionId{1};
        } else {
            c->module.types.record(function->result).scoped = false;
        }
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
    }
}

TEST_CASE("borrow diagnostics explain the origin and dependent use in JSON",
          "[borrowing][expansion][diagnostics]") {
    auto c = borrow_compile(R"(func main() {
        var x = 67
        var r = borrow x
        let old = r
        x = 7
        print(old.pointee)
    })",
                            true);
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    CHECK(diagnostic.code == "E0211");
    REQUIRE(diagnostic.labels.size() >= 2);
    CHECK(c->sources.text(diagnostic.labels[0].span) == "borrow x");
    CHECK(c->sources.text(diagnostic.labels[1].span).find("old") != std::string_view::npos);
    CHECK(diagnostic.fixes.empty());
    auto json = c->diagnostics.render_json(c->sources);
    CHECK(json.find("E0211") != std::string::npos);
    CHECK(json.find("dependent use") != std::string::npos);
}

static constexpr auto expanded_native = R"(
import builtin
struct Resource { let n: Int; deinit { print(self.n) } }
scoped struct Window<T> { let data: ReadSpan<T>; let count: Int }
scoped struct Pair { let left: MutRef<Int>; let right: MutRef<Int> }
scoped struct Snapshot { let ref: Ref<Int>; let owner: Shared<Resource> }
func window<T, const N: Int>(_ data: borrowing [T; N]) -> Window<T> from data {
    return Window<T>(data: builtin.read_span<T, N>(data), count: N)
}
func pair(_ values: inout [Int; 2]) -> Pair from values {
    return Pair(left: inout values[0], right: inout values[1])
}
func main() -> Int {
    var values = [60, 7]
    let p = pair(&values)
    p.left.pointee += p.right.pointee
    let v = window<Int, 2>(values)
    assert(v.data[0] == 67)
    assert(v.count == 2)
    let refs = [borrow values[0], borrow values[1]]
    var ref = refs[1]
    ref = refs[0]
    assert(ref.pointee == 67)
    let allocator = builtin.system_allocator()
    let allocation = builtin.try_shared<Resource>(Resource(n: 67), allocator)
    switch consume allocation {
    case .err(let value): drop(value); return 1
    case .ok(let owner):
        let snapshot = Snapshot(ref: borrow values[0], owner: owner)
        let copy = snapshot
        assert(copy.owner.pointee.n == copy.ref.pointee)
    }
    values[1] = 0
    return values[0]
}
)";

TEST_CASE("expanded scoped descriptors preserve native ownership across modes and profiles",
          "[borrowing][expansion][native]") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        std::optional<std::string> canonical;
        for (bool checking : {true, false}) {
            auto c = borrow_compile(expanded_native, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto expected = mir::interpret(c->module);
            INFO(expected.error);
            REQUIRE(expected.ok());
            CHECK(expected.result == 67);
            CHECK(expected.output == "67\n");
            auto dump = mir::dump(c->module);
            dump.erase(0, dump.find('\n'));
            if (canonical) {
                CHECK(*canonical == dump);
            } else {
                canonical = dump;
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto object = directory.path() / "scoped.o";
                auto binary = directory.path() / "scoped";
                auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                         {OutputKind::Object, optimization, true});
                INFO(c->diagnostics.render_text(c->sources));
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                auto link = run_process(
                    {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
                INFO(link.err);
                REQUIRE(link.ok());
                auto run = run_process({binary.string()});
                INFO(run.err);
                CHECK(run.exit_code == 67);
                CHECK(run.out == expected.output);
            }
#endif
        }
    }
}

TEST_CASE("returned descriptor arrays retain proven component partitions",
          "[borrowing][expansion]") {
    check_borrow_case({"array result partitions", R"(
        func refs(_ a: inout [Int; 2]) -> [MutRef<Int>; 2] from a {
            return [inout a[0], inout a[1]]
        }
        func add(_ x: inout Int, _ y: inout Int) { x += y }
        func forward(_ a: inout [Int; 2]) -> [MutRef<Int>; 2] from a { return refs(&a) }
        func main() -> Int { var a = [60, 7]; let r = forward(&a);
            add(&r[0].pointee, &r[1].pointee); return r[0].pointee }
    )",
                       E::ValidBoth, "", 67});
    check_borrow_case({"unknown array result selection", R"(
        func refs(_ a: inout [Int; 2]) -> [MutRef<Int>; 2] from a {
            return [inout a[0], inout a[1]]
        }
        func add(_ x: inout Int, _ y: inout Int) { x += y }
        func f(_ i: Int, _ j: Int) { var a = [60, 7]; let r = refs(&a);
            add(&r[i].pointee, &r[j].pointee) }
    )",
                       E::BorrowViolation, "E0211"});
}

TEST_CASE("symbolic size inputs retain identity for index proofs",
          "[borrowing][expansion][generics]") {
    check_borrow_case({"generic index identities", R"(
        func add(_ x: inout Int, _ y: inout Int) { x += y }
        func update<const I: Int, const J: Int>(_ values: inout [Int; 2]) {
            if I != J { add(&values[I], &values[J]) }
        }
        func main() -> Int { var a = [60, 7]; update<0, 1>(&a); return a[0] }
    )",
                       E::ValidBoth, "", 67});
    check_borrow_case({"unused generic cannot assume distinct size inputs", R"(
        func add(_ x: inout Int, _ y: inout Int) { x += y }
        func update<const I: Int, const J: Int>(_ values: inout [Int; 2]) {
            add(&values[I], &values[J])
        }
    )",
                       E::BorrowViolation, "E0211"});
}

TEST_CASE("loop heads join their states instead of exhausting the budget",
          "[borrowing][expansion]") {
    auto interpreter = [](bool held) {
        std::string source = R"(
import builtin
func run(_ code: ReadSpan<Int>) -> Int {
    var storage = [0; 64]
    var sp = 32
    var pc = 0
)";
        if (held) {
            source += "    let first = borrow storage[32]\n";
        }
        source += R"(
    while pc < 4 {
        let op = code[pc]
        pc += 1
        switch op {
)";
        for (int arm = 0; arm < 12; ++arm) {
            source += "        case " + std::to_string(arm) + ": storage[sp] += 1; sp -= 1\n";
        }
        source += R"(        default: sp += 1
        }
    }
)";
        source += held ? "    return first.pointee\n" : "    return storage[sp]\n";
        source += R"(}
func main() -> Int {
    let code = [0, 1, 2, 3]
    return run(builtin.read_span<Int, 4>(code)) + 67
}
)";
        return source;
    };
    check_borrow_case({"interpreter loop", interpreter(false), E::ValidBoth, "", 67});
    check_borrow_case(
        {"view held across the loop", interpreter(true), E::BorrowViolation, "E0211"});
    check_borrow_case({"list walk", R"(
struct Node { let value: Int; let next: Unique<Node>? }
func last_value(_ head: borrowing Node) -> Int {
    var node: Ref<Node> = borrow head
    while case .some(let next) = borrow node.pointee.next { node = borrow *next.pointee }
    return node.pointee.value
}
func main() -> Int { return last_value(Node(value: 67, next: .none)) }
)",
                       E::ValidBoth, "", 67});
}

TEST_CASE("initialization analysis scales to long functions and wide matches",
          "[borrowing][expansion][mir]") {
    // Each statement's checked arithmetic branches to a trap, so temporaries cross blocks.
    std::string straight = "func big(_ x: u64) -> u64 {\n    var a: u64 = x\n    var b: u64 = 67\n";
    for (int i = 0; i < 3000; ++i) {
        straight += i % 2 ? "    a = (a ^ b) % 1000003 + " + std::to_string(i) + "\n"
                          : "    b = (b ^ a) % 999983 + " + std::to_string(i) + "\n";
    }
    straight += "    return a ^ b\n}\nfunc main() -> Int { return Int(big(7) & 0) + 67 }\n";
    std::string wide = "enum Kapija {\n";
    for (int i = 0; i < 1000; ++i) {
        wide += "    case k" + std::to_string(i) + "(u64)\n";
    }
    wide += "}\nfunc open(_ kapija: Kapija) -> u64 {\n    switch kapija {\n";
    for (int i = 0; i < 1000; ++i) {
        wide +=
            "    case .k" + std::to_string(i) + "(let v): return v &+ " + std::to_string(i) + "\n";
    }
    wide += "    }\n}\nfunc main() -> Int { return Int(open(.k999(0)) - 932) }\n";
    for (const auto& source : {straight, wide}) {
        auto c = borrow_compile(source, true);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module, {}, 20000000);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
    }
}

TEST_CASE("initialization analysis reports an exhausted budget as E0900",
          "[borrowing][expansion][mir]") {
    auto c = borrow_compile(R"(
func ohrid(_ flag: Bool) -> Int {
    var total = 60
    if flag { total += 7 }
    return total
}
func main() -> Int { return ohrid(true) }
)",
                            true);
    REQUIRE(c->ok());
    const mir::Function* ohrid = nullptr;
    for (const auto& function : c->module.functions) {
        if (function.name.find("ohrid") != std::string::npos) {
            ohrid = &function;
        }
    }
    REQUIRE(ohrid);
    Diagnostics ample;
    CHECK(cfg::AvailabilityChecker(c->module, *ohrid, ample).run());
    for (auto limits :
         {cfg::AvailabilityLimits{0, 64000000}, cfg::AvailabilityLimits{1 << 20, 1}}) {
        Diagnostics exhausted;
        CHECK_FALSE(cfg::AvailabilityChecker(c->module, *ohrid, exhausted, {}, limits).run());
        REQUIRE_FALSE(exhausted.all().empty());
        CHECK(exhausted.all()[0].code == "E0900");
    }
}
