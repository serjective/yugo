#include "borrow_harness.h"
#include "collection_support.h"
#include "concurrency_support.h"
#include "hol4_support.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/format.h"
#include "yugo/verify.h"
#include <algorithm>
#include <catch2/generators/catch_generators.hpp>
#include <map>

using namespace yugo;
using namespace yugo::test;

namespace {
void expect(const std::string& source, BorrowExpectation expectation,
            const std::string& code = {}) {
    INFO(source);
    for (bool checking : {true, false}) {
        INFO("borrow checking: " << checking);
        auto c = collection_test::compile_source(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        bool accepted = expectation == BorrowExpectation::ValidBoth ||
                        (expectation == BorrowExpectation::BorrowViolation && !checking);
        REQUIRE(c->ok() == accepted);
        if (!accepted && !code.empty()) {
            CHECK(c->diagnostics.all()[0].code == code);
        }
    }
}
} // namespace

TEST_CASE("a region allocates Locals that own their payloads", "[regions][native]") {
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    let mostar = core.region()
    let kula = mostar.new(Kale(height: 60))
    kula.pointee.height += 7
    return kula.pointee.height
})");
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    let mostar = core.region()
    let kula = mostar.new(Kale(height: 60))
    let most = mostar.new(Kale(height: 6))
    let seen = borrow *kula
    most.pointee.height += 1
    return seen.pointee.height + most.pointee.height
})");
}

TEST_CASE("region trees hold Locals of their own region", "[regions][native]") {
    collection_test::execute(R"(import core
scoped struct Cvor {
    var left: Local<Cvor>? = nil
    var right: Local<Cvor>? = nil
}
func bottom_up(_ r: borrowing core.Region, _ depth: Int) -> Local<Cvor> from r {
    if depth == 0 { return r.new(Cvor()) }
    return r.new(Cvor(left: .some(bottom_up(r, depth - 1)), right: .some(bottom_up(r, depth - 1))))
}
func check(_ node: borrowing Cvor) -> Int {
    var total = 1
    if case .some(let left) = borrow node.left { total += check(*left.pointee) }
    if case .some(let right) = borrow node.right { total += check(*right.pointee) }
    return total
}
func main() -> Int {
    let drina = core.region()
    let tree = bottom_up(drina, 5)
    return check(*tree) + 4
})");
    collection_test::execute(R"(import core
scoped struct Cvor { var next: Local<Cvor>? = nil; var value: Int = 0 }
func main() -> Int {
    let drina = core.region()
    let head = drina.new(Cvor(value: 60))
    head.pointee.next = .some(drina.new(Cvor(value: 7)))
    if case .some(let next) = borrow head.pointee.next {
        return head.pointee.value + next.pointee.pointee.value
    }
    return 0
})");
}

TEST_CASE("regions grow across chunks and keep earlier payloads", "[regions][native]") {
    collection_test::execute(R"(import core
struct Kamen { var weight: Int; var padding: (Int, Int, Int) = (0, 0, 0) }
func main() -> Int {
    let neretva = core.region(capacity: 64)
    let first = neretva.new(Kamen(weight: 67))
    var total = 0
    for i in 0..<2000 {
        let stone = neretva.new(Kamen(weight: i))
        total += stone.pointee.weight
    }
    if total != 1999000 { return 1 }
    return first.pointee.weight
})");
}

TEST_CASE("a Local drops its payload in place", "[regions][native]") {
    collection_test::execute(R"(import core
func main() -> Int {
    let bosna = core.region()
    var total = 0
    if total == 0 {
        var names = core.buffer<Int>(capacity: 4)
        names.append(60)
        names.append(7)
        let held = bosna.new(consume names)
        total = held.pointee[0] + held.pointee[1]
    }
    return total
})");
}

TEST_CASE("region values cannot leave their region", "[regions][diagnostics]") {
    expect(R"(import core
struct Kale { var height: Int }
func escape() -> Local<Kale> from () {
    let mostar = core.region()
    return mostar.new(Kale(height: 67))
}
func main() -> Int { return 0 })",
           BorrowExpectation::BorrowViolation, "E0273");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var seen = 0
    var kept: Ref<Kale>? = nil
    if seen == 0 {
        let mostar = core.region()
        let kula = mostar.new(Kale(height: 67))
        kept = .some(borrow *kula)
        seen = 1
    }
    if case .some(let view) = kept { return view.pointee.height }
    return seen
})",
           BorrowExpectation::BorrowViolation, "E0211");
    expect(R"(import core
scoped struct Cvor { var next: Local<Cvor>? = nil; var value: Int = 0 }
func main() -> Int {
    let drina = core.region()
    let head = drina.new(Cvor(value: 60))
    if head.pointee.value == 60 {
        let sava = core.region()
        head.pointee.next = .some(sava.new(Cvor(value: 7)))
    }
    if case .some(let next) = borrow head.pointee.next {
        return head.pointee.value + next.pointee.pointee.value
    }
    return 0
})",
           BorrowExpectation::BorrowViolation, "E0273");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    let mostar = core.region()
    let kula = mostar.new(Kale(height: 60))
    let seen = borrow *kula
    kula.pointee.height = 7
    return seen.pointee.height
})",
           BorrowExpectation::BorrowViolation, "E0211");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    let mostar = core.region()
    let kula = mostar.new(Kale(height: 67))
    let boxed = core.unique(consume kula)
    return 0
})",
           BorrowExpectation::MandatoryViolation, "E0250");
}

TEST_CASE("region blocks bind a region for their body", "[regions][native][fmt]") {
    std::string source = R"(import core
struct Kale {
    var height: Int
}
func main() -> Int {
    var total = 0
    region mostar {
        let kula = mostar.new(Kale(height: 60))
        total += kula.pointee.height
    }
    region drina(capacity: 128) {
        let most = drina.new(Kale(height: 7))
        total += most.pointee.height
    }
    // `region` stays an ordinary identifier elsewhere.
    let region = total
    return region
}
)";
    collection_test::execute(source);
    auto formatted = format::format_source("sarajevo.yugo", source);
    INFO(formatted->diagnostics.render_text(formatted->sources));
    REQUIRE(formatted->ok());
    CHECK(formatted->text == source);
    auto untidy = format::format_source(
        "sarajevo.yugo", "import core\nfunc main() -> Int {\n  region   mostar( capacity:128 ){\n"
                         " return 67\n  }\n}\n");
    REQUIRE(untidy->ok());
    CHECK(untidy->text == "import core\nfunc main() -> Int {\n    region mostar(capacity: 128) {\n"
                          "        return 67\n    }\n}\n");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var kept: Ref<Kale>? = nil
    region mostar {
        let kula = mostar.new(Kale(height: 67))
        kept = .some(borrow *kula)
    }
    if case .some(let view) = kept { return view.pointee.height }
    return 0
})",
           BorrowExpectation::BorrowViolation, "E0211");
}

TEST_CASE("a region resets once nothing allocated in it is in use", "[regions][native]") {
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func tallest(_ r: borrowing core.Region, _ count: Int) -> Int {
    var best = 0
    for i in 0..<count {
        let kula = r.new(Kale(height: i))
        best = core.max(best, kula.pointee.height)
    }
    return best
}
func main() -> Int {
    var total = 0
    region mostar(capacity: 64) {
        for _ in 0..<67 {
            // Grows past its first chunk each round; reset keeps only that chunk.
            if tallest(mostar, 100) == 99 { total += 1 }
            mostar.reset()
        }
    }
    return total
})");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    region mostar {
        let kula = mostar.new(Kale(height: 67))
        mostar.reset()
        return kula.pointee.height
    }
})",
           BorrowExpectation::BorrowViolation, "E0273");
}

TEST_CASE("a shared region value is a Copyable view for the region's lifetime",
          "[regions][native]") {
    collection_test::execute(R"(import core
struct Han { var beds: Int }
scoped struct Put { let from: Ref<Han>; let to: Ref<Han> }
func main() -> Int {
    region bosna {
        let sarajevo = bosna.share(bosna.new(Han(beds: 60)))
        let travnik = bosna.share(bosna.new(Han(beds: 7)))
        // Two roads share both inns.
        let first = bosna.new(Put(from: sarajevo, to: travnik))
        let second = bosna.new(Put(from: travnik, to: sarajevo))
        if second.pointee.from.pointee.beds != 7 { return 1 }
        return first.pointee.from.pointee.beds + first.pointee.to.pointee.beds
    }
})");
    expect(R"(import core
struct Han { var beds: Int }
func main() -> Int {
    var kept: Ref<Han>? = nil
    region bosna {
        kept = .some(bosna.share(bosna.new(Han(beds: 67))))
    }
    if case .some(let han) = kept { return han.pointee.beds }
    return 0
})",
           BorrowExpectation::BorrowViolation, "E0273");
}

TEST_CASE("a Local with a destructor cannot be dropped after its region", "[regions]") {
    expect(R"(import core
func main() -> Int {
    var kept: Local<core.Buffer<Int>>? = nil
    region bosna {
        var names = core.buffer<Int>(capacity: 4)
        names.append(67)
        kept = .some(bosna.new(consume names))
    }
    return 67
})",
           BorrowExpectation::BorrowViolation, "E0273");
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var kept: Local<Kale>? = nil
    region bosna {
        kept = .some(bosna.new(Kale(height: 60)))
    }
    return 67
})");
}

TEST_CASE("a fixed region allocates from storage the caller lends", "[regions][native]") {
    collection_test::execute(R"(import core
struct Kale { var height: Int }
@no_alloc
func build(_ stone: inout [UInt; 8]) -> Int {
    var total = 0
    region kotor(over: &stone) {
        let kula = kotor.new(Kale(height: 60))
        let most = kotor.new(Kale(height: 7))
        total = kula.pointee.height + most.pointee.height
        var failures = 0
        for i in 0..<10 {
            switch kotor.try_new(Kale(height: i)) {
            case .ok(let more): total += more.pointee.height - i
            case .err(let back): failures += back.height - i + 1
            }
        }
        if failures != 8 { return failures }
        if kotor.remaining() != 0 { return 2 }
    }
    return total
}
func main() -> Int {
    var stone: [UInt; 8] = [0; 8]
    return build(&stone)
})");
    collection_test::execute(R"(import core
func main() -> Int {
    var pebble: [UInt; 2] = [0; 2]
    region ulcinj(over: &pebble) {
        switch ulcinj.try_new(60) {
        case .ok(let value): return *value
        case .err(let back): return back + 7
        }
    }
})");
    expect(R"(import core
func main() -> Int {
    var stone: [UInt; 8] = [0; 8]
    region kotor(over: &stone) {
        let kula = kotor.new(67)
        stone[0] = 1
        return *kula
    }
})",
           BorrowExpectation::BorrowViolation, "E0211");
    expect(R"(import core
func main() -> Int {
    var stone: [UInt; 8] = [0; 8]
    var kept: Ref<Int>? = nil
    region kotor(over: &stone) {
        kept = .some(kotor.share(kotor.new(67)))
    }
    stone[0] = 1
    if case .some(let view) = kept { return view.pointee }
    return 0
})",
           BorrowExpectation::BorrowViolation, "E0211");
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification tracks fixed-region alignment, payloads and backing writes",
          "[regions][verification]") {
    const std::string source = R"yugo(
import core

struct Kale { var height: Int }

@verify func edirne_polish(_ kale: inout Kale)
    modifies kale
    ensures kale.height == 60
{
    kale.height = 60
}

@verify func kotor(_ stone: inout [UInt; 6], _ edirne: Bool) -> Int
    modifies stone
    ensures result == 67
{
    region nis(over: &stone) {
        if nis.remaining() != 16 { return 2 }
        guard case .ok(let first) = nis.try_new(u8(7))
        else { return 1 }
        if nis.remaining() != 15 { return 2 }
        let second = if edirne {
            nis.new(Kale(height: 18))
        } else {
            nis.new(Kale(height: 20))
        }
        if edirne {
            proof { assert(second.pointee.height == 18) }
        } else {
            proof { assert(second.pointee.height == 20) }
        }
        if nis.remaining() != 0 { return 2 }
        if edirne {
            edirne_polish(&second.pointee)
        } else {
            second.pointee.height = 60
        }
        let seen = nis.share(consume second)
        switch nis.try_new(Kale(height: 67)) {
        case .ok(let stray): return stray.pointee.height - 1
        case .err(let original):
            if original.height != 67 || nis.remaining() != 0 { return 3 }
            return seen.pointee.height + Int(first.pointee)
        }
    }
}

@verify func ulcinj(_ pebble: inout [u8; 64]) -> Int
    ensures result == 67
    ensures pebble[0] == old(pebble[0])
{
    region nis(over: &pebble) {
        switch nis.try_new(67) {
        case .ok(let unexpected): return *unexpected - 1
        case .err(let original): return original
        }
    }
}

func main() -> Int {
    var stone: [UInt; 6] = [0; 6]
    var pebble: [u8; 64] = [0; 64]
    if kotor(&stone, true) != 67 || ulcinj(&pebble) != 67 { return 1 }
    return kotor(&stone, false)
}
)yugo";
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    SECTION("the proofs match interpreter and native execution") {
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.ok());
        concurrency_test::execute(source);
        return;
    }
    auto mutated = source;
    const auto footprint = mutated.find("    modifies stone\n");
    REQUIRE(footprint != std::string::npos);
    std::string obligation;
    SECTION("opening the region writes the caller's backing array") {
        mutated.erase(footprint, std::string_view("    modifies stone\n").size());
        obligation = "frame";
    }
    SECTION("the backing bytes may change") {
        mutated.insert(footprint, "    ensures stone[0] == old(stone[0])\n");
        obligation = "postcondition";
    }
    SECTION("infallible allocation requires room") {
        const auto allocation = mutated.find("        let seen = nis.share");
        REQUIRE(allocation != std::string::npos);
        mutated.insert(allocation, "        _ = nis.new(67)\n");
        obligation = "region";
    }
    auto compilation = collection_test::compile_source(mutated);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    options.only = {"Main.kotor"};
    const auto& report = verify(*compilation, options);
    INFO(verification_json(report, compilation->sources));
    const auto kotor = std::ranges::find_if(
        report.functions, [](const auto& function) { return function.name == "Main.kotor"; });
    REQUIRE(kotor != report.functions.end());
    CHECK(std::ranges::any_of(kotor->obligations, [&](const auto& goal) {
        return goal.kind == obligation && goal.status == VerificationStatus::Unproven;
    }));
}

TEST_CASE("verification tracks growable-region failure and reset", "[regions][verification]") {
    const std::string source = R"yugo(
import core

@verify func mostar_build(_ allocator: borrowing Allocator, _ requested: Int) -> Int
    ensures result == 0 || result == 67 || result == 68
{
    guard case .some(var drina) = core.try_region(capacity: requested, allocator: allocator)
    else { return 0 }
    let kula = drina.new(60)
    var delivery = 67
    switch drina.try_new([67; 16]) {
    case .ok(let goods):
        let seen = drina.share(consume goods)
        if seen.pointee[15] != 67 || kula.pointee != 60 { return 2 }
        delivery = 68
    case .err(let original):
        if original[15] != 67 { return 3 }
        let next = drina.new(7)
        if kula.pointee + next.pointee != 67 { return 4 }
    }
    drina.reset()
    let kept = drina.new(67)
    if kept.pointee != 67 { return 5 }
    return delivery
}

@verify func tekirdag_large(_ allocator: borrowing Allocator) -> Bool
    ensures result
{
    switch core.try_region(capacity: Int.max_value, allocator: allocator) {
    case .some(let _region): return false
    case .none: return true
    }
}

func main() -> Int {
    let system = core.allocator()
    if !tekirdag_large(system) || mostar_build(system, -1) != 68 { return 1 }
    let tiny = core.arena(capacity: 64)
    if mostar_build(core.arena_allocator(tiny), 0) != 0 { return 6 }
    let arena = core.arena(capacity: 256)
    let limited = core.arena_allocator(arena)
    return mostar_build(limited, 64)
}
)yugo";
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    SECTION("allocation outcomes and reset agree with execution") {
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.ok());
        concurrency_test::execute(source);
    }
    SECTION("a full grown chunk still needs reset before an infallible allocation") {
        auto mutated = source;
        const std::string_view reset = "    drina.reset()\n";
        auto at = mutated.find(reset);
        REQUIRE(at != std::string::npos);
        mutated.erase(at, reset.size());
        auto compilation = collection_test::compile_source(mutated);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        options.only = {"Main.mostar_build"};
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 1);
        CHECK(std::ranges::any_of(report.functions.front().obligations, [](const auto& goal) {
            return goal.kind == "region" && goal.status == VerificationStatus::Unproven;
        }));
    }
    SECTION("opening a region cannot assume the allocator succeeds") {
        auto compilation = collection_test::compile_source(R"yugo(
import core
@verify func edirne_trap() -> Int {
    region _nis { return 67 }
}
)yugo");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 1);
        CHECK(std::ranges::any_of(report.functions.front().obligations, [](const auto& goal) {
            return goal.kind == "region" && goal.status == VerificationStatus::Unproven;
        }));
    }
    SECTION("proofs require a live region payload") {
        auto released = GENERATE(false, true);
        std::string stale = R"yugo(
import core
@verify func kotor_old(_ allocator: borrowing Allocator) -> Int {
    guard case .some(var nis) = core.try_region(capacity: 64, allocator: allocator)
    else { return 0 }
    let _vista = nis.share(nis.new(67))
    nis.reset()
    proof { assert(_vista.pointee == 67) }
    return 67
}
)yugo";
        if (released) {
            auto reset = stale.find("nis.reset()");
            REQUIRE(reset != std::string::npos);
            stale.replace(reset, std::string_view("nis.reset()").size(), "drop(nis)");
        }
        auto compilation = collection_test::compile_source(stale);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 1);
        CHECK(std::ranges::any_of(report.functions.front().obligations, [](const auto& goal) {
            return goal.kind == "region" && goal.status == VerificationStatus::Unproven;
        }));
    }
}

TEST_CASE("verification tracks sub-region opening, freeze and close", "[regions][verification]") {
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    SECTION("nested scratch allocations preserve earlier payloads and restore capacity") {
        const std::string source = R"yugo(
import core

@verify func kotor(_ stone: inout [UInt; 26]) -> Int
    modifies stone
    ensures result == 67
{
    region drina(over: &stone) {
        let kula = drina.new(60)
        let before = drina.remaining()
        region nis(within: drina) {
            if drina.remaining() != 0 { return 1 }
            let first = nis.new(u8(7))
            region izmir(within: nis) {
                let bor = izmir.new(7)
                let seen = izmir.share(consume bor)
                if seen.pointee != 7 || kula.pointee != 60 { return 2 }
            }
            let second = nis.new(7)
            if Int(first.pointee) != second.pointee { return 3 }
        }
        if drina.remaining() != before { return 4 }
        return kula.pointee + *drina.new(7)
    }
}

@verify func ulcinj() -> Int
    ensures result == 67
{
    var stone: [UInt; 8] = [0; 8]
    region drina(over: &stone) {
        let kula = drina.new(60)
        region nis(within: drina) {
            if drina.remaining() != 0 { return 1 }
            region izmir(within: nis) {
                switch izmir.try_new(7) {
                case .ok(let unexpected): return *unexpected
                case .err(let back):
                    if back != 7 { return 2 }
                }
            }
        }
        if drina.remaining() != 24 { return 3 }
        return kula.pointee + *drina.new(7)
    }
}

@verify func mostar(_ allocator: borrowing Allocator) -> Int
    ensures result == 0 || result == 67
{
    guard case .some(let bosna) = core.try_region(capacity: 64, allocator: allocator)
    else { return 0 }
    let kula = bosna.new(60)
    region nis(within: bosna) {
        switch nis.try_new([7; 16]) {
        case .ok(let made):
            if made.pointee[15] != 7 { return 1 }
        case .err(let original):
            if original[15] != 7 { return 2 }
        }
        if kula.pointee != 60 { return 3 }
    }
    return kula.pointee + *bosna.new(7)
}

@verify func ruse_no_storage() -> Int
    ensures result == 67
{
    var stone: [u8; 32] = [0; 32]
    region kotor(over: &stone) {
        let nis = kotor.sub_region()
        let _izmir = kotor.sub_region()
        switch nis.try_new(67) {
        case .ok(let val): return val.pointee - 1
        case .err(let back): return back
        }
    }
}

func main() -> Int {
    var stone: [UInt; 26] = [0; 26]
    if ruse_no_storage() != 67 || ulcinj() != 67 || kotor(&stone) != 67 { return 1 }
    let arena = core.arena(capacity: 256)
    if mostar(core.arena_allocator(arena)) != 67 { return 2 }
    return mostar(core.allocator())
}
)yugo";
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.ok());
        concurrency_test::execute(source);
    }
    SECTION("even a failed scratch reservation freezes an initialized parent") {
        const std::string source = R"yugo(
import core
@align(16) struct Edirne { var value: Int }

@verify func edirne_frozen() -> Int {
    var stone: [UInt; 8] = [0; 8]
    region kotor(over: &stone) {
        region _nis(within: kotor) {
            switch kotor.try_new(Edirne(value: 67)) {
            case .ok(let kule): return kule.pointee.value
            case .err(let back): return back.value
            }
        }
    }
}

@verify func plovdiv_twice() -> Int {
    var stone: [UInt; 8] = [0; 8]
    region kotor(over: &stone) {
        let _nis = kotor.sub_region()
        let _izmir = kotor.sub_region()
        return 67
    }
}

func main() -> Int { return edirne_frozen() }
)yugo";
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 2);
        for (const auto& function : report.functions) {
            CHECK(std::ranges::any_of(function.obligations, [](const auto& goal) {
                return goal.kind == "region" && goal.status == VerificationStatus::Unproven &&
                       goal.goal.find("frozen") != std::string::npos;
            }));
        }
        concurrency_test::traps(source,
                                "a region cannot allocate while a sub-region of it is open");
    }
    SECTION("a closed sub-region's payload is unavailable to proofs") {
        auto compilation = collection_test::compile_source(R"yugo(
import core

@verify func zagreb_closed() -> Int {
    var stone: [UInt; 16] = [0; 16]
    region kotor(over: &stone) {
        let nis = kotor.sub_region()
        let _seen = nis.share(nis.new(67))
        drop(nis)
        proof { assert(_seen.pointee == 67) }
        return 67
    }
}
)yugo");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 1);
        CHECK(std::ranges::any_of(report.functions[0].obligations, [](const auto& goal) {
            return goal.kind == "region" && goal.status == VerificationStatus::Unproven &&
                   goal.goal.find("live region payload") != std::string::npos;
        }));
    }
}

TEST_CASE("verification tracks LocalVector growth and element borrows", "[regions][verification]") {
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    auto prove_and_execute = [&](const std::string& source) {
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.ok());
        concurrency_test::execute(source);
    };
    SECTION("fixed regions distinguish extension, relocation and failure") {
        prove_and_execute(R"yugo(
import core

@verify func izmir_extend() -> Int
    ensures result == 67
{
    var stone: [UInt; 16] = [0; 16]
    region kotor(over: &stone) {
        guard case .some(var nis) = kotor.try_vector<Int>(capacity: 4) else { return 1 }
        if !nis.is_empty() { return 2 }
        nis.append(60)
        nis.append(2)
        nis.append(3)
        nis.append(4)
        nis.append(5)
        nis.append(6)
        nis.append(7)
        nis.append(8)
        if kotor.remaining() != 0 || nis.count() != 8 { return 3 }
        let _first = nis.at(0)
        guard case .err(let back) = nis.try_append(67) else { return 4 }
        proof { assert(_first.pointee == 60) }
        if back != 67 || nis.count() != 8 { return 5 }
        *nis.at_mut(7) = 7
        guard let last = nis.pop() else { return 6 }
        let seen = nis.span()
        if seen.count != 7 { return 7 }
        return seen[0] + last
    }
}

@verify func mostar_relocate(_ stone: inout [UInt; 28]) -> Int
    modifies stone
    ensures result == 67
{
    region bosna(over: &stone) {
        guard case .some(var nis) = bosna.try_vector<Int>(capacity: 4) else { return 1 }
        let kule = bosna.new(7)
        nis.append(60)
        nis.append(2)
        nis.append(3)
        nis.append(4)
        nis.append(5)
        if bosna.remaining() != 56 { return 2 }
        return *nis.at(0) + kule.pointee
    }
}

@verify func edirne_header() -> Int
    ensures result == 67
{
    var stone: [UInt; 14] = [0; 14]
    region bosna(over: &stone) {
        if case .some(_) = bosna.try_vector<Int>(capacity: Int.max_value) { return 1 }
        if bosna.remaining() != 48 { return 2 }
        return 67
    }
}

func main() -> Int {
    var stone: [UInt; 28] = [0; 28]
    if mostar_relocate(&stone) != 67 || edirne_header() != 67 { return 1 }
    return izmir_extend()
}
)yugo");
    }
    SECTION("bulk append can grow or fail and the frozen parent can spend reserved slots") {
        prove_and_execute(R"yugo(
import core

@verify func edirne_bulk(_ allocator: borrowing Allocator, _ batch: ReadSpan<Int>) -> Int
    requires batch.count == 6 && batch[5] == 7
    ensures result == 0 || result == 67 || result == 68
{
    guard case .some(let bosna) = core.try_region(capacity: 64, allocator: allocator)
    else { return 0 }
    var nis = bosna.vector<Int>(capacity: 4)
    nis.append(60)
    if nis.try_append_all(batch) {
        if nis.count() != 7 || *nis.at(6) != 7 { return 1 }
        if nis.span()[0] != 60 { return 2 }
        return 68
    }
    if nis.count() != 1 { return 3 }
    return *nis.at(0) + 7
}

@verify func zagreb_frozen_fit() -> Int
    ensures result == 67
{
    var stone: [UInt; 32] = [0; 32]
    region bosna(over: &stone) {
        guard case .some(var nis) = bosna.try_vector<Int>(capacity: 4) else { return 1 }
        region izmir(within: bosna) {
            nis.append(60)
            let kule = izmir.new(7)
            return *nis.at(0) + kule.pointee
        }
    }
}

@verify func izmir_copy() -> Int
    ensures result == 67
{
    var stone: [UInt; 24] = [0; 24]
    region bosna(over: &stone) {
        guard case .some(var tas) = bosna.try_vector<Int>(capacity: 4) else { return 1 }
        tas.append(60)
        tas.append(7)
        guard case .some(var nis) = bosna.try_vector<Int>(capacity: 4) else { return 1 }
        nis.append_all(tas.span())
        return *nis.at(0) + *nis.at(1)
    }
}

func main() -> Int {
    let tas: [Int; 6] = [7; 6]
    let batch: ReadSpan<Int> = tas[0..<6]
    if izmir_copy() != 67 || zagreb_frozen_fit() != 67 { return 1 }
    if edirne_bulk(core.allocator(), batch) != 68 { return 2 }
    let arena = core.arena(capacity: 256)
    return edirne_bulk(core.arena_allocator(arena), batch)
}
)yugo");
    }
    SECTION("bounds, live element views and the parent freeze must be respected") {
        const std::string source = R"yugo(
import core

@verify func plovdiv_bounds() -> Int {
    var tas: [UInt; 16] = [0; 16]
    let kotor = core.fixed_region(over: &tas)
    guard case .some(let nis) = kotor.try_vector<Int>() else { return 0 }
    return *nis.at(0)
}

@verify func izmir_expired() -> Int {
    var tas: [UInt; 16] = [0; 16]
    let kotor = core.fixed_region(over: &tas)
    guard case .some(var nis) = kotor.try_vector<Int>() else { return 0 }
    nis.append(67)
    let _seen = nis.at(0)
    nis.append(67)
    proof { assert(_seen.pointee == 67) }
    return 67
}

@verify func mostar_frozen_growth() -> Int {
    var tas: [UInt; 32] = [0; 32]
    let kotor = core.fixed_region(over: &tas)
    guard case .some(var nis) = kotor.try_vector<Int>(capacity: 4) else { return 0 }
    nis.append(67)
    nis.append(67)
    nis.append(67)
    nis.append(67)
    region _izmir(within: kotor) {
        _ = nis.try_append(67)
    }
    return 67
}

func main() -> Int { return mostar_frozen_growth() }
)yugo";
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 3);
        for (const auto& fn : report.functions) {
            CHECK(std::ranges::any_of(fn.obligations, [&](const auto& goal) {
                if (goal.status != VerificationStatus::Unproven) {
                    return false;
                }
                if (fn.name == "Main.plovdiv_bounds") {
                    return goal.kind == "bounds";
                }
                auto reason = fn.name == "Main.izmir_expired" ? "live region payload"
                                                              : "parent region is frozen";
                return goal.kind == "region" && goal.goal.find(reason) != std::string::npos;
            }));
        }
        concurrency_test::traps(source,
                                "a region cannot allocate while a sub-region of it is open");
    }
}

TEST_CASE("verification checks region storage across loop iterations", "[regions][verification]") {
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    SECTION("each iteration can open scratch storage or rewind its region") {
        const std::string source = R"yugo(
import core

@verify func izmir_reuse(_ stone: inout [UInt; 20]) -> Int
    modifies stone
    ensures result == 67
{
    let bosna = core.fixed_region(over: &stone)
    let kapa = bosna.new(60)
    var total = 0
    for _i in 0..<7
        invariant total == _i
    {
        region nis(within: bosna) {
            let kule = nis.new(1)
            total += kule.pointee
        }
    }
    if bosna.remaining() != 120 { return 1 }
    return kapa.pointee + total
}

@verify func mostar_vectors(_ allocator: borrowing Allocator) -> Int
    ensures result == 0 || result == 67
{
    guard case .some(let drina) = core.try_region(capacity: 192, allocator: allocator)
    else { return 0 }
    let kapa = drina.new(60)
    var total = 0
    for _i in 0..<7
        invariant total == _i
    {
        region nis(within: drina) {
            var kule = nis.vector<Int>(capacity: 4)
            kule.append(1)
            total += *kule.at(0)
        }
    }
    return kapa.pointee + total
}

@verify func sofia_open() -> Int
    ensures result == 67
{
    var total = 0
    for _i in 0..<7
        invariant total == _i
    {
        var tas: [UInt; 5] = [0; 5]
        region bosna(over: &tas) {
            total += *bosna.new(1)
        }
    }
    return total + 60
}

@verify func plovdiv_rewind(_ allocator: borrowing Allocator) -> Int
    ensures result == 0 || result == 67
{
    guard case .some(var drina) = core.try_region(capacity: 64, allocator: allocator)
    else { return 0 }
    var total = 0
    for _i in 0..<7
        invariant total == _i
    {
        let kule = drina.new(1)
        total += kule.pointee
        drina.reset()
    }
    return 60 + total
}

func main() -> Int {
    var stone: [UInt; 20] = [0; 20]
    if sofia_open() != 67 || izmir_reuse(&stone) != 67 { return 1 }
    let allocator = core.allocator()
    if plovdiv_rewind(allocator) != 67 { return 2 }
    return mostar_vectors(allocator)
}
)yugo";
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.ok());
        concurrency_test::execute(source);
    }
    SECTION("loop reuse preserves logical storage and accounts for writes to backing bytes") {
        auto compilation = collection_test::compile_source(R"yugo(
import core

@verify func edirne_cursor() {
    var tas: [UInt; 16] = [0; 16]
    let bosna = core.fixed_region(over: &tas)
    for _ in 0..<2 {
        _ = bosna.new(67)
    }
}

@verify func mostar_payload() {
    var tas: [UInt; 16] = [0; 16]
    let bosna = core.fixed_region(over: &tas)
    let kapa = bosna.new(60)
    for _ in 0..<2 {
        kapa.pointee = 67
    }
}

@verify func ruse_bytes(_ tas: inout [UInt; 16])
    modifies tas
{
    let bosna = core.fixed_region(over: &tas)
    ghost let once = tas[0]
    for _ in 0..<2 {
        region nis(within: bosna) {
            _ = nis.new(67)
        }
    }
    proof { assert(tas[0] == once) }
}

@verify func zagreb_read_only() -> Int
    ensures result == 67
{
    var tas: [UInt; 16] = [0; 16]
    let _bosna = core.fixed_region(over: &tas)
    ghost let once = tas[0]
    var total = 0
    for _i in 0..<7
        invariant total == _i
    {
        total += 1
    }
    proof { assert(tas[0] == once) }
    return 60 + total
}
)yugo");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 4);
        for (const auto& function : report.functions) {
            if (function.name == "Main.zagreb_read_only") {
                CHECK(function.status == VerificationStatus::Proved);
                continue;
            }
            auto kind = function.name == "Main.ruse_bytes" ? "assertion" : "region-loop";
            CHECK(std::ranges::any_of(function.obligations, [&](const auto& goal) {
                return goal.kind == kind && goal.status == VerificationStatus::Unproven;
            }));
        }
    }
}

TEST_CASE("remaining byte invariants verify fixed-region allocations across iterations",
          "[regions][verification]") {
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    SECTION("capacities follow aligned allocations and other regions retain their cursors") {
        const std::string source = R"yugo(
import core

@verify func izmir_fill(_ stone: inout [UInt; 11], _ count: Int) -> Int
    requires 0 <= count && count <= 6
    modifies stone
    ensures result == 60 + count
{
    let bosna = core.fixed_region(over: &stone)
    let kapa = bosna.new(60)
    ghost let first = MathInt(bosna.remaining)
    var total = 0
    for _i in 0..<count
        invariant total == _i
        invariant MathInt(bosna.remaining) == first - 8 * MathInt(_i)
    {
        let kule = bosna.new(1)
        total += kule.pointee
    }
    proof { assert(MathInt(bosna.remaining) == first - 8 * MathInt(count)) }
    return kapa.pointee + total
}

@verify func plovdiv_padding() -> Int
    ensures result == 67
{
    var tas: [UInt; 12] = [0; 12]
    let drina = core.fixed_region(over: &tas)
    var kamen: [UInt; 6] = [0; 6]
    let kotor = core.fixed_region(over: &kamen)
    let most = kotor.new(7)
    var total = 0
    for _i in 0..<4
        invariant MathInt(total) == 2 * MathInt(_i)
        invariant MathInt(drina.remaining) == 64 - 16 * MathInt(_i)
    {
        let kule = drina.new(u8(1))
        let kapija = drina.new(1)
        total += Int(kule.pointee) + kapija.pointee
    }
    if total != 8 || kotor.remaining() != 8 || most.pointee != 7 { return 2 }
    switch drina.try_new(67) {
    case .ok(let kule): return kule.pointee - 1
    case .err(let back): return back
    }
}


@verify func mostar_decrease() -> Int
    ensures result == 67
{
    var kamen: [UInt; 9] = [0; 9]
    let bosna = core.fixed_region(over: &kamen)
    var korak = 0
    while bosna.remaining() != 0
        invariant 0 <= korak && korak <= 5
        invariant MathInt(bosna.remaining) == 40 - 8 * MathInt(korak)
        decreases MathInt(bosna.remaining)
    {
        _ = bosna.new(67)
        korak += 1
    }
    return 62 + korak
}

func main() -> Int {
    var stone: [UInt; 11] = [0; 11]
    if izmir_fill(&stone, 6) != 66 || izmir_fill(&stone, 0) != 60 { return 1 }
    if mostar_decrease() != 67 { return 2 }
    return plovdiv_padding()
}
)yugo";
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.ok());
        concurrency_test::execute(source);
    }
    SECTION("the proof needs space, an inductive byte count and stable incoming payloads") {
        auto compilation = collection_test::compile_source(R"yugo(
import core

@verify func nis_weak() {
    var tas: [UInt; 8] = [0; 8]
    let bosna = core.fixed_region(over: &tas)
    for _ in 0..<2
        invariant bosna.remaining >= 0
    {
        _ = bosna.new(67)
    }
}

@verify func ruse_stride() {
    var tas: [UInt; 8] = [0; 8]
    let bosna = core.fixed_region(over: &tas)
    for _i in 0..<2
        invariant MathInt(bosna.remaining) == 32 - 4 * MathInt(_i)
    {
        _ = bosna.new(67)
    }
}

@verify func edirne_payload() {
    var tas: [UInt; 8] = [0; 8]
    let bosna = core.fixed_region(over: &tas)
    let kotor = bosna.new(60)
    for _ in 0..<2
        invariant bosna.remaining == 24
    {
        kotor.pointee = 67
    }
}
)yugo");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        REQUIRE(report.functions.size() == 3);
        const std::map<std::string_view, std::string_view> failures{
            {"Main.nis_weak", "region"},
            {"Main.ruse_stride", "invariant-step"},
            {"Main.edirne_payload", "region-loop"},
        };
        for (const auto& function : report.functions) {
            auto expected = failures.find(function.name);
            REQUIRE(expected != failures.end());
            CHECK(std::ranges::any_of(function.obligations, [&](const auto& goal) {
                return goal.kind == expected->second && goal.status == VerificationStatus::Unproven;
            }));
        }
    }
}
TEST_CASE("verified loops carry growable chunks and reserved local vector elements",
          "[regions][verification]") {
    const std::string source = R"yugo(
import core

@verify func mostar_chunks(_ allocator: borrowing Allocator) -> Int
    ensures result == 67
{
    guard case .some(let drina) = core.try_region(capacity: 64, allocator: allocator)
    else { return 67 }
    let most = drina.new(67)
    for _ in 0..<7
        invariant drina.remaining >= 0
    {
        guard case .ok(let _tas) = drina.try_new([67; 16]) else { continue }
        proof { assert(_tas.pointee[15] == 67) }
    }
    return most.pointee
}

@verify func edirne_fill() -> Int
    ensures result == 67
{
    var tas: [UInt; 12] = [0; 12]
    let bosna = core.fixed_region(over: &tas)
    guard case .some(var kule) = bosna.try_vector<Int>(capacity: 4) else { return 1 }
    for _adim in 0..<4
        invariant kule.count == _adim
        invariant _adim == 0 || snapshot(kule)[0] == 67
    {
        kule.append(67)
    }
    proof { assert(kule.count == kule.capacity && kule[0] == 67) }
    return *kule.at(0)
}

@verify func ankara_update(_ allocator: borrowing Allocator) -> Int
    ensures result == 67
{
    guard case .some(let drina) = core.try_region(capacity: 64, allocator: allocator)
    else { return 67 }
    var kule = drina.vector<Int>(capacity: 4)
    kule.append(67)
    for _ in 0..<3
        invariant drina.remaining >= 0
        invariant kule.count == 1 && snapshot(kule)[0] == 67
    {
        _ = drina.try_new([67; 16])
        *kule.at_mut(0) = 67
        guard let kopru = kule.pop() else { return 1 }
        kule.append(kopru)
    }
    return *kule.at(0)
}

func main() -> Int {
    let allocator = core.allocator()
    if mostar_chunks(allocator) != 67 { return 1 }
    if ankara_update(allocator) != 67 { return 2 }
    return edirne_fill()
}
)yugo";
    auto compilation = collection_test::compile_source(source);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    const auto& report = verify(*compilation, options);
    INFO(verification_json(report, compilation->sources));
    REQUIRE(report.ok());
    concurrency_test::execute(source);
}

TEST_CASE("carried vector invariants check capacity and pre-loop element views",
          "[regions][verification]") {
    auto compilation = collection_test::compile_source(R"yugo(
import core

@verify func tekirdag_grow() {
    var tas: [UInt; 16] = [0; 16]
    let bosna = core.fixed_region(over: &tas)
    guard case .some(var kule) = bosna.try_vector<Int>(capacity: 4) else { return }
    for _adim in 0..<5
        invariant kule.count == _adim
        invariant bosna.remaining >= 0
    {
        _ = kule.try_append(67)
    }
}

@verify func plovdiv_view() {
    var tas: [UInt; 12] = [0; 12]
    let bosna = core.fixed_region(over: &tas)
    guard case .some(var kule) = bosna.try_vector<Int>(capacity: 4) else { return }
    kule.append(67)
    let _gorunus = kule.span()
    for _adim in 0..<3
        invariant kule.count == _adim + 1
    {
        proof { assert(_gorunus[0] == 67) }
        kule.append(67)
    }
}
)yugo");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    const auto& report = verify(*compilation, options);
    INFO(verification_json(report, compilation->sources));
    REQUIRE(report.functions.size() == 2);
    const std::map<std::string_view, std::string_view> failures{
        {"Main.tekirdag_grow", "region-loop"},
        {"Main.plovdiv_view", "region"},
    };
    for (const auto& function : report.functions) {
        auto expected = failures.find(function.name);
        REQUIRE(expected != failures.end());
        CHECK(std::ranges::any_of(function.obligations, [&](const auto& goal) {
            return goal.kind == expected->second && goal.status == VerificationStatus::Unproven;
        }));
    }
}

TEST_CASE("a loop-carried LocalVector can extend, relocate or keep its buffer on failure",
          "[regions][verification]") {
    const std::string source = R"yugo(
import core

@verify func belgrade_grow(_ allocator: borrowing Allocator, _ preseljenje: Bool) -> Int
    ensures result == 0 || result == 60 || result == 67
{
    guard case .some(let drina) = core.try_region(capacity: 96, allocator: allocator)
    else { return 0 }
    var kule = drina.vector<Int>(capacity: 4)
    kule.append(60)
    kule.append(2)
    kule.append(3)
    kule.append(4)
    if preseljenje { _ = drina.new(u8(67)) }
    for _ in 0..<3
        invariant (kule.count == 4 && kule.capacity == 4) ||
                  (kule.count == 5 && kule.capacity == 8)
        invariant kule[0] == 60 && kule[1] == 2 && kule[2] == 3 && kule[3] == 4
        invariant kule.count == 5 ==> kule[4] == 7
    {
        if kule.count() == 4 {
            let _izmir = kule.at(0)
            switch kule.try_append(7) {
            case .ok(_):
                proof { assert(kule.count == 5 && kule.capacity == 8) }
            case .err(let _geri):
                proof {
                    assert(_geri == 7 && _izmir.pointee == 60)
                    assert(kule.count == 4 && kule.capacity == 4)
                }
            }
        }
    }
    if kule.count() == 4 { return *kule.at(0) }
    return *kule.at(0) + *kule.at(4)
}

@verify func plovdiv_grow_twice(_ allocator: borrowing Allocator) -> Int
    ensures result == 0 || result == 1 || result == 67
{
    guard case .some(let drina) = core.try_region(capacity: 96, allocator: allocator)
    else { return 0 }
    var kule = drina.vector<Int>(capacity: 4)
    kule.append(67)
    for _adim in 0..<10
        invariant 1 <= kule.count && kule.count <= _adim + 1
        invariant kule.capacity == 4 || kule.capacity == 8 || kule.capacity == 16
        invariant kule[0] == 67
    {
        _ = kule.try_append(7)
    }
    if kule.count() != 11 { return 1 }
    return *kule.at(0)
}

func main() -> Int {
    let arena = core.arena(capacity: 192)
    if belgrade_grow(core.arena_allocator(arena), false) != 67 { return 1 }
    let tas = core.arena(capacity: 192)
    if belgrade_grow(core.arena_allocator(tas), true) != 60 { return 2 }
    if plovdiv_grow_twice(core.allocator()) != 67 { return 3 }
    return belgrade_grow(core.allocator(), true)
}
)yugo";
    auto compilation = collection_test::compile_source(source);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    const auto& report = verify(*compilation, options);
    INFO(verification_json(report, compilation->sources));
    REQUIRE(report.ok());
    concurrency_test::execute(source);
}

TEST_CASE("a successful append expires views of a loop-carried growing vector",
          "[regions][verification]") {
    auto compilation = collection_test::compile_source(R"yugo(
import core

@verify func nis_stale(_ allocator: borrowing Allocator) {
    guard case .some(let drina) = core.try_region(capacity: 96, allocator: allocator)
    else { return }
    var kule = drina.vector<Int>(capacity: 4)
    kule.append(60)
    kule.append(2)
    kule.append(3)
    kule.append(4)
    for _ in 0..<3
        invariant kule.count == 4 && kule.capacity == 4
        invariant kule[0] == 60
    {
        let _izmir = kule.at(0)
        guard case .ok(_) = kule.try_append(7) else { continue }
        proof { assert(_izmir.pointee == 60) }
        return
    }
}
)yugo");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = VerificationEncoding::Cross;
    const auto& report = verify(*compilation, options);
    INFO(verification_json(report, compilation->sources));
    REQUIRE(report.functions.size() == 1);
    CHECK(std::ranges::any_of(report.functions[0].obligations, [](const auto& goal) {
        return goal.kind == "region" && goal.status == VerificationStatus::Unproven &&
               goal.goal.find("live region payload") != std::string::npos;
    }));
}

namespace {
constexpr auto edirne_growth = R"yugo(
import core

@verify func edirne_grow(_ allocator: borrowing Allocator) {
    guard case .some(let drina) = core.try_region(capacity: 64, allocator: allocator)
    else { return }
    var kule = drina.vector<u8>(capacity: 4)
    for _adim in 0..<5
        invariant kule.count <= _adim
        invariant kule.capacity == 4 || kule.capacity == 8
    {
        _ = kule.try_append(u8(67))
    }
}
)yugo";

void check_edirne_growth(const VerificationOptions& plovdiv) {
    auto istanbul = collection_test::compile_source(edirne_growth);
    INFO(istanbul->diagnostics.render_text(istanbul->sources));
    REQUIRE(istanbul->ok());
    const auto& edirne = verify(*istanbul, plovdiv);
    INFO(verification_json(edirne, istanbul->sources));
    REQUIRE(edirne.ok());
    REQUIRE(edirne.functions.size() == 1);
    const auto& tokat = edirne.functions.front().obligations;
    CHECK(std::ranges::any_of(tokat, [](const auto& goal) {
        return goal.kind == "region-loop" &&
               goal.goal.find("live elements and storage") != std::string::npos;
    }));
    for (const auto& goal : tokat) {
        CAPTURE(goal.id, goal.certificate.reason);
        CHECK(goal.certificate.status == CertificateStatus::Checked);
    }
}
} // namespace

#ifdef YUGO_TEST_LEAN
TEST_CASE("Lean certifies loop-carried LocalVector growth", "[regions][lean]") {
    VerificationOptions plovdiv;
    plovdiv.solver = YUGO_TEST_Z3;
    plovdiv.lean.lean = YUGO_TEST_LEAN;
    plovdiv.lean.library_cache = YUGO_TEST_LEAN_CACHE;
    plovdiv.proof.certify = true;
    plovdiv.proof.module_ms = 240000;
    check_edirne_growth(plovdiv);
}
#endif

TEST_CASE("HOL4 certifies loop-carried LocalVector growth", "[regions][verification][hol4]") {
    auto sofia = hol4_test_tool();
    if (!sofia) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    VerificationOptions plovdiv;
    plovdiv.solver = YUGO_TEST_Z3;
    plovdiv.hol4.executable = *sofia;
    plovdiv.proof.backend = proof::Backend::Hol4;
    plovdiv.proof.certify = true;
    plovdiv.proof.module_ms = 240000;
    plovdiv.limits.proof_theorem_ms = 30000;
    if (auto cache = hol4_test_cache()) {
        plovdiv.proof.library_cache = *cache;
    }
    check_edirne_growth(plovdiv);
}

TEST_CASE("HOL4 certifies loop-carried growable chunks and reserved local vectors",
          "[regions][verification][hol4]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    auto compilation = collection_test::compile_source(R"yugo(
import core

@verify func ruse_growth(_ allocator: borrowing Allocator) {
    guard case .some(let drina) = core.try_region(capacity: 64, allocator: allocator)
    else { return }
    for _ in 0..<2
        invariant drina.remaining >= 0
    {
        _ = drina.try_new([u8(67); 80])
    }
}

@verify func tokat_fill() {
    var tas: [UInt; 12] = [0; 12]
    let bosna = core.fixed_region(over: &tas)
    guard case .some(var kule) = bosna.try_vector<Int>(capacity: 4) else { return }
    for _adim in 0..<2
        invariant kule.count == _adim
        invariant _adim == 0 || snapshot(kule)[0] == 67
    {
        kule.append(67)
    }
    proof { assert(snapshot(kule)[0] == 67) }
}
)yugo");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.hol4.executable = *tool;
    options.proof.backend = proof::Backend::Hol4;
    options.proof.certify = true;
    options.limits.lean_module_ms = 180000;
    options.limits.proof_theorem_ms = 30000;
    if (auto cache = hol4_test_cache()) {
        options.proof.library_cache = *cache;
    }
    const auto& report = verify(*compilation, options);
    INFO(verification_json(report, compilation->sources));
    REQUIRE(report.functions.size() == 2);
    CHECK(report.ok());
    for (const auto& function : report.functions) {
        CHECK(std::ranges::any_of(function.obligations,
                                  [](const auto& goal) { return goal.kind == "region-loop"; }));
        for (const auto& obligation : function.obligations) {
            CAPTURE(obligation.id, obligation.certificate.reason);
            CHECK(obligation.certificate.status == CertificateStatus::Checked);
        }
    }
}
#endif

TEST_CASE("scoped enums hold Locals of a region", "[regions][native]") {
    collection_test::execute(R"(import core
scoped enum Izraz {
    case broj(Int)
    case zbir(Local<Izraz>, Local<Izraz>)
    case proizvod(Local<Izraz>, Local<Izraz>)
}
func izracunaj(_ izraz: borrowing Izraz) -> Int {
    switch borrow izraz {
    case .broj(let value): return *value
    case .zbir(let left, let right): return izracunaj(*left.pointee) + izracunaj(*right.pointee)
    case .proizvod(let left, let right): return izracunaj(*left.pointee) * izracunaj(*right.pointee)
    }
}
func main() -> Int {
    region nis {
        // 6 * 10 + 7
        let tree = nis.new(Izraz.zbir(
            nis.new(Izraz.proizvod(nis.new(Izraz.broj(6)), nis.new(Izraz.broj(10)))),
            nis.new(Izraz.broj(7))))
        return izracunaj(*tree)
    }
})");
    expect(R"(import core
enum Izraz {
    case broj(Int)
    case zbir(Local<Izraz>, Local<Izraz>)
}
func main() -> Int { return 0 })",
           BorrowExpectation::MandatoryViolation, "E0217");
    expect(R"(import core
scoped enum Izraz {
    case broj(Int)
    case minus(Local<Izraz>)
}
func main() -> Int {
    var kept: Izraz = .broj(0)
    region nis {
        kept = .minus(nis.new(Izraz.broj(67)))
    }
    switch borrow kept {
    case .broj(let value): return *value
    case .minus(let inner): return 0
    }
})",
           BorrowExpectation::BorrowViolation, "E0273");
}

TEST_CASE("scoped structs own noncopyable fields beside their Locals", "[regions][native]") {
    collection_test::execute(R"(import core
scoped struct Selo {
    var houses: core.Buffer<Int>
    var next: Local<Selo>? = nil
}
func main() -> Int {
    region una {
        var houses = core.buffer<Int>(capacity: 2)
        houses.append(60)
        houses.append(7)
        let selo = una.new(Selo(houses: consume houses))
        return selo.pointee.houses[0] + selo.pointee.houses[1]
    }
})");
}

TEST_CASE("local vectors grow in their region and destroy their elements", "[regions][native]") {
    collection_test::execute(R"(import core
func main() -> Int {
    region beograd {
        var mostovi = beograd.vector<Int>()
        for i in 0..<1000 { mostovi.append(i) }
        var total = 0
        for i in 0..<mostovi.count() { total += *mostovi.at(i) }
        if total != 499500 { return 1 }
        *mostovi.at_mut(0) = 60
        switch mostovi.pop() {
        case .some(let last): if last != 999 { return 2 }
        case .none: return 3
        }
        return *mostovi.at(0) + 7
    }
})");
    collection_test::execute(R"(import core
scoped struct Cvor {
    var value: Int
    var children: core.LocalVector<Cvor>
}
func build(_ r: borrowing core.Region, _ depth: Int) -> Cvor from r {
    var node = Cvor(value: 1, children: r.vector<Cvor>())
    if depth > 0 {
        for _ in 0..<3 { node.children.append(build(r, depth - 1)) }
    }
    return consume node
}
func count(_ node: borrowing Cvor) -> Int {
    var total = node.value
    for i in 0..<node.children.count() { total += count(*node.children.at(i)) }
    return total
}
func main() -> Int {
    region sumadija {
        let tree = build(sumadija, 3)
        return count(tree) + 27
    }
})");
    std::string traced = R"(import core
struct Trag {
    var mark: Int
    deinit { print(self.mark) }
}
scoped struct Cvor {
    var tragovi: core.LocalVector<Trag>
}
func main() -> Int {
    region nis {
        var tragovi = nis.vector<Trag>(capacity: 1)
        tragovi.append(Trag(mark: 1))
        tragovi.append(Trag(mark: 2))
        let _node = nis.new(Cvor(tragovi: consume tragovi))
        print(0)
    }
    print(3)
    return 67
})";
    collection_test::execute(traced);
    auto c = collection_test::compile_source(traced);
    REQUIRE(c->ok());
    auto run = mir::interpret(c->module, {}, 20000000);
    REQUIRE(run.ok());
    CHECK(run.output == "0\n2\n1\n3\n");
    collection_test::execute(R"(import core
func main() -> Int {
    var stone: [UInt; 16] = [0; 16]
    region kotor(over: &stone) {
        guard case .some(var kule) = kotor.try_vector<Int>(capacity: 4) else { return 1 }
        var stored = 0
        for i in 0..<100 {
            switch kule.try_append(i) {
            case .ok(_): stored += 1
            case .err(_): stored += 0
            }
        }
        if stored != 8 { return stored }
        return *kule.at(7) + 60
    }
})");
}

TEST_CASE("reserved local vectors preserve zero size alignment and failed ownership",
          "[regions][native][hl-yugo-002]") {
    concurrency_test::execute(R"(import core
struct Bosna { deinit { print(7) } }
@align(64) struct Edirne { var sarajevo: Int }
struct Mostar { let sarajevo: Int; deinit { print(self.sarajevo) } }
func main() -> Int {
    {
        let drina = core.region()
        var bosna = drina.vector<Bosna>(capacity: 4)
        for _izmir in 0..<4 { bosna.append(Bosna()) }
        if bosna.count() != 4 { return 1 }
        var edirne = drina.vector<Edirne>(capacity: 4)
        for izmir in 0..<4 { edirne.append(Edirne(sarajevo: izmir)) }
        // Another allocation prevents extending the first backing block in place.
        let kotor = drina.new(67)
        edirne.append(Edirne(sarajevo: kotor.pointee))
        if edirne.at(4).pointee.sarajevo != 67 { return 2 }
        edirne.at_mut(0).pointee.sarajevo = 60
        if edirne.at(0).pointee.sarajevo != 60 { return 3 }
    }
    var nis: [UInt; 16] = [0; 16]
    region kotor(over: &nis) {
        guard case .some(var mostar) = kotor.try_vector<Mostar>(capacity: 4) else { return 6 }
        for izmir in 0..<8 { mostar.append(Mostar(sarajevo: izmir)) }
        switch mostar.try_append(Mostar(sarajevo: 67)) {
        case .ok(_): return 4
        case .err(let sarajevo):
            if sarajevo.sarajevo != 67 || mostar.count() != 8 { return 5 }
            print(60)
        }
    }
    return 67
})",
                              {67, "7\n7\n7\n7\n60\n67\n7\n6\n5\n4\n3\n2\n1\n0\n"});
}

TEST_CASE("local map offsets preserve zero sized keys values and aligned growth",
          "[regions][native][hl-yugo-002]") {
    collection_test::execute(R"(import core
struct Bosna: core.Equatable, core.Hashable {}
@align(64) struct Edirne { var sarajevo: Int }
func main() -> Int {
    let drina = core.region()
    var nis = drina.handle().map<Int, Bosna>(capacity: 4)
    var mostar = drina.handle().map<Int, Edirne>(capacity: 4)
    var kotor = drina.handle().map<Bosna, Int>()
    for izmir in 0..<67 {
        nis.insert(izmir, Bosna())
        mostar.insert(izmir, Edirne(sarajevo: izmir + 1))
        kotor.insert(Bosna(), izmir + 1)
    }
    if nis.count() != 67 || mostar.count() != 67 || kotor.count() != 1 { return 1 }
    if !nis.contains(66) { return 2 }
    guard case .some(let edirne) = mostar.get(66) else { return 3 }
    if edirne.pointee.sarajevo != 67 { return 4 }
    guard case .some(let sarajevo) = kotor.get(Bosna()) else { return 5 }
    return sarajevo.pointee
})");
}

TEST_CASE("local vector append destroys only the rejected value before trapping",
          "[regions][native][hl-yugo-002-next]") {
    const std::string edirne = R"(import core
struct Bosna { let sarajevo: Int; deinit { print(self.sarajevo) } }
func main() {
    var nis: [UInt; 16] = [0; 16]
    region kotor(over: &nis) {
        guard case .some(var mostar) = kotor.try_vector<Bosna>(capacity: 4) else { return }
        for izmir in 0..<8 { mostar.append(Bosna(sarajevo: izmir)) }
        mostar.append(Bosna(sarajevo: 67))
    }
})";
    for (auto izmir_profile : {Profile::Debug, Profile::Release}) {
        for (bool bosna_checking : {true, false}) {
            auto sarajevo = concurrency_test::compile(edirne, bosna_checking, izmir_profile);
            INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
            REQUIRE(sarajevo->ok());
            auto bosna = mir::interpret(sarajevo->module);
            REQUIRE_FALSE(bosna.ok());
            CHECK(bosna.error.find("region allocation failed") != std::string::npos);
            CHECK(bosna.output == "67\n");
#ifdef YUGO_HAS_LLVM
            for (auto izmir : {0u, 2u}) {
                auto mostar = concurrency_test::native(*sarajevo, izmir);
                CHECK(mostar.exit_code == 101);
                CHECK(mostar.out == "67\n");
                CHECK(mostar.err.find("region allocation failed") != std::string::npos);
            }
#endif
        }
    }
}

TEST_CASE("local vectors keep the borrowing rules of their region", "[regions]") {
    expect(R"(import core
func main() -> Int {
    var kept: core.LocalVector<core.Buffer<Int>>? = nil
    region beograd {
        kept = .some(beograd.vector<core.Buffer<Int>>())
    }
    return 67
})",
           BorrowExpectation::BorrowViolation, "E0273");
    expect(R"(import core
func main() -> Int {
    var kept: core.LocalVector<Int>? = nil
    region beograd {
        kept = .some(beograd.vector<Int>())
    }
    return 67
})",
           BorrowExpectation::ValidBoth);
    expect(R"(import core
func main() -> Int {
    region beograd {
        var mostovi = beograd.vector<Int>()
        mostovi.append(60)
        let first = mostovi.at(0)
        mostovi.append(7)
        return *first
    }
})",
           BorrowExpectation::BorrowViolation, "E0211");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    region beograd {
        var kule = beograd.vector<Local<Kale>>()
        region zemun {
            kule.append(zemun.new(Kale(height: 67)))
        }
        return kule.at(0).pointee.pointee.height
    }
})",
           BorrowExpectation::BorrowViolation, "E0273");
}

TEST_CASE("@needs_drop keeps a deinit only where its parameters need cleanup",
          "[regions][diagnostics]") {
    std::string kutija = R"(import core
import builtin
@needs_drop(T)
noncopyable struct Kutija<T> {
    var held: T
    deinit { print(67) }
}
)";
    expect(kutija + R"(func main() -> Int {
    var kept: Local<Kutija<Int>>? = nil
    region skopje {
        kept = .some(skopje.new(Kutija<Int>(held: 67)))
    }
    return 67
})",
           BorrowExpectation::ValidBoth);
    expect(kutija + R"(func main() -> Int {
    var kept: Local<Kutija<core.Buffer<Int>>>? = nil
    region skopje {
        kept = .some(skopje.new(Kutija<core.Buffer<Int>>(held: core.buffer<Int>(capacity: 1))))
    }
    return 67
})",
           BorrowExpectation::BorrowViolation, "E0273");
    expect(R"(@needs_drop(T)
struct Prazna<T> { var held: T }
func main() -> Int { return 0 })",
           BorrowExpectation::MandatoryViolation, "E0102");
    expect(R"(@needs_drop(Int)
noncopyable struct Prazna<T> {
    var held: T
    deinit {}
}
func main() -> Int { return 0 })",
           BorrowExpectation::MandatoryViolation, "E0102");
}

TEST_CASE("sub-regions give their parent's storage back when they close", "[regions][native]") {
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var stone: [UInt; 16] = [0; 16]
    var total = 0
    region kotor(over: &stone) {
        let base = kotor.new(Kale(height: 60))
        let before = kotor.remaining()
        for round in 0..<100 {
            region scratch(within: kotor) {
                let a = scratch.new(Kale(height: round))
                let b = scratch.new(Kale(height: 1))
                total += a.pointee.height + b.pointee.height + base.pointee.height
            }
        }
        if kotor.remaining() != before { return 1 }
        if total != 100 * 60 + 100 + 4950 { return 2 }
        let after = kotor.new(Kale(height: 7))
        return base.pointee.height + after.pointee.height
    }
})");
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var total = 0
    region beograd(capacity: 256) {
        var kept = beograd.vector<Int>()
        kept.append(60)
        for round in 0..<10 {
            region scratch(within: beograd) {
                var temporary = scratch.vector<Int>()
                for i in 0..<1000 { temporary.append(i) }
                region inner(within: scratch) {
                    let k = inner.new(Kale(height: round))
                    total += k.pointee.height
                }
                total += temporary.count() - 1000 + *kept.at(0) - 60
            }
        }
        kept.append(7)
        if total != 45 { return 1 }
        return *kept.at(0) + *kept.at(1)
    }
})");
}

TEST_CASE("sub-regions keep their values in and their parent frozen", "[regions]") {
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    region beograd {
        var kept: Ref<Kale>? = nil
        region scratch(within: beograd) {
            kept = .some(scratch.share(scratch.new(Kale(height: 67))))
        }
        if case .some(let k) = kept { return k.pointee.height }
        return 0
    }
})",
           BorrowExpectation::BorrowViolation, "E0273");
    expect(R"(import core
func main() -> Int {
    region beograd {
        let scratch = beograd.sub_region()
        beograd.reset()
        let k = scratch.new(67)
        return *k
    }
})",
           BorrowExpectation::BorrowViolation, "E0273");
    concurrency_test::traps(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    region beograd {
        region _scratch(within: beograd) {
            let k = beograd.new(Kale(height: 1))
            return k.pointee.height
        }
    }
})",
                            "a region cannot allocate while a sub-region of it is open");
    concurrency_test::traps(R"(import core
func main() -> Int {
    region beograd {
        let _first = beograd.sub_region()
        let _second = beograd.sub_region()
        return 67
    }
})",
                            "a region has one open sub-region at a time");
}

TEST_CASE("a Local's payload views end before the Local does", "[regions]") {
    for (const auto* ending : {"drop(kula)", "kula = mostar.new(core.buffer<Int>(capacity: 1))",
                               "let moved = consume kula\n        drop(moved)"}) {
        expect(std::string(R"(import core
func main() -> Int {
    region mostar {
        var names = core.buffer<Int>(capacity: 2)
        names.append(67)
        var kula = mostar.new(consume names)
        let first = borrow *kula
        )") + ending +
                   R"(
        return first.pointee[0]
    }
})",
               BorrowExpectation::BorrowViolation, "E0211");
    }
    collection_test::execute(R"(import core
struct Par { var a: Int; var b: Int }
func bump(_ x: inout Int, _ y: Int) { x += y }
func main() -> Int {
    region mostar {
        let par = mostar.new(Par(a: 53, b: 7))
        let a = inout par.pointee.a
        let b = par.pointee.b
        a.pointee += b
        bump(&par.pointee.a, par.pointee.b)
        return par.pointee.a
    }
})");
}

TEST_CASE("fixed regions build without the runtime", "[regions][bare]") {
    std::string source = R"(import core
scoped enum Put {
    case kraj(Int)
    case most(Local<Put>, Local<Put>)
}
func length(_ put: borrowing Put) -> Int {
    switch borrow put {
    case .kraj(let steps): return *steps
    case .most(let left, let right): return length(*left.pointee) + length(*right.pointee)
    }
}
@export("C", name: "kotor_region")
public func kotor_region() -> Int {
    var stone: [UInt; 64] = [0; 64]
    var total = 0
    region kotor(over: &stone) {
        guard case .ok(let left) = kotor.try_new(Put.kraj(30)) else { return 1 }
        guard case .ok(let right) = kotor.try_new(Put.kraj(30)) else { return 2 }
        guard case .ok(let road) = kotor.try_new(Put.most(consume left, consume right)) else {
            return 3
        }
        total += length(*road)
        region scratch(within: kotor) {
            guard case .some(var steps) = scratch.try_vector<Int>(capacity: 2) else { return 4 }
            _ = steps.try_append(7)
            total += *steps.at(0)
        }
    }
    return total
}
)";
    auto hosted =
        collection_test::compile_source(source + "func main() -> Int { return kotor_region() }\n");
    INFO(hosted->diagnostics.render_text(hosted->sources));
    REQUIRE(hosted->ok());
    auto result = mir::interpret(hosted->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
#ifdef YUGO_HAS_LLVM
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-none";
    auto bare = compile({{"kotor.yugo", source}}, options);
    INFO(bare->diagnostics.render_text(bare->sources));
    REQUIRE(bare->ok());
    const std::set<std::string> allowed{"yugo_env_trap", "memcpy", "memmove", "memset"};
    for (unsigned optimization : {0u, 2u}) {
        auto output = emit_llvm(bare->module, bare->sources, bare->diagnostics,
                                {OutputKind::Object, optimization, true});
        REQUIRE(output.success);
        for (const auto& symbol : object_audit::undefined_symbols(output.bytes)) {
            CAPTURE(symbol);
            CHECK(allowed.contains(symbol));
        }
    }
#endif
    expect(R"(import core
@no_alloc
func scratch_total(_ stone: inout [UInt; 16]) -> Int {
    region kotor(over: &stone) {
        region scratch(within: kotor) {
            guard case .ok(let k) = scratch.try_new(67) else { return 0 }
            return *k
        }
    }
}
func main() -> Int {
    var stone: [UInt; 16] = [0; 16]
    return scratch_total(&stone)
})",
           BorrowExpectation::MandatoryViolation, "E0851");
}

TEST_CASE("a region's end names the nearest later use of its value", "[regions][diagnostics]") {
    auto c = collection_test::compile_source(R"(import core
scoped struct Cvor { var next: Local<Cvor>? = nil; var value: Int = 0 }
func main() -> Int {
    let drina = core.region()
    let head = drina.new(Cvor(value: 60))
    if head.pointee.value == 60 {
        let sava = core.region()
        head.pointee.next = .some(sava.new(Cvor(value: 7)))
    }
    if case .some(let next) = borrow head.pointee.next {
        return head.pointee.value + next.pointee.pointee.value
    }
    return 0
}
)",
                                             true);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    const auto& ended = c->diagnostics.all()[0];
    CHECK(ended.code == "E0273");
    REQUIRE_FALSE(ended.labels.empty());
    CHECK(ended.labels.back().message == "it is still used here");
    const auto& text = c->sources.file(ended.labels.back().span.file).text;
    auto line = 1 + std::count(text.begin(), text.begin() + ended.labels.back().span.begin, '\n');
    CHECK(line == 10);
}
