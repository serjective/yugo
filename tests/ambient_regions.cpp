#include "borrow_harness.h"
#include "collection_support.h"
#include "concurrency_support.h"
#include "hosted_compile.h"
#include "yugo/mir.h"
#include <algorithm>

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
using Codes = std::vector<std::pair<std::string, std::string>>;
std::unique_ptr<Compilation> check(const std::string& source) {
    CompileOptions options;
    options.load_module = collection_test::library;
    return compile_for_host({{"ambient.yugo", source}}, options);
}
Codes errors(const std::string& source) {
    auto c = check(source);
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
std::vector<std::string> notes(const std::string& source, const std::string& code) {
    auto c = check(source);
    for (const auto& d : c->diagnostics.all()) {
        if (d.code == code) {
            return d.notes;
        }
    }
    return {};
}
bool noted(const std::vector<std::string>& notes, const std::string& text) {
    return std::any_of(notes.begin(), notes.end(), [&](const std::string& note) {
        return note.find(text) != std::string::npos;
    });
}
std::string fixed(const std::string& source) {
    auto c = check(source);
    std::vector<FixIt> fixes;
    for (const auto& d : c->diagnostics.all()) {
        for (const auto& fix : d.fixes) {
            if (fix.machine_applicable && fix.group == 0) {
                fixes.push_back(fix);
            }
        }
    }
    std::sort(fixes.begin(), fixes.end(),
              [](const FixIt& a, const FixIt& b) { return a.span.begin > b.span.begin; });
    auto text = source;
    for (const auto& fix : fixes) {
        text.replace(fix.span.begin, fix.span.end - fix.span.begin, fix.replacement);
    }
    return text;
}
const std::string kale = R"(import core
struct Kale { var height: Int }
func put(_ h: Int) -> Local<Kale> uses region { return region.new(Kale(height: h)) }
)";
}

TEST_CASE("a region handle allocates in the region it came from", "[regions][ambient][native]") {
    collection_test::execute(R"(import core
scoped struct Cvor {
    var left: Local<Cvor>? = nil
    var right: Local<Cvor>? = nil
}
func bottom_up(_ r: borrowing core.RegionHandle, _ depth: Int) -> Local<Cvor> from r {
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
    region drina {
        let tree = bottom_up(drina.handle(), 5)
        return check(*tree) + 4
    }
})");
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func put(_ r: core.RegionHandle, _ height: Int) -> Local<Kale> from r {
    return r.new(Kale(height: height))
}
func main() -> Int {
    region sava {
        let h = sava.handle()
        let copy = h
        let a = put(h, 60)
        let b = copy.share(put(copy, 5))
        var heights = h.vector<Int>()
        heights.append(a.pointee.height)
        heights.append(b.pointee.height)
        heights.append(2)
        return heights.at(0).pointee + heights.at(1).pointee + heights.at(2).pointee
    }
})");
}

TEST_CASE("region handles serve fixed regions and sub-regions", "[regions][ambient][native]") {
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func put(_ r: borrowing core.RegionHandle, _ height: Int) -> Local<Kale> from r {
    return r.new(Kale(height: height))
}
func main() -> Int {
    var total = 0
    var stone: [UInt; 16] = [0; 16]
    region kotor(over: &stone) {
        let a = put(kotor.handle(), 60)
        total += a.pointee.height
        // A fixed region's handle fails when the storage runs out.
        var full = false
        while !full {
            switch kotor.handle().try_new(Kale(height: 1)) {
            case .ok(_): total += 0
            case .err(_): full = true
            }
        }
    }
    region beograd {
        let base = put(beograd.handle(), 5)
        for round in 0..<3 {
            region scratch(within: beograd.handle()) {
                let t = put(scratch.handle(), round)
                total += t.pointee.height
            }
        }
        total += base.pointee.height - 1
    }
    return total
})");
}

TEST_CASE("a region without state hands out a handle that never allocates",
          "[regions][ambient][native]") {
    collection_test::execute(R"(import core
struct Kale { var height: Int }
struct Prazno {}
@align(32) struct Siroko { var a: Int }
func probe(_ h: borrowing core.RegionHandle) -> Int {
    var failed = 0
    switch h.try_new(Kale(height: 1)) { case .ok(_): failed += 0 case .err(_): failed += 1 }
    switch h.try_new(Prazno()) { case .ok(_): failed += 0 case .err(_): failed += 1 }
    switch h.try_new(Siroko(a: 1)) { case .ok(_): failed += 0 case .err(_): failed += 1 }
    if case .none = h.try_vector<Int>(capacity: 4) { failed += 1 }
    region dno(within: h) {
        switch dno.try_new(Kale(height: 1)) { case .ok(_): failed += 0 case .err(_): failed += 1 }
    }
    return failed
}
func main() -> Int {
    var total = 0
    for _ in 0..<3 {
        var pebble: [UInt; 2] = [0; 2]
        region sitni(over: &pebble) {
            total += probe(sitni.handle())
            region pod(within: sitni) {
                total += probe(pod.handle())
            }
        }
    }
    // Zero-size values in a real region still take no bytes and succeed.
    region bihac {
        let _ = bihac.handle().new(Prazno())
        total += 37
    }
    return total
})");
}

TEST_CASE("values allocated through a handle keep their region's lifetime rules",
          "[regions][ambient][diagnostics]") {
    expect(R"(import core
struct Kale { var height: Int }
func put(_ r: borrowing core.RegionHandle, _ h: Int) -> Local<Kale> from r {
    return r.new(Kale(height: h))
}
func main() -> Int {
    var drina = core.region()
    let a = put(drina.handle(), 60)
    drina.reset()
    return a.pointee.height
})",
           BorrowExpectation::BorrowViolation, "E0273");
    expect(R"(import core
struct Kale { var height: Int }
func put(_ r: borrowing core.RegionHandle, _ h: Int) -> Local<Kale> from r {
    return r.new(Kale(height: h))
}
func make() -> Local<Kale> from () {
    region drina {
        return put(drina.handle(), 67)
    }
}
func main() -> Int { return make().pointee.height })",
           BorrowExpectation::BorrowViolation, "E0273");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var kept = 0
    region beograd {
        var outside: Local<Kale>? = nil
        region scratch(within: beograd) {
            outside = .some(scratch.handle().new(Kale(height: 67)))
        }
        if case .some(let k) = borrow outside { kept = k.pointee.pointee.height }
    }
    return kept
})",
           BorrowExpectation::BorrowViolation);
    expect(R"(import core
struct Kale { var height: Int }
func put(_ r: borrowing core.RegionHandle, _ h: Int) -> Local<Kale> from r {
    return r.new(Kale(height: h))
}
func main() -> Int {
    var drina = core.region()
    var total = 0
    for round in 0..<3 {
        let a = put(drina.handle(), 20 + round)
        total += a.pointee.height
        drina.reset()
    }
    return total + 4
})",
           BorrowExpectation::ValidBoth);
}

TEST_CASE("a function that uses region allocates in its caller's region",
          "[regions][ambient][native]") {
    collection_test::execute(R"(import core
scoped struct Cvor {
    var left: Local<Cvor>? = nil
    var right: Local<Cvor>? = nil
}
func bottom_up(_ depth: Int) -> Local<Cvor> uses region {
    if depth == 0 { return region.new(Cvor()) }
    return region.new(Cvor(left: .some(bottom_up(depth - 1)), right: .some(bottom_up(depth - 1))))
}
func check(_ node: borrowing Cvor) -> Int {
    var total = 1
    if case .some(let left) = borrow node.left { total += check(*left.pointee) }
    if case .some(let right) = borrow node.right { total += check(*right.pointee) }
    return total
}
func main() -> Int {
    region drina {
        let tree = bottom_up(5)
        return check(*tree) + 4
    }
})");
    collection_test::execute(kale + R"(struct Grad {
    var base: Int
    func build(_ h: Int) -> Local<Kale> uses region { return put(self.base + h) }
}
func pick<T: ?Storable>(_ value: T) -> Local<T> from (region, value) uses region {
    return region.new(consume value)
}
effect Saat { func tick() -> Int }
struct Sabit: Saat { let n: Int; func tick() -> Int { return self.n } }
func both(_ h: Int) -> Local<Kale> uses region, Saat { return put(h + Saat.tick()) }
func deep(_ n: Int, _ acc: Int) -> Int uses region {
    if n == 0 { return acc }
    let k = put(1)
    become deep(n - 1, acc + k.pointee.height)
}
func main() -> Int {
    var total = 0
    var stone: [UInt; 32] = [0; 32]
    region kotor(over: &stone) {
        total += put(10).pointee.height
        region drina {
            total += put(5).pointee.height
        }
        region scratch(within: kotor) {
            total += Grad(base: 1).build(2).pointee.height
        }
        let any = pick(7)
        total += any.pointee
    }
    let r = core.region()
    provide region = r, Saat = Sabit(n: 30) {
        total += both(2).pointee.height
    }
    let h = r.handle()
    provide region = h {
        total += deep(10, 0)
    }
    return total
})");
}

TEST_CASE("the region is the first evidence parameter", "[regions][ambient][mir]") {
    auto c = check(kale + "func main() -> Int { region r { return put(67).pointee.height } }\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    INFO(dump);
    CHECK(dump.find("evidence.region") != std::string::npos);
}

TEST_CASE("values from uses region functions keep their region's lifetime rules",
          "[regions][ambient][diagnostics]") {
    expect(kale + R"(func main() -> Int {
    var kept = 0
    var outside: Local<Kale>? = nil
    region drina { outside = .some(put(67)) }
    if case .some(let k) = borrow outside { kept = k.pointee.pointee.height }
    return kept
})",
           BorrowExpectation::BorrowViolation, "E0273");
    auto escape = kale + R"(func make() -> Local<Kale> from () {
    region drina { return put(67) }
}
func main() -> Int { return make().pointee.height })";
    expect(escape, BorrowExpectation::BorrowViolation, "E0273");
    CHECK(noted(notes(escape, "E0273"), "declare 'uses region'"));
    expect(kale + R"(func main() -> Int {
    region drina {
        let a = put(60)
        drina.reset()
        return a.pointee.height
    }
})",
           BorrowExpectation::BorrowViolation, "E0273");
    collection_test::execute(kale + R"(func main() -> Int {
    var total = 0
    region drina {
        for round in 0..<3 {
            let a = put(20 + round)
            total += a.pointee.height
            drina.reset()
        }
    }
    return total + 4
})");
}

TEST_CASE("from clauses name the region beside other inputs", "[regions][ambient][native]") {
    collection_test::execute(R"(import core
scoped struct Rec { let word: ReadSpan<Int>; var next: Local<Rec>? = nil }
func first(_ text: ReadSpan<Int>) -> Local<Rec> from (region, text) uses region {
    return region.new(Rec(word: text))
}
func pick(_ text: ReadSpan<Int>) -> ReadSpan<Int> from text uses region {
    let _ = region.new(67)
    return text
}
func main() -> Int {
    let numbers = [60, 7]
    var kept = 0
    var view: ReadSpan<Int>? = nil
    region drina {
        let r = first(core.read_span(numbers))
        kept = r.pointee.word[0]
        view = .some(pick(core.read_span(numbers)))
    }
    if case .some(let v) = view { kept += v[1] }
    return kept
})");
    auto missing = R"(import core
struct Kale { var height: Int }
func wrong(_ text: ReadSpan<Int>) -> Local<Kale> from text uses region {
    return region.new(Kale(height: text[0]))
}
func main() -> Int { return 0 })";
    expect(missing, BorrowExpectation::BorrowViolation, "E0218");
    CHECK(noted(notes(missing, "E0218"), "add 'region' to 'from'"));
    auto implied = R"(import core
func wrong(_ text: ReadSpan<Int>) -> ReadSpan<Int> uses region {
    let _ = region.new(1)
    return text
}
func main() -> Int { return 0 })";
    expect(implied, BorrowExpectation::BorrowViolation, "E0218");
    CHECK(noted(notes(implied, "E0218"), "write 'from (region, text)'"));
}

TEST_CASE("a call that needs a region without one is E0700", "[regions][ambient][diagnostics]") {
    auto root = kale + "func main() -> Int { return put(67).pointee.height }\n";
    CHECK(errors(root) == Codes{{"E0700", "put(67)"}});
    CHECK(noted(notes(root, "E0700"), "region name { ... }"));
    auto c = check(root);
    CHECK(c->diagnostics.render_json(c->sources).find("\"code\":\"E0700\"") != std::string::npos);
    auto inner = kale + R"(func twice(_ h: Int) -> Int { return put(h).pointee.height * 2 }
func main() -> Int { region r { return twice(33) + 1 } })";
    CHECK(errors(inner) == Codes{{"E0700", "put(h)"}});
    auto repaired = fixed(inner);
    CHECK(repaired.find("func twice(_ h: Int) -> Int uses region {") != std::string::npos);
    CHECK(errors(repaired).empty());
    auto closure = kale + R"(func main() -> Int {
    region drina {
        let f = { [] (x: Int) -> Int in return put(x).pointee.height }
        return f(67)
    }
})";
    CHECK(errors(closure) == Codes{{"E0700", "put(x)"}});
    CHECK(fixed(closure).find("{ [region] (x: Int)") != std::string::npos);
    CHECK(errors("import core\nfunc main() -> Int { let _ = region.new(1)\n return 0 }\n") ==
          Codes{{"E0700", "region"}});
}

TEST_CASE("uses region is checked like an effect entry", "[regions][ambient][diagnostics]") {
    auto c = check(kale + R"(func lazy(_ h: Int) -> Int uses region { return h }
func main() -> Int { region r { return lazy(67) } })");
    REQUIRE(c->ok());
    bool warned = false;
    for (const auto& d : c->diagnostics.all()) {
        warned |= d.code == "W0006" && d.message.find("'uses region'") != std::string::npos;
    }
    CHECK(warned);
    CHECK(errors(kale + "func twice() -> Int uses region, region { return 1 }\n"
                        "func main() -> Int { return 0 }\n") == Codes{{"E0701", "region"}});
    CHECK(errors("func f() -> Int uses region { return 1 }\nfunc main() -> Int { return 0 }\n") ==
          Codes{{"E0701", "region"}});
}

TEST_CASE("positions that cannot use the region yet are E0276", "[regions][ambient][diagnostics]") {
    CHECK(errors("import core\nasync func later() -> Int uses region { return 1 }\n"
                 "func main() -> Int { return 0 }\n") == Codes{{"E0276", "region"}});
    CHECK(errors("import core\nfunc counting() -> yields Int uses region { yield 1 }\n"
                 "func main() -> Int { return 0 }\n") == Codes{{"E0276", "region"}});
    CHECK(errors("import core\nprotocol Gradi { func gradi() -> Int uses region }\n"
                 "func main() -> Int { return 0 }\n") == Codes{{"E0276", "region"}});
    CHECK(errors(kale + "func main() -> Int {\n    let f = put\n    return 0\n}\n") ==
          Codes{{"E0276", "put"}});
    CHECK(errors("import core\nfunc apply(_ f: (Int) -> Int uses region) -> Int { return 0 }\n"
                 "func main() -> Int { return 0 }\n") == Codes{{"E0276", "region"}});
    CHECK(errors("import core\nfunc main() -> Int {\n"
                 "    let f = { [] (x: Int) -> Int uses region in return x }\n"
                 "    return f(1)\n}\n")
              .front() == std::pair<std::string, std::string>{"E0276", "region"});
}

TEST_CASE("provide region takes a region or a handle", "[regions][ambient][diagnostics]") {
    auto codes = errors(R"(import core
func main() -> Int {
    var r = core.region()
    provide region = &r { }
    provide region = 5 { }
    r.reset()
    return 0
})");
    CHECK(codes == Codes{{"E0706", "&r"}, {"E0706", "5"}});
}

TEST_CASE("region stays an ordinary name", "[regions][ambient][native]") {
    collection_test::execute(R"(import core
func main() -> Int {
    let region = 60
    let more = { [region] (x: Int) -> Int in return x + region }
    return more(7)
})");
    collection_test::execute(kale + R"(func shape(_ region: Int) -> Int uses region {
    return put(region).pointee.height
}
func main() -> Int { region drina { return shape(67) } })");
    collection_test::execute(R"(import core
func ending() -> Int { return 67 }
func start() -> Int {
    region drina {
        let _ = drina.new(1)
        become ending()
    }
}
func main() -> Int { return start() })");
}

TEST_CASE("closures capture the ambient region with [region]", "[regions][ambient][native]") {
    collection_test::execute(R"(import core
struct Kale { var height: Int }
func apply<F: ?Owned & Call<(Int) -> Int>>(_ f: borrowing F, _ x: Int) -> Int { return f(x) }
func build(_ n: Int) -> Int uses region {
    let make = { [region] (x: Int) -> Int in return region.new(Kale(height: x)).pointee.height }
    return make(n) + apply(make, 1)
}
func main() -> Int {
    var total = 0
    region drina {
        total += build(30)
        let maker = { [region] (x: Int) -> Local<Kale> from self in
            return region.new(Kale(height: x))
        }
        let a = maker(20)
        let b = maker(16)
        total += a.pointee.height + b.pointee.height
    }
    return total
})");
    expect(R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var kept: Local<Kale>? = nil
    region drina {
        let maker = { [region] (x: Int) -> Local<Kale> from self in
            return region.new(Kale(height: x))
        }
        kept = .some(maker(67))
    }
    if case .some(let k) = borrow kept { return k.pointee.pointee.height }
    return 0
})",
           BorrowExpectation::BorrowViolation, "E0211");
    CHECK(errors(R"(import core
func main() -> Int {
    region drina {
        let f = { [region, region] (x: Int) -> Int in return x }
        return f(67)
    }
})") == Codes{{"E0701", "region"}});
    CHECK(errors(R"(import core
func main() -> Int {
    let f = { [region] (x: Int) -> Int in return x }
    return f(67)
})") == Codes{{"E0700", "region"}});
}

TEST_CASE("scratch blocks free their memory and leave the caller's region growable",
          "[regions][ambient][scratch][native]") {
    collection_test::execute(R"(import core
func primes(below n: Int) -> core.LocalVector<Int> uses region {
    var found = region.vector<Int>(capacity: 2)
    scratch {
        var sieve = region.vector<Bool>(capacity: n)
        for _ in 0..<n { sieve.append(true) }
        var i = 2
        while i < n {
            if sieve.at(i).pointee {
                found.append(i)
                var j = i * i
                while j < n { sieve.at_mut(j).pointee = false; j += i }
            }
            i += 1
        }
    }
    return consume found
}
func nested(_ depth: Int) -> Int uses region {
    if depth == 0 { return region.new(1).pointee }
    var total = 0
    scratch {
        let here = region.new(depth)
        total = nested(depth - 1) + here.pointee
    }
    return total
}
func main() -> Int {
    var total = 0
    region drina {
        total += primes(below: 100).count()
        total += nested(5)
        scratch izmir_scratch {
            let k = izmir_scratch.new(20)
            total += k.pointee
        }
    }
    scratch {
        total += region.new(6).pointee
    }
    for round in 0..<200 {
        scratch {
            var big = region.vector<Int>(capacity: 65536)
            big.append(round)
            if big.at(0).pointee != round { total = 0 }
        }
    }
    core.release_scratch()
    scratch { total += region.new(0).pointee }
    return total
})");
    collection_test::execute(R"(import core
func h(_ v: inout core.LocalVector<Int>) {
    scratch {
        let _ = region.new(1)
        for i in 0..<64 { v.append(i) }
    }
}
func main() -> Int {
    var total = 0
    scratch {
        var v = region.vector<Int>(capacity: 1)
        h(&v)
        total = v.count() + 3
    }
    return total
})");
    collection_test::execute(R"(import core
func main() -> Int {
    let scratch = core.region()
    let _ = scratch.new(1)
    return 67
})");
}

TEST_CASE("scratch blocks are checked like regions", "[regions][ambient][scratch][diagnostics]") {
    auto kept = R"(import core
struct Kale { var height: Int }
func main() -> Int {
    var kept: Local<Kale>? = nil
    scratch { kept = .some(region.new(Kale(height: 67))) }
    if case .some(let k) = borrow kept { return k.pointee.pointee.height }
    return 0
})";
    expect(kept, BorrowExpectation::BorrowViolation, "E0273");
    auto c = check(kept);
    REQUIRE_FALSE(c->diagnostics.all().empty());
    CHECK(c->diagnostics.all()[0].message.starts_with("the scratch block ends here"));
    CHECK(errors(R"(import core
import task
async func later() -> Int {
    scratch {
        let _ = region.new(1)
        await task.yield_now()
    }
    return 67
}
func main() -> Int { return 0 })") == Codes{{"E0278", "await task.yield_now()"}});
    CHECK(errors("func main() -> Int {\n    scratch { }\n    return 0\n}\n") ==
          Codes{{"E0701", "scratch"}});
}

TEST_CASE("scratch blocks of one stack close in order", "[regions][ambient][scratch][native]") {
    concurrency_test::traps(R"(import core
func main() -> Int {
    scratch outer {
        let _ = outer.new(1)
        region heap {
            scratch {
                scratch {
                    let _ = region.new(2)
                    drop(outer)
                }
            }
        }
    }
    return 67
})",
                            "scratch blocks close in the order they opened");
    concurrency_test::traps(R"(import core
func k(_ v: inout core.LocalVector<Int>) {
    scratch {
        for i in 0..<64 { v.append(i) }
    }
}
func h(_ v: inout core.LocalVector<Int>) {
    scratch { k(&v) }
}
func main() -> Int {
    scratch {
        var v = region.vector<Int>(capacity: 1)
        h(&v)
    }
    return 67
})",
                            "a region cannot allocate while a sub-region of it is open");
}

TEST_CASE("each thread has its own scratch stacks", "[regions][ambient][scratch][context]") {
    concurrency_test::execute(R"(import core
func work(_ n: Int) -> Int {
    var total = 0
    region mine {
        for i in 0..<n {
            scratch {
                let k = region.new(i)
                total += k.pointee
            }
        }
    }
    return total
}
func main() -> Int {
    let a = core.spawn(work, 10)
    let b = core.spawn(work, 7)
    return core.join(consume a) + core.join(consume b) + work(1) + 1
})");
}

TEST_CASE("scratch blocks need the runtime", "[regions][ambient][scratch][bare]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-none";
    auto bare = compile({{"kotor.yugo", R"(import core
@export("C", name: "kotor_scratch")
public func kotor_scratch() -> Int {
    scratch { return region.new(67).pointee }
}
)"}},
                        options);
    INFO(bare->diagnostics.render_text(bare->sources));
    bool reported = std::any_of(bare->diagnostics.all().begin(), bare->diagnostics.all().end(),
                                [](const Diagnostic& d) { return d.code == "E0840"; });
    CHECK(reported);
    auto fixed_region = compile({{"kotor.yugo", R"(import core
func put(_ h: Int) -> Local<Int> uses region { return region.new(h) }
@export("C", name: "kotor_fixed")
public func kotor_fixed() -> Int {
    var stone: [UInt; 16] = [0; 16]
    region kotor(over: &stone) { return put(67).pointee }
}
)"}},
                                options);
    INFO(fixed_region->diagnostics.render_text(fixed_region->sources));
    CHECK(fixed_region->ok());
}

TEST_CASE("region maps live in a region", "[regions][ambient][collections][native]") {
    collection_test::execute(R"(import core
import text
struct Kale { var height: Int }
func census(_ n: Int) -> core.LocalMap<Int, Local<Kale>> uses region {
    var map = region.map<Int, Local<Kale>>()
    for i in 0..<n { map.insert(i, region.new(Kale(height: i))) }
    map.insert(3, region.new(Kale(height: 30)))
    return consume map
}
func main() -> Int {
    var total = 0
    region drina {
        let map = census(1000)
        if map.count() == 1000 { total += 10 }
        if case .some(let k) = map.get(3) { total += k.pointee.pointee.height }
        if case .some(let k) = map.get(999) { total += k.pointee.pointee.height - 999 }
        if map.contains(999) && !map.contains(1000) { total += 1 }
        var names = region.map<text.String, Int>(capacity: 2)
        switch text.string("Mostar") { case .ok(let s): names.insert(consume s, 6) case .err(_): return 1 }
        switch text.string("Ohrid") { case .ok(let s): names.insert(consume s, 0) case .err(_): return 2 }
        if case .some(let v) = names.get_matching(text.literal("Mostar")) { total += v.pointee }
        switch text.string("Ohrid") {
        case .ok(let key):
            if case .some(var m) = names.get_mut(key) { m.pointee += 20 }
            if case .some(let v) = names.get(key) { total += v.pointee }
        case .err(_): return 3
        }
        // Values with cleanup are destroyed with the map.
        var buffers = region.map<Int, core.Buffer<Int>>()
        for i in 0..<8 {
            var b = core.buffer<Int>(capacity: 1)
            b.append(i)
            buffers.insert(i, consume b)
        }
        if case .some(let b) = buffers.get(7) { total += b.pointee[0] - 7 }
    }
    return total
})");
    collection_test::execute(R"(import core
func main() -> Int {
    var stone: [UInt; 128] = [0; 128]
    var inserted = 0
    region kotor(over: &stone) {
        guard case .some(var map) = kotor.handle().try_map_seeded<Int, Int>(
            capacity: 4, seed: core.HashSeed(low: 6, high: 7)) else { return 1 }
        var full = false
        while !full {
            switch map.try_insert(inserted, inserted) {
            case .ok(_): inserted += 1
            case .err(_): full = true
            }
        }
        if map.count() != inserted { return 2 }
    }
    return if inserted > 0 { 67 } else { 3 }
})");
}

TEST_CASE("region strings are append-only and copy into the caller's region",
          "[regions][ambient][collections][native]") {
    collection_test::execute(R"(import core
import text
func greeting(_ city: text.View, _ count: Int) -> text.LocalString uses region {
    let line = text.local_string()
    line.append(text.literal("Zdravo, "))
    line.append(city)
    _ = line.append_format(", \(count) mostova")
    return consume line
}
// Text built in a scratch block, copied out: the result depends only on the caller's region.
func shout(_ word: text.View) -> text.LocalString uses region {
    let result = text.local_string()
    scratch {
        let temp = text.local_string()
        temp.append(word)
        temp.append(text.literal("!"))
        let early = temp.view()
        temp.append(text.literal("!"))
        result.append(early)
        result.append(temp.view())
    }
    return consume result
}
func main() -> Int {
    var total = 0
    region drina {
        let line = greeting(text.literal("Mostar"), 67)
        if text.equal(line.view(), text.literal("Zdravo, Mostar, 67 mostova")) { total += 50 }
        let copy = text.local_copy(line.view())
        total += copy.byte_count() - 19
        let loud = shout(text.literal("Hej"))
        if text.equal(loud.view(), text.literal("Hej!Hej!!")) { total += 10 }
    }
    return total
})");
    expect(R"(import core
import text
func main() -> Int {
    var kept = 0
    var outside: text.View? = nil
    region drina {
        let s = text.local_copy(text.literal("Kotor"))
        outside = .some(s.view())
    }
    if case .some(let v) = outside { kept = text.byte_count(v) }
    return kept
})",
           BorrowExpectation::BorrowViolation);
}
