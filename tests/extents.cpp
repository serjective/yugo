#include "concurrency_support.h"
#include "yugo/backend.h"
#include "yugo/format.h"
#include "yugo/frontend.h"
#include "yugo/mir.h"
#include "yugo/support.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>

using namespace yugo;
using concurrency_test::compile;
using concurrency_test::execute;
using concurrency_test::first_error;
using concurrency_test::traps;

namespace {
std::vector<std::string> error_codes(const Compilation& c) {
    std::vector<std::string> codes;
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            codes.push_back(diagnostic.code);
        }
    }
    return codes;
}
bool has_code(const std::string& source, std::string_view code) {
    auto c = compile(source);
    auto codes = error_codes(*c);
    INFO(c->diagnostics.render_text(c->sources));
    return std::find(codes.begin(), codes.end(), code) != codes.end();
}
#ifdef YUGO_HAS_LLVM
std::string function_body(const std::string& ir, std::string_view name) {
    std::regex definition("define[^\\n]*" + std::string(name) + "[^\\n]*\\{");
    std::smatch match;
    if (!std::regex_search(ir, match, definition)) {
        return {};
    }
    auto begin = static_cast<size_t>(match.position(0));
    auto end = ir.find("\n}\n", begin);
    return ir.substr(begin, end == std::string::npos ? std::string::npos : end - begin);
}
size_t bounds_traps(const std::string& ir, std::string_view name) {
    std::map<std::string, std::string> messages;
    std::regex global(R"re((@[\w.]+) = [^\n]*c"([^"]*)\\00")re");
    for (std::sregex_iterator it(ir.begin(), ir.end(), global), end; it != end; ++it) {
        messages[(*it)[1]] = (*it)[2];
    }
    auto body = function_body(ir, name);
    REQUIRE(!body.empty());
    std::regex call(R"re(call void @_yugo_rt_trap\([^)]*ptr (@[\w.]+)\))re");
    size_t count = 0;
    for (std::sregex_iterator it(body.begin(), body.end(), call), end; it != end; ++it) {
        auto message = messages[(*it)[1]];
        count += message == "span index out of bounds" || message == "index out of bounds";
    }
    return count;
}
#endif
}

TEST_CASE("extent blocks view spans and collections of one count", "[extents]") {
    execute(R"(
import core
// A block over two spans: one count check, then indices of the extent.
func ohrid_double(_ a: ReadSpan<Int>, _ b: WriteSpan<Int>) -> Int {
    extent n of (a, inout b) {
        for i in n.indices() { b[i] = a[i] &* 2 }
    }
    return b[0] + b[2]
}
// Collections and fixed arrays: their span()/mutable_span(), as slices take them.
func bitola_collections() -> Int {
    var buffer = core.buffer<Int>(capacity: 3)
    for i in 0..<3 { buffer.append(i) }
    let fixed = [4, 5, 6]
    var total = 0
    extent n of (inout buffer, fixed) {
        for i in n.indices() { buffer[i] = buffer[i] &+ fixed[i] }
        total = n.count
    }
    return total &+ buffer[0] &+ buffer[1] &+ buffer[2]
}
// The count form, with views attached later and the index methods.
func struga_count(_ count: Int) -> Int {
    var distance = core.buffer<Int>(capacity: count)
    for _ in 0..<count { distance.append(0) }
    var total = 0
    extent n(count: count) {
        let dist = n.mutable_view(&distance)
        for i in n.indices() { dist[i] = i.value &* 3 }
        if let last = n.last() { total = dist[last] }
        if let raw = n.index(1) { total = total &+ dist[raw] }
        if n.index(count) == .none && n.index(-1) == .none { total = total &+ 1 }
        if let first = n.first(), let after = n.index_after(first) {
            total = total &+ after.value
            if let back = n.index_before(after) { total = total &+ back.value }
        }
    }
    return total
}
// A block runs again with another count each iteration; an empty extent has no indices.
func prespa_loop() -> Int {
    var total = 0
    for size in 0..<4 {
        var values = core.buffer<Int>(capacity: size)
        for i in 0..<size { values.append(i) }
        extent n of (values) {
            for i in n.indices() { total = total &+ values[i] }
            if n.first() == .none { total = total &+ 10 }
        }
    }
    return total
}
func kotor_recurse(_ a: ReadSpan<Int>, _ depth: Int) -> Int {
    if depth == 0 { return 0 }
    var total = 0
    extent n of (a) {
        if let i = n.index(depth &- 1) { total = a[i] &+ kotor_recurse(a, depth &- 1) }
    }
    return total
}
func main() -> Int {
    var a = core.buffer<Int>(capacity: 3)
    var b = core.buffer<Int>(capacity: 3)
    for i in 0..<3 { a.append(i &+ 10); b.append(0) }
    let doubled = ohrid_double(a.span(), b.mutable_span())          // 20 + 24 = 44
    let collections = bitola_collections()                         // 3 + 4 + 6 + 8 = 21
    let counted = struga_count(5)                                  // 12 + 3 + 1 + 1 + 0 = 17
    let looped = prespa_loop()                                     // 10 + 0 + 1 + 3 = 14
    let recursed = kotor_recurse(a.span(), 3)                      // 12 + 11 + 10 = 33
    return doubled + collections + counted + looped + recursed - 62
}
)");
}

TEST_CASE("field paths of a local are extent operands", "[extents][columns]") {
    execute(R"(
import core
noncopyable scoped struct Pair {
    let a: ReadSpan<Int>
    let b: WriteSpan<Int>
}
struct Spark: core.Columnar {
    var x: Int
    var vx: Int
    let tag: u8
}
func ohrid_pair(_ p: borrowing Pair) -> Int {
    extent n of (p.a, inout p.b) {
        for i in n.indices() { p.b[i] = p.a[i] &* 2 }
    }
    return p.b[0] &+ p.b[2]
}
func bitola_columns() -> Int {
    var g = core.columns<Spark>(capacity: 2)
    for i in 0..<5 { g.append(Spark(x: i, vx: 10, tag: u8(i))) }
    let view = g.mutable_columns()
    extent n of (inout view.x, view.vx, view.tag) {
        for i in n.indices() { view.x[i] = view.x[i] &+ view.vx[i] &* Int(view.tag[i]) }
    }
    return g[4].x
}
func struga_fixed() -> Int {
    var c = core.fixed_columns_repeating<Spark, 3>(Spark(x: 1, vx: 2, tag: 3))
    let v = c.mutable_columns()
    var total = 0
    extent n of (v.vx, inout v.x) {
        for i in n.indices() { v.x[i] = v.x[i] &+ v.vx[i] }
        total = n.count
    }
    return total &+ c[2].x
}
func tuzla_shadow() -> Int {
    var c = core.fixed_columns_repeating<Spark, 2>(Spark(x: 1, vx: 2, tag: 3))
    let v = c.mutable_columns()
    var total = 0
    extent n of (inout v.x) {
        for i in n.indices() { v.x[i] = 5 }
        let v = Spark(x: 4, vx: 0, tag: 0)
        total = v.x
    }
    return total &+ c[0].x
}
func main() -> Int {
    let xs = [1, 2, 3]
    var ys = [0, 0, 0]
    let pair = Pair(a: core.read_span(xs), b: core.write_span(&ys))
    let doubled = ohrid_pair(pair)                     // 2 + 6 = 8
    return doubled + bitola_columns() + struga_fixed() + tuzla_shadow()   // 8 + 44 + 6 + 9
}
)");
    auto header = std::string(R"(
import core
struct Spark: core.Columnar { var x: f64
 var vx: f64 }
struct Holder { var count: Int }
func use(_ v: borrowing core.ColumnsWrite<Spark>) {}
func f(_ g: inout core.Columns<Spark>) {
    let view = g.mutable_columns()
)");
    auto twice = first_error(header + "extent n of (view.x, inout view.x) { print(n.count) }\n}\n"
                                      "func main() -> Int { return 0 }\n");
    CHECK(twice.code == "E0292");
    CHECK(twice.message == "'view.x' appears twice in this extent");
    auto inside = first_error(header + "extent n of (view, view.x) { print(n.count) }\n}\n"
                                       "func main() -> Int { return 0 }\n");
    CHECK(inside.code == "E0292");
    CHECK(inside.message == "'view.x' is part of 'view' in this extent");
    CHECK(has_code(header + "let h = Holder(count: 3)\nextent n of (h.count) { print(n.count) }\n}"
                            "\nfunc main() -> Int { return 0 }\n",
                   "E0292"));
    CHECK(has_code(header +
                       "extent n of (inout view.x) {\n use(view)\n view.x[n.count - 1] = 1.0\n}"
                       "\n}\nfunc main() -> Int { return 0 }\n",
                   "E0211"));
    CHECK(has_code(header + "extent n of (view.y) { print(n.count) }\n}\n"
                            "func main() -> Int { return 0 }\n",
                   "E0201"));
}

TEST_CASE("indices of an extent compare, hash, sort and format", "[extents]") {
    execute(R"(
import core
func izmir_keys(_ a: ReadSpan<Int>) -> Int {
    var total = 0
    extent n of (a) {
        var seen = core.hash_set<core.Index<n>>(capacity: 4)
        for i in n.indices() { _ = seen.insert(i) }
        if let first = n.first() {
            if seen.contains(first) { total = total &+ 1 }
            if let last = n.last() {
                if first < last && last > first && first != last { total = total &+ 2 }
                let ordered = first.compare(last)
                if case .less = ordered { total = total &+ 4 }
            }
        }
        var order = core.buffer<core.Index<n>>(capacity: 4)
        for i in n.indices() { order.append(i) }
        if let last = n.last() { order[0] = last }
        total = total &+ order[0].value &* 10 &+ seen.count()
    }
    return total
}
func main() -> Int {
    let a = [1, 2, 3, 4]
    return izmir_keys(core.read_span(a)) + 26      // 7 + 30 + 4 = 41
}
)");
}

TEST_CASE("closures and generic code see an extent's values", "[extents]") {
    execute(R"(
import core
func edirne_pass<T: core.Equatable & Copyable>(_ value: T) -> T { return value }
func edirne(_ a: ReadSpan<Int>) -> Int {
    var total = 0
    var later: Unique<any Call<() -> Int>>? = .none
    extent n of (a) {
        let read = { [a] (i: core.Index<n>) -> Int in return a[i] }
        for i in n.indices() { total = total &+ read(edirne_pass(i)) }
        // An erased closure leaves the block; what it captured is from this run.
        if let last = n.last() {
            let captured = core.unique({ [value = a[last], last] () -> Int in
                return value &+ last.value
            })
            later = .some(Unique<any Call<() -> Int>>(consume captured))
        }
    }
    if let call = consume later { total = total &+ call.pointee() }
    return total
}
func main() -> Int {
    let a = [10, 20, 30]
    return edirne(core.read_span(a)) - 25      // 60 + 32 - 25
}
)");
}

TEST_CASE("extents check counts once, at the block", "[extents]") {
    traps(R"(
import core
func sofia(_ a: ReadSpan<Int>, _ b: ReadSpan<Int>) -> Int {
    var total = 0
    extent n of (a, b) {
        for i in n.indices() { total = total &+ a[i] &+ b[i] }
    }
    return total
}
func main() -> Int {
    let a = [1, 2, 3]
    let b = [1, 2]
    return sofia(core.read_span(a), core.read_span(b))
}
)",
          "extent n: b.count == n.count (left: 2, right: 3)");
    traps(R"(
import core
func main() -> Int {
    var total = 0
    let count = 3 - 4
    extent n(count: count) {
        for i in n.indices() { total = total &+ i.value }
    }
    return total
}
)",
          "extent n: count >= 0");
    traps(R"(
import core
func main() -> Int {
    var values = core.buffer<Int>(capacity: 2)
    values.append(67)
    var total = 0
    extent n(count: 2) {
        let view = n.mutable_view(&values)
        for i in n.indices() { view[i] = 1 }
        total = 1
    }
    return total
}
)",
          "extent n: values.count == n.count (left: 1, right: 2)");
}

TEST_CASE("brand-generic functions take spans of their caller's extent", "[extents]") {
    execute(R"(
import core
@inline(.never) func ankara_dot<extent n>(_ a: ReadSpan<Int, n>, _ b: ReadSpan<Int, n>) -> Int {
    var total = 0
    for i in a.extent.indices() { total = total &+ a[i] &* b[i] }
    return total
}
@inline(.never) func izmit_scale<extent n>(_ a: ReadSpan<Int, n>, _ out: WriteSpan<Int, n>,
                                           _ k: Int) {
    for i in out.extent.indices() { out[i] = a[i] &* k }
}
func bursa_last<extent n>(_ e: core.Extent<n>) -> core.Index<n>? { return e.last() }
// A plain span parameter takes a span of an extent as the span it is.
func trabzon_sum(_ values: ReadSpan<Int>) -> Int {
    var total = 0
    for x in values { total = total &+ x }
    return total
}
func main() -> Int {
    var a = core.buffer<Int>(capacity: 4)
    var b = core.buffer<Int>(capacity: 4)
    var c = core.buffer<Int>(capacity: 4)
    for i in 0..<4 { a.append(i); b.append(i + 1); c.append(0) }
    var result = 0
    extent n of (a, b, inout c) {
        result = ankara_dot<n>(a, b)                   // 0 + 2 + 6 + 12 = 20
        if let last = bursa_last(n) { result = result &+ a[last] }   // + 3
        result = result &+ trabzon_sum(a)              // + 6
        izmit_scale(a, consume c, 2)
    }
    extent m of (c) {
        result = result &+ ankara_dot(c, c)            // 0 + 4 + 16 + 36 = 56
    }
    return result - 18
}
)");
}

TEST_CASE("records and enums with extent parameters store indices", "[extents]") {
    execute(R"(
import core
struct Edge<extent n>: core.Equatable {
    let target: core.Index<n>
    let weight: Int
}
enum Step<extent n> {
    case jump(core.Index<n>)
    case halt
}
func sarajevo_paths(_ count: Int) -> Int {
    var distance = core.buffer<Int>(capacity: count)
    for _ in 0..<count { distance.append(1000) }
    var total = 0
    extent n(count: count) {
        var edges = core.buffer<Edge<n>>(capacity: count)
        for k in 0..<count {
            if let target = n.index((k + 1) % count) {
                edges.append(Edge<n>(target: target, weight: k))
            }
        }
        let dist = n.mutable_view(&distance)
        for e in edges { dist[e.target] = e.weight }
        if edges[0] == edges[0] && edges[0] != edges[1] { total = total &+ 1 }
        var program = core.buffer<Step<n>>(capacity: 2)
        if let last = n.last() { program.append(.jump(last)) }
        program.append(.halt)
        for step in program {
            switch step {
            case .jump(let to): total = total &+ dist[to]
            case .halt: total = total &+ 2
            }
        }
    }
    return total
}
func main() -> Int {
    return sarajevo_paths(10) + 56     // 1 + dist[9] (8) + 2
}
)");
}

// Random counts and raw positions (seed 67): the interpreter checks every index Collect proved
// in range, so a wrong proof is an internal error there, and native code must agree.
TEST_CASE("randomized extents agree across executions", "[extents]") {
    concurrency_test::Expectation expected;
    expected.output = "147403\n";
    execute(R"(
import core
struct Random {
    var state: u64
    mutating func next() -> u64 {
        self.state = self.state &+ 0x9E37_79B9_7F4A_7C15
        var z = self.state
        z = (z ^ (z >> 30)) &* 0xBF58_476D_1CE4_E5B9
        z = (z ^ (z >> 27)) &* 0x94D0_49BB_1331_11EB
        return z ^ (z >> 31)
    }
    mutating func below(_ bound: Int) -> Int { return Int(truncating: self.next() % u64(bound)) }
}
struct Hop<extent n> { let to: core.Index<n> }
@inline(.never) func trabzon_walk<extent n>(_ values: ReadSpan<Int, n>, _ hops: ReadSpan<Hop<n>>) -> Int {
    var total = 0
    for h in hops { total = total &+ values[h.to] }
    return total
}
func main() -> Int {
    var random = Random(state: 67)
    var checksum = 0
    for _ in 0..<200 {
        let count = random.below(17)
        var values = core.buffer<Int>(capacity: count)
        var mirror = core.buffer<Int>(capacity: count)
        for i in 0..<count { values.append(i &* 31); mirror.append(0) }
        extent n of (values, inout mirror) {
            var hops = core.buffer<Hop<n>>(capacity: 8)
            for _ in 0..<8 {
                // Raw positions from -3 to count + 3: only those in range become indices.
                let raw = random.below(count + 7) - 3
                if let i = n.index(raw) { hops.append(Hop<n>(to: i)); mirror[i] = mirror[i] &+ 1 }
            }
            checksum = checksum &+ trabzon_walk(values, hops.span())
            for i in n.indices() {
                if let next = n.index_after(i) { checksum = checksum &+ values[next] &- values[i] }
                if let previous = n.index_before(i) { checksum = checksum ^ mirror[previous] }
            }
        }
    }
    print(checksum)
    return 67
}
)",
            expected);
}

TEST_CASE("generators and async functions keep an extent across suspensions", "[extents]") {
    execute(R"(
import core
import task
func kayseri(_ a: ReadSpan<Int>) -> yields Int {
    extent n of (a) {
        for i in n.indices() { yield a[i] &* 2 }
    }
}
async func konya(_ values: borrowing core.Buffer<Int>) -> Int {
    var total = 0
    let view = values.span()
    extent n of (view) {
        for i in n.indices() {
            await task.yield_now()
            total = total &+ view[i]
        }
    }
    return total
}
func main() -> Int {
    let a = [1, 2, 3]
    var total = 0
    for x in kayseri(core.read_span(a)) { total = total &+ x }      // 12
    var b = core.buffer<Int>(capacity: 3)
    for i in 0..<3 { b.append(i &+ 10) }
    total = total &+ task.block_on(konya(b))                        // 33
    return total + 22
}
)");
}

TEST_CASE("one instance serves every extent", "[extents]") {
    auto c = compile(R"(
import core
func ankara_dot<extent n>(_ a: ReadSpan<Int, n>, _ b: ReadSpan<Int, n>) -> Int {
    var total = 0
    for i in a.extent.indices() { total = total &+ a[i] &* b[i] }
    return total
}
func main() -> Int {
    let a = [1, 2, 3]
    let b = [4, 5]
    var result = 0
    extent n of (a) { result = ankara_dot(a, a) }
    extent m of (b) {
        result = result &+ ankara_dot(b, b)
        var seen = core.hash_set<core.Index<m>>(capacity: 2)
        if let first = m.first() { _ = seen.insert(first) }
    }
    extent k of (a) {
        var seen = core.hash_set<core.Index<k>>(capacity: 2)
        if let first = k.first() { _ = seen.insert(first) }
    }
    return result
}
)",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    size_t dots = 0, inserts = 0;
    for (const auto& function : c->module.functions) {
        dots += function.name.find("ankara_dot") != std::string::npos;
        inserts += function.name.find("HashSet") != std::string::npos &&
                   function.name.find(".insert") != std::string::npos;
    }
    CHECK(dots == 1);
    CHECK(inserts == 1);
    CHECK(c->module.stable_symbols);
}

TEST_CASE("extent misuse is diagnosed", "[extents][diagnostics]") {
    CHECK(has_code(R"(
import core
func vardar(_ a: ReadSpan<Int>, _ b: ReadSpan<Int>) -> Int {
    var total = 0
    extent n of (a) {
        extent m of (b) {
            for i in n.indices() { total = total &+ b[i] }
        }
    }
    return total
}
func main() -> Int { return 0 }
)",
                   "E0293"));
    auto plain = first_error(R"(
import core
func vardar(_ a: ReadSpan<Int>, _ b: ReadSpan<Int>) -> Int {
    var total = 0
    extent n of (a) {
        for i in n.indices() { total = total &+ b[i] }
    }
    return total
}
func main() -> Int { return 0 }
)");
    CHECK(plain.code == "E0293");
    REQUIRE(plain.fixes.size() == 1);
    CHECK(plain.fixes[0].replacement == ".value");
    CHECK_FALSE(plain.fixes[0].machine_applicable);
    CHECK(has_code(R"(
import core
func neretva<extent n>(_ a: ReadSpan<Int, n>, _ b: ReadSpan<Int, n>) -> Int { return 0 }
func main() -> Int {
    let a = [1, 2]
    let b = [3, 4]
    var total = 0
    extent n of (a) {
        extent m of (b) { total = neretva(a, b) }
    }
    return total
}
)",
                   "E0293"));
    CHECK(has_code(R"(
import core
func neretva<extent n>(_ a: ReadSpan<Int, n>) -> Int { return 0 }
func main() -> Int {
    let a = [1, 2]
    return neretva(core.read_span(a))
}
)",
                   "E0293"));
    CHECK(has_code(R"(
import core
func drina(_ s: inout ReadSpan<Int>) {}
func main() -> Int {
    let a = [1, 2]
    extent n of (a) {
        var view: ReadSpan<Int, n> = a
        drina(&view)
    }
    return 0
}
)",
                   "E0293"));
    CHECK(has_code(R"(
import core
func main() -> Int {
    let a = [1, 2]
    extent n of (a) { let x: n = 5 }
    return 0
}
)",
                   "E0292"));
    CHECK(has_code(R"(
import core
func main() -> Int {
    let x: core.Index<n>? = .none
    return 0
}
)",
                   "E0292"));
    auto arithmetic = first_error(R"(
import core
func main() -> Int {
    let a = [1, 2]
    var total = 0
    extent n of (a) {
        if let i = n.first() { total = i + 1 }
    }
    return total
}
)");
    CHECK(arithmetic.code == "E0295");
    REQUIRE(arithmetic.fixes.size() == 1);
    CHECK(arithmetic.fixes[0].replacement == ".value");
    CHECK(arithmetic.fixes[0].machine_applicable);
    CHECK(has_code(R"(
import core
func main() -> Int {
    let a = [1, 2]
    extent n of (a, a) {}
    return 0
}
)",
                   "E0292"));
    CHECK(has_code(R"(
import core
func main() -> Int {
    let a = [1, 2]
    extent n of (a) {
        extent n of (a) {}
    }
    return 0
}
)",
                   "E0292"));
    auto escaped = first_error(R"(
import core
func main() -> Int {
    let a = [1, 2]
    let f = { [a] () in
        extent n of (a) { return n.first() }
        return .none
    }
    return 0
}
)");
    CHECK(escaped.code == "E0294");
    CHECK(escaped.message.find("names the extent 'n' outside its block") != std::string::npos);
    CHECK(has_code(R"(
import core
func una<extent n: core.Equatable>(_ a: ReadSpan<Int, n>) {}
func main() -> Int { return 0 }
)",
                   "E0292"));
    CHECK(has_code(R"(
import core
protocol Sava { func lim<extent n>(_ a: ReadSpan<Int, n>) }
func main() -> Int { return 0 }
)",
                   "E0292") == false);
    auto forged = first_error(R"(
import core
func main() -> Int {
    let a = [1, 2]
    extent n of (a) {
        let forged = core.Index<n>(value: 5, seal_: ())
    }
    return 0
}
)");
    CHECK_FALSE(forged.code.empty());
}

TEST_CASE("indexing through an extent never traps under @no_trap", "[extents][no-trap]") {
    auto c = compile(R"(
import core
@no_trap func ankara_dot<extent n>(_ a: ReadSpan<Int, n>, _ b: ReadSpan<Int, n>) -> Int {
    var total = 0
    for i in a.extent.indices() { total = total &+ a[i] &* b[i] }
    return total
}
@no_trap func plain_dot(_ a: ReadSpan<Int>, _ b: ReadSpan<Int>) -> Int {
    var total = 0
    for i in 0..<a.count { total = total &+ a[i] &* b[i] }
    return total
}
func main() -> Int {
    let a = [1, 2]
    var total = 0
    extent n of (a) { total = ankara_dot(a, a) }
    return total + plain_dot(core.read_span(a), core.read_span(a))
}
)");
    size_t traps = 0;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.code == "E0852") {
            ++traps;
            CHECK(c->sources.position(diagnostic.span).line == 10);
        }
    }
    CHECK(traps == 2);
}

TEST_CASE("malformed extent blocks recover", "[extents][recovery]") {
    auto c = compile(R"(
import core
func main() -> Int {
    let a = [1, 2]
    extent n of () { }
    extent m of (a[0]) { }
    extent k(size: 3) { }
    return 0
}
)");
    auto codes = error_codes(*c);
    CHECK(std::count(codes.begin(), codes.end(), "E0101") == 3);
    bool operands = false, label = false;
    for (const auto& diagnostic : c->diagnostics.all()) {
        operands |= diagnostic.message == "an extent needs at least one operand";
        label |= diagnostic.message == "write 'extent n(count: c)' or 'extent n of (a, b)'";
    }
    CHECK(operands);
    CHECK(label);
}

TEST_CASE("extent blocks format canonically", "[extents][fmt]") {
    const std::string canonical =
        "import core\n"
        "func ohrid<extent m>(_ a: ReadSpan<Int, m>, _ b: WriteSpan<Int>) "
        "-> Int {\n"
        "    extent n of (a, inout b) {\n"
        "        for i in n.indices() {\n"
        "            b[i] = a[i]\n"
        "        }\n"
        "    }\n"
        "    extent k(count: 3) {\n"
        "    }\n"
        "    return b[0]\n"
        "}\n";
    const std::string paths = "func bitola(_ v: borrowing Pair) {\n"
                              "    extent n of (v.a, inout v.b) {\n"
                              "    }\n"
                              "}\n";
    auto path_formatted = format::format_source(
        "bitola.yugo",
        "func bitola(_ v: borrowing Pair) {\n    extent n of(v.a,inout v.b) { }\n}\n");
    INFO(path_formatted->diagnostics.render_text(path_formatted->sources));
    REQUIRE(path_formatted->ok());
    CHECK(path_formatted->text == paths);
    auto formatted = format::format_source("ohrid.yugo", canonical);
    INFO(formatted->diagnostics.render_text(formatted->sources));
    REQUIRE(formatted->ok());
    CHECK(formatted->text == canonical);
    auto squeezed = format::format_source(
        "ohrid.yugo",
        "import core\nfunc ohrid<extent m>(_ a: ReadSpan<Int,m>, _ b: WriteSpan<Int>) "
        "-> Int {\n    extent n of(a,inout b) {\n        for i in n.indices() { b[i] = "
        "a[i] }\n    }\n    extent k(count:3) { }\n    return b[0]\n}\n");
    REQUIRE(squeezed->ok());
    CHECK(squeezed->text == canonical);
}

TEST_CASE("extent diagnostics carry JSON codes and spans", "[extents][diagnostics]") {
    auto c = compile(R"(
import core
func vardar(_ a: ReadSpan<Int>, _ b: ReadSpan<Int>) -> Int {
    var total = 0
    extent n of (a) {
        for i in n.indices() { total = total &+ b[i] }
    }
    return total
}
func main() -> Int { return 0 }
)");
    auto json = c->diagnostics.render_json(c->sources);
    CHECK(json.starts_with("{\"schemaVersion\":1,\"diagnostics\":["));
    CHECK(json.find("\"code\":\"E0293\"") != std::string::npos);
    CHECK(json.find("cannot index") != std::string::npos);
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verified extents check their counts and keep their bounds through calls",
          "[extents][verification][solver]") {
    auto c = compile(R"(
import core

@verify func kotor_at<extent n>(_ lim: ReadSpan<Int, n>, _ izmir: core.Index<n>) -> Int
    ensures result == lim[izmir]
{
    return lim[izmir]
}

@verify func ohrid_lookup(_ lim: ReadSpan<Int>, _ izmir: Int) -> Optional<Int>
    ensures 0 <= izmir && izmir < lim.count ==> result == .some(lim[izmir])
    ensures izmir < 0 || izmir >= lim.count ==> result == .none
{
    extent n(count: lim.count) {
        let view = n.view(lim)
        if let i = n.index(izmir) { return .some(kotor_at(view, i)) }
        return .none
    }
}

@verify func plovdiv_loop(_ lim: ReadSpan<Int>, _ drina: ReadSpan<Int>) -> Int
    requires lim.count == drina.count
    ensures result == lim.count
{
    extent n of (lim, drina) {
        for i in n.indices() {
            proof { assert(lim[i] == lim[i.value]) }
            let _skadar = drina[i]
        }
        return n.count
    }
}

@verify func mostar_mismatch(_ lim: ReadSpan<Int>, _ drina: ReadSpan<Int>) -> Int {
    extent n of (lim, drina) { return drina.count }
}

@verify func mostar_negative(_ istanbul: Int) -> Int {
    extent n(count: istanbul) { return n.count }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.only = {"Main.ohrid_lookup", "Main.plovdiv_loop",       "core.Extent.first",
                    "core.Extent.last",  "core.Extent.index_after", "core.Extent.index_before"};
    const auto& proved = verify(*c, options);
    INFO(verification_json(proved, c->sources));
    CHECK(proved.ok());

    for (const auto* name : {"Main.mostar_mismatch", "Main.mostar_negative"}) {
        options.only = {name};
        const auto& failed = verify(*c, options);
        INFO(verification_json(failed, c->sources));
        REQUIRE(failed.functions.size() == 1);
        CHECK(failed.functions[0].status == VerificationStatus::Unproven);
    }
}
#endif

TEST_CASE("borrow checking off keeps the extent rules", "[extents]") {
    auto c = compile(R"(
import core
func vardar(_ a: ReadSpan<Int>, _ b: ReadSpan<Int>) -> Int {
    var total = 0
    extent n of (a) {
        for i in n.indices() { total = total &+ b[i] }
    }
    return total
}
func main() -> Int { return 0 }
)",
                     false);
    auto codes = error_codes(*c);
    CHECK(std::find(codes.begin(), codes.end(), "E0293") != codes.end());
}

TEST_CASE("an interpreter in-range index out of bounds is a compiler error", "[extents][mir]") {
    auto c = compile(R"(
import core
func main() -> Int {
    let a = [1, 2, 3]
    let view = core.read_span(a)
    var k = 2
    k = k + 5
    return view[k]
}
)");
    REQUIRE(c->ok());
    bool marked = false;
    for (auto& function : c->module.functions) {
        if (function.name.find("main") == std::string::npos) {
            continue;
        }
        for (auto& block : function.blocks) {
            for (auto& instruction : block.instructions) {
                for (auto& projection : instruction.place.projections) {
                    if (projection.kind == mir::ProjectionKind::SpanIndex) {
                        projection.in_range = true;
                        marked = true;
                    }
                }
            }
        }
    }
    REQUIRE(marked);
    auto result = mir::interpret(c->module, {}, 50000000);
    CHECK_FALSE(result.ok());
    CHECK(result.error.find("internal: an index proven in range is out of bounds") !=
          std::string::npos);
}

TEST_CASE("MIR dumps mark indices in range by construction", "[extents][mir]") {
    auto c = compile(R"(
import core
func main() -> Int {
    let a = [1, 2, 67]
    var total = 0
    extent n of (a) {
        if let last = n.last() { total = a[last] }
    }
    return total
}
)");
    REQUIRE(c->ok());
    auto text = mir::dump(c->module);
    CHECK(text.find(" in range]") != std::string::npos);
}

TEST_CASE("only index projections are in range by construction", "[extents][mir]") {
    auto c = compile(R"(
import core
struct Mostar { var bridge: Int }
func main() -> Int {
    var m = Mostar(bridge: 67)
    m.bridge = 66
    return m.bridge + 1
}
)");
    REQUIRE(c->ok());
    bool marked = false;
    for (auto& function : c->module.functions) {
        for (auto& block : function.blocks) {
            for (auto& instruction : block.instructions) {
                for (auto& projection : instruction.place.projections) {
                    if (projection.kind == mir::ProjectionKind::Field && !marked) {
                        projection.in_range = true;
                        marked = true;
                    }
                }
            }
        }
    }
    REQUIRE(marked);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    bool reported = false;
    for (const auto& diagnostic : diagnostics.all()) {
        reported |= diagnostic.code == "E0901" &&
                    diagnostic.message.find("in range by construction") != std::string::npos;
    }
    CHECK(reported);
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("indexing with an extent's index needs no bounds check", "[extents][codegen]") {
    auto c = compile(R"(
import core
@inline(.never) func ohrid_branded(_ a: ReadSpan<Int>, _ b: WriteSpan<Int>) {
    extent n of (a, inout b) {
        for i in n.indices() { b[i] = a[i] &* 2 }
    }
}
@inline(.never) func ohrid_plain(_ a: ReadSpan<Int>, _ b: WriteSpan<Int>) {
    for i in 0..<a.count { b[i] = a[i] &* 2 }
}
noncopyable scoped struct OhridPair {
    let a: ReadSpan<Int>
    let b: WriteSpan<Int>
}
@inline(.never) func ohrid_paths(_ p: borrowing OhridPair) {
    extent n of (p.a, inout p.b) {
        for i in n.indices() { p.b[i] = p.a[i] &* 2 }
    }
}
@inline(.never) func ohrid_generic<extent n>(_ a: ReadSpan<Int, n>, _ idx: ReadSpan<core.Index<n>>,
                                             _ out: WriteSpan<Int, n>) {
    for k in 0..<idx.count {
        let j = idx[k]
        out[j] = a[j]
    }
}
@inline(.never) func ohrid_loop(_ a: ReadSpan<Int>) -> Int {
    var total = 0
    for x in a { total = total &+ x }
    return total
}
func main() -> Int {
    var a = core.buffer<Int>(capacity: 4)
    var b = core.buffer<Int>(capacity: 4)
    for i in 0..<4 { a.append(i); b.append(0) }
    ohrid_branded(a.span(), b.mutable_span())
    ohrid_plain(a.span(), b.mutable_span())
    ohrid_paths(OhridPair(a: a.span(), b: b.mutable_span()))
    var positions = core.buffer<Int>(capacity: 1)
    positions.append(0)
    extent n of (a, inout b) {
        var indices = core.buffer<core.Index<n>>(capacity: 4)
        for i in n.indices() { indices.append(i) }
        ohrid_generic(a, indices.span(), consume b)
    }
    return ohrid_loop(a.span())
}
)",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        INFO("O" << optimization);
        auto ir = concurrency_test::llvm_ir(*c, optimization);
        CHECK(bounds_traps(ir, "ohrid_branded") == 0);
        CHECK(bounds_traps(ir, "ohrid_paths") == 0);
        CHECK(bounds_traps(ir, "ohrid_generic") == (optimization == 0 ? 1u : 0u));
        CHECK(bounds_traps(ir, "ohrid_loop") == 0);
        if (optimization == 0) {
            CHECK(bounds_traps(ir, "ohrid_plain") == 2);
        }
    }
}
#endif
