#include "concurrency_support.h"
#include <regex>
#include <sstream>
#include <tuple>

using namespace yugo;

TEST_CASE("wide record collections keep values through insertion rebuild and removal",
          "[native][optimization][wide-record]") {
    std::ostringstream edirne_source;
    edirne_source << "import core\nstruct Edirne: core.Equatable, core.Hashable {\n";
    for (unsigned sarajevo_index = 0; sarajevo_index < 67; ++sarajevo_index) {
        edirne_source << "let sarajevo" << sarajevo_index << ": Int\n";
    }
    edirne_source << "}\nfunc mostar(_ mostar_seed: Int) -> Edirne { return Edirne(";
    for (unsigned sarajevo_index = 0; sarajevo_index < 67; ++sarajevo_index) {
        edirne_source << (sarajevo_index ? ", " : "") << "sarajevo" << sarajevo_index
                      << ": mostar_seed + " << sarajevo_index;
    }
    edirne_source << R"() }
func main() -> Int {
    var ankara = core.hash_set<Edirne>(capacity: 4)
    for izmir in 0..<12 { assert(ankara.insert(mostar(izmir))) }
    for izmir in 0..<12 {
        assert(ankara.contains(mostar(izmir)))
        assert(!ankara.insert(mostar(izmir)))
    }
    assert(ankara.count() == 12)
    for izmir in 0..<12 {
        if let bosna = ankara.remove(mostar(izmir)) {
            assert(bosna.sarajevo0 == izmir && bosna.sarajevo66 == izmir + 66)
        } else { return 1 }
    }
    assert(ankara.count() == 0)
    var ohrid = core.deque<Edirne>(capacity: 2)
    ohrid.push_back(mostar(67))
    ohrid.push_front(mostar(60))
    if let bosna = ohrid.pop_front() { assert(bosna.sarajevo0 == 60) } else { return 2 }
    if let bosna = ohrid.pop_back() { assert(bosna.sarajevo66 == 133) } else { return 3 }
    return 67
})";
    concurrency_test::execute(edirne_source.str());
#ifdef YUGO_HAS_LLVM
    auto edirne_compilation = concurrency_test::compile(edirne_source.str());
    REQUIRE(edirne_compilation->ok());
    auto edirne_ir = concurrency_test::llvm_ir(*edirne_compilation, 0);
    CHECK(edirne_ir.find("load %\"(Main.Edirne, ())\"") == std::string::npos);
    CHECK(edirne_ir.find("@llvm.memmove") != std::string::npos);
#endif
}

TEST_CASE("wide raw reads and writes preserve unaligned data and retained owners",
          "[native][optimization][wide-record][raw]") {
    const std::string edirne_source = R"(
unsafe module
import core
import raw
struct Mostar { let id: Int; deinit { print(self.id) } }
struct Edirne { let mostar_owner: Shared<Mostar>; let sarajevo_words: [Int; 9] }
func main() -> Int {
    var sarajevo = Edirne(mostar_owner: core.shared(Mostar(id: 67)), sarajevo_words: [60, 7, -1, 3, 4, 5, 6, 8, 9])
    {
        let bosna = raw.read_copy<Edirne>(raw.as_const<Edirne>(&sarajevo))
        assert(bosna.mostar_owner.pointee.id == 67 && bosna.sarajevo_words[2] == -1)
    }
    assert(sarajevo.mostar_owner.pointee.id == 67)
    var ankara = raw.uninit<Edirne>()
    let ankara_slot = raw.uninit_pointer<Edirne>(&ankara)
    raw.initialize<Edirne>(ankara_slot, to: consume sarajevo)
    let mostar_moved = raw.take<Edirne>(ankara_slot)
    assert(mostar_moved.sarajevo_words[0] + mostar_moved.sarajevo_words[1] == 67)
    var izmir = raw.zero_value<[u8; 80]>()
    let izmir_unaligned = raw.cast<u8, [Int; 9]>(raw.offset<u8>(&izmir[0], by: 1))
    raw.write_unaligned<[Int; 9]>(izmir_unaligned, value: [60, 7, -1, 3, 4, 5, 6, 8, 9])
    let ohrid = raw.read_unaligned<[Int; 9]>(raw.as_const<[Int; 9]>(izmir_unaligned))
    assert(ohrid[0] + ohrid[1] == 67 && ohrid[2] == -1 && ohrid[8] == 9)
    var anatolia = [60, 7, -1, 3, 4, 5, 6, 8, 9, 0]
    let skopje_source = raw.cast<Int, [Int; 9]>(&anatolia[0])
    let belgrade_destination = raw.cast<Int, [Int; 9]>(&anatolia[1])
    raw.initialize<[Int; 9]>(belgrade_destination, to: raw.take<[Int; 9]>(skopje_source))
    assert(anatolia[1] == 60 && anatolia[3] == -1 && anatolia[9] == 9)
    return 67
})";
    concurrency_test::execute(edirne_source, {67, "67\n"});
}

TEST_CASE("wide constant aggregates keep bits and mixed construction keeps evaluation order",
          "[native][optimization][compile-speed]") {
    std::ostringstream source;
    source << "struct Edirne {\n";
    for (unsigned i = 0; i < 67; ++i) {
        source << "let sarajevo" << i << ": Int\n";
    }
    source << R"(}
var mostar_order: Int = 0
func mostar(_ n: Int) -> Int {
    unsafe { mostar_order = mostar_order * 10 + n }
    return n
}
func main() -> Int {
    let edirne = Edirne()";
    for (unsigned i = 0; i < 67; ++i) {
        source << (i ? ", " : "") << "sarajevo" << i << ": " << i;
    }
    source << R"()
    let bosphorus = [60, 7, -1, 3, 4, 5, 6, 8, 9]
    let ankara = [mostar(1), 0, mostar(2), 0, 0, 0, 0, 0, mostar(3)]
    if edirne.sarajevo66 != 66 || bosphorus[2] != -1 { return 1 }
    unsafe { if mostar_order != 123 { return 2 } }
    if ankara[0] + ankara[2] + ankara[8] != 6 { return 3 }
    return bosphorus[0] + bosphorus[1]
})";
    concurrency_test::execute(source.str());
#ifdef YUGO_HAS_LLVM
    auto compilation = concurrency_test::compile(source.str());
    REQUIRE(compilation->ok());
    auto ir = concurrency_test::llvm_ir(*compilation, 0);
    CHECK(ir.find("@yugo.constant") != std::string::npos);
    CHECK(ir.find("@llvm.memcpy") != std::string::npos);
#endif
}

TEST_CASE("deep single use chains preserve constant and variable inputs",
          "[native][optimization][compile-speed]") {
    std::ostringstream source;
    for (unsigned i = 0; i < 67; ++i) {
        source << "func bosna" << i << "(_ n: Int) -> Int { return ";
        if (i == 66) {
            source << "n + 1";
        } else {
            source << "bosna" << i + 1 << "(n + 1)";
        }
        source << " }\n";
    }
    source << R"(
@inline(.never) func sarajevo(_ n: Int) -> Int { return bosna0(n) }
func main() -> Int {
    var edirne = 0
    for i in 0..<7 { edirne += sarajevo(i) }
    if edirne != 490 { return 1 }
    return sarajevo(0)
})";
    concurrency_test::execute(source.str());
}

TEST_CASE("aggregate phis keep every value", "[native][optimization]") {
    concurrency_test::execute(R"(
struct Han { let a: Int; let b: u8; let c: [u16; 3] }
struct Wide { let a: Int; let b: Int; let c: Int; let d: Int; let e: Int; let f: Int; let g: Int; let h: Int; let i: Int }
enum Kervan { case none; case one(Int); case pair(Int, u8); case han(Han) }
func edirne(_ n: Int) -> Optional<(Int, u8)> {
    if n % 3 == 0 { return .none }
    if n % 3 == 1 { return .some((n * 2, 7)) }
    return .some((n + 60, u8(truncating: n)))
}
@inline(.never)
func bursa(_ n: Int) -> Optional<(Int, u8)> { return edirne(n + 1) }
func konya(_ n: Int) -> Kervan {
    switch n % 5 {
    case 0: return .none
    case 1: return .one(n)
    case 2: return .pair(n, 6)
    case 3: return .han(Han(a: n, b: 7, c: [6, 7, u16(truncating: n)]))
    default: return .one(-n)
    }
}
func sivas(_ n: Int) -> Wide {
    if n % 2 == 0 { return Wide(a: n, b: 1, c: 2, d: 3, e: 4, f: 5, g: 6, h: 7, i: 8) }
    return Wide(a: -n, b: 8, c: 7, d: 6, e: 5, f: 4, g: 3, h: 2, i: 1)
}
func value(_ k: Kervan) -> Int {
    switch k {
    case .none: return 1
    case .one(let x): return x
    case .pair(let x, let y): return x * Int(y)
    case .han(let h): return h.a + Int(h.b) + Int(h.c[0]) + Int(h.c[2])
    }
}
func main() -> Int {
    var total = 0
    var best: Optional<(Int, u8)> = .none
    for n in 0..<40 {
        let found = if n % 2 == 0 { edirne(n) } else { bursa(n) }
        if let pair = found {
            total += pair.0 * Int(pair.1)
            if n % 7 == 0 { best = found }
        }
        total += value(konya(n))
        let w = sivas(n)
        total += w.a + w.i
    }
    if let pair = best { total += pair.0 + Int(pair.1) }
    if total != 29743 { return total % 100 }
    return 67
}
)");
}

TEST_CASE("fused adapter loops behave as next() loops", "[native][optimization][iteration]") {
    concurrency_test::execute(R"(
import core
var trace: Int = 0
func note(_ event: Int) { unsafe { trace = (trace &* 31) &+ event } }
struct Mostar {
    let id: Int
    deinit { note(1000 + self.id) }
}
// A user iterator base: next() is all a fused loop may call.
struct Bitola: core.Iterator {
    typealias Element = Int
    var at: Int
    let end: Int
    let guard_: Mostar
    mutating func next() -> Optional<Int> {
        if self.at == self.end { return .none }
        self.at += 1
        note(self.at)
        return .some(self.at)
    }
}
func triple(_ x: Int) -> Int { note(x); return x &* 3 &+ 1 }
func keep(_ y: borrowing Int) -> Bool { note(y); return y % 7 != 0 }
func mix(_ z: Int) -> Int { note(z); return z ^ 67 }
func chain(_ values: borrowing core.Buffer<Int>) -> core.Map<core.Filter<core.Map<core.CopiedIterator<core.Buffer<Int>>, Int, (Int) -> Int>, (borrowing Int) -> Bool>, Int, (Int) -> Int> from values {
    let tripled = core.map_iterator(core.copy_iterator(values), triple)
    let kept = core.filter_iterator(consume tripled, keep)
    return core.map_iterator(consume kept, mix)
}
func fused_sum(_ values: borrowing core.Buffer<Int>, _ stop: Int) -> Int {
    var total = 0
    for z in chain(values) {
        if z == stop { break }
        if z % 2 == 0 { continue }
        total += z
    }
    return total
}
func manual_sum(_ values: borrowing core.Buffer<Int>, _ stop: Int) -> Int {
    var total = 0
    var walk = chain(values)
    while let z = walk.next() {
        if z == stop { break }
        if z % 2 == 0 { continue }
        total += z
    }
    return total
}
func first_over(_ values: borrowing core.Buffer<Int>, _ limit: Int, _ fused: Bool) -> Int {
    if fused {
        for z in chain(values) {
            if z > limit { return z }
        }
    } else {
        var walk = chain(values)
        while let z = walk.next() {
            if z > limit { return z }
        }
    }
    return -1
}
func checked(_ values: borrowing core.Buffer<Int>, _ fused: Bool) -> Result<Int, Int> {
    var total = 0
    if fused {
        for z in chain(values) {
            let half: Result<Int, Int> = if z % 5 == 0 { .err(z) } else { .ok(z / 2) }
            total += half?
        }
    } else {
        var walk = chain(values)
        while let z = walk.next() {
            let half: Result<Int, Int> = if z % 5 == 0 { .err(z) } else { .ok(z / 2) }
            total += half?
        }
    }
    return .ok(total)
}
func user_base(_ fused: Bool) -> Int {
    let a = Mostar(id: 1)
    let b = Mostar(id: 2)
    let base = Bitola(at: 0, end: 9, guard_: Mostar(id: 3))
    let mapped = core.map_iterator(consume base, { [consume a] (x: Int) -> Int in note(a.id); return x * x })
    let odd = core.filter_iterator(consume mapped, { [consume b] (y: borrowing Int) -> Bool in note(b.id); return y % 2 == 1 })
    var total = 0
    if fused {
        outer: for y in consume odd {
            for k in 0..<3 {
                if y > 40 { break outer }
                total += y + k
            }
        }
    } else {
        var walk = consume odd
        outer: while true {
            guard let y = walk.next() else { break }
            for k in 0..<3 {
                if y > 40 { break outer }
                total += y + k
            }
        }
    }
    return total
}
func generic_source<I: core.Iterator>(_ source: I) -> Int where I.Element == Int {
    var total = 0
    for x in core.map_iterator(consume source, { [] (x: Int) -> Int in x + 1 }) { total += x }
    return total
}
// The result and the trace of one scenario, fused or walked by next().
func scenario(_ which: Int, _ fused: Bool) -> (Int, Int) {
    unsafe { trace = 0 }
    var values = core.buffer<Int>(capacity: 40)
    for i in 0..<40 { values.append(i * 7 % 23) }
    var result = 0
    switch which {
    case 0: result = if fused { fused_sum(values, -1) } else { manual_sum(values, -1) }
    case 1: result = if fused { fused_sum(values, 64) } else { manual_sum(values, 64) }
    case 2: result = first_over(values, 40, fused)
    case 3:
        switch checked(values, fused) {
        case .ok(let total): result = total
        case .err(let bad): result = -bad
        }
    default: result = user_base(fused)
    }
    unsafe { return (result, trace) }
}
func main() -> Int {
    for which in 0..<5 {
        let (fused, fused_trace) = scenario(which, true)
        let (walked, walked_trace) = scenario(which, false)
        if fused != walked { return 1 + which * 2 }
        if fused_trace != walked_trace { return 2 + which * 2 }
    }
    unsafe { trace = 0 }
    if generic_source(Bitola(at: 0, end: 4, guard_: Mostar(id: 4))) != 14 { return 20 }
    return 67
}
)");
}

TEST_CASE("stepped adapter loops behave as next() loops", "[native][optimization][iteration]") {
    concurrency_test::execute(R"(
import core
var trace: Int = 0
func note(_ event: Int) { unsafe { trace = (trace &* 31) &+ event } }
struct Mostar {
    let id: Int
    deinit { note(1000 + self.id) }
}
// A user adapter with its own step: halves even elements and skips odd ones.
struct Pirot<I: ?Owned & core.Iterator>: core.Iterator where I.Element == Int {
    typealias Element = Int
    var source: I
    let guard_: Mostar
    mutating func next() -> Optional<Int> {
        while let x = self.source.next() {
            note(x)
            if x % 2 == 0 { return .some(x / 2) }
        }
        return .none
    }
    mutating func step() -> Optional<Optional<Int>> {
        switch self.source.step() {
        case .none: return .none
        case .some(.none): return .some(.none)
        case .some(.some(let x)):
            note(x)
            if x % 2 == 0 { return .some(.some(x / 2)) }
            return .some(.none)
        }
    }
}
// A user iterator with Iterator's default step.
struct Bitola: core.Iterator {
    typealias Element = Int
    var at: Int
    let end: Int
    let guard_: Mostar
    mutating func next() -> Optional<Int> {
        if self.at == self.end { return .none }
        self.at += 1
        note(self.at)
        return .some(self.at * 5 % 13)
    }
}
func numbers() -> yields Int {
    for i in 0..<12 {
        note(500 + i)
        yield i * 5 % 13
    }
}
func stepped<I: ?Owned & core.Iterator>(_ items: I, _ stop: Int) -> Int where I.Element == Int {
    var total = 0
    for x in consume items {
        if x == stop { break }
        if x % 3 == 0 { continue }
        total = total &* 7 &+ x
    }
    return total
}
func walked<I: ?Owned & core.Iterator>(_ items: I, _ stop: Int) -> Int where I.Element == Int {
    var total = 0
    var walk = consume items
    while let x = walk.next() {
        if x == stop { break }
        if x % 3 == 0 { continue }
        total = total &* 7 &+ x
    }
    return total
}
func keep(_ pair: borrowing ((Int, Int), Int)) -> Bool { note(pair.1); return pair.1 % 4 != 1 }
func mix(_ pair: ((Int, Int), Int)) -> Int { note(pair.0.0); return pair.0.0 * 3 + pair.0.1 - pair.1 }
// The result and the trace of one scenario, stepped or walked by next().
func scenario(_ which: Int, _ stop: Int, _ by_step: Bool) -> (Int, Int) {
    unsafe { trace = 0 }
    var values = core.buffer<Int>(capacity: 30)
    var others = core.buffer<Int>(capacity: 25)
    for i in 0..<30 { values.append(i * 7 % 23) }
    for i in 0..<25 { others.append(i * 11 % 17) }
    var result = 0
    switch which {
    case 0:
        let pairs = core.zip(core.enumerate(core.filter_iterator(core.copy_iterator(values),
            { [] (x: borrowing Int) -> Bool in note(x); return x % 5 != 0 })), core.copy_iterator(others))
        let kept = core.filter_iterator(consume pairs, keep)
        let mixed = core.map_iterator(consume kept, mix)
        result = if by_step { stepped(consume mixed, stop) } else { walked(consume mixed, stop) }
    case 1:
        let halves = Pirot(source: core.copy_iterator(values), guard_: Mostar(id: 1))
        let shifted = core.map_iterator(consume halves, { [] (x: Int) -> Int in note(x); return x + 1 })
        result = if by_step { stepped(consume shifted, stop) } else { walked(consume shifted, stop) }
    case 2:
        let base = Bitola(at: 0, end: 20, guard_: Mostar(id: 2))
        let odd = core.filter_iterator(consume base, { [] (x: borrowing Int) -> Bool in x % 2 == 1 })
        result = if by_step { stepped(consume odd, stop) } else { walked(consume odd, stop) }
    case 3:
        let middle = core.skip_iterator(core.take_iterator(core.copy_iterator(values), 25), 3)
        let short = core.take_while_iterator(consume middle,
            { [] (x: borrowing Int) -> Bool in note(x); return x != 22 })
        result = if by_step { stepped(consume short, stop) } else { walked(consume short, stop) }
    default:
        let counted = core.enumerate(Pirot(source: numbers(), guard_: Mostar(id: 3)))
        let sums = core.map_iterator(consume counted, { [] (pair: (Int, Int)) -> Int in pair.0 + pair.1 })
        result = if by_step { stepped(consume sums, stop) } else { walked(consume sums, stop) }
    }
    unsafe { return (result, trace) }
}
func main() -> Int {
    for which in 0..<5 {
        for stop in [-1, 7, 10] {
            let (by_step, step_trace) = scenario(which, stop, true)
            let (by_next, next_trace) = scenario(which, stop, false)
            if by_step != by_next { return 1 + which * 2 }
            if step_trace != next_trace { return 2 + which * 2 }
        }
    }
    return 67
}
)");
}

TEST_CASE("any Iterator values take Iterator's default step", "[native][iteration]") {
    concurrency_test::execute(R"(
import core
struct Bitola: core.Iterator {
    typealias Element = Int
    var at: Int
    mutating func next() -> Optional<Int> {
        if self.at == 4 { return .none }
        self.at += 1
        return .some(self.at * 10)
    }
}
func total(_ items: inout Unique<any core.Iterator<Element = Int>>) -> Int {
    var sum = 0
    while true {
        switch items.pointee.step() {
        case .none: return sum
        case .some(.none): continue
        case .some(.some(let x)): sum += x
        }
    }
}
func main() -> Int {
    var it = Unique<any core.Iterator<Element = Int>>(core.unique(Bitola(at: 0)))
    return total(&it) - 33
}
)");
}

TEST_CASE("buffer loops retain the first failing span access",
          "[native][optimization][buffer-loop]") {
    concurrency_test::traps(R"(
import core
@inline(.never)
func skopje(_ sarajevo: borrowing core.Buffer<f64>, _ izmir: inout core.Buffer<f64>, _ n: Int) {
    for i in 0..<n { izmir[i] += sarajevo[i] * 2.0 }
}
func main() -> Int {
    let sarajevo = core.buffer_zeroed<f64>(count: 68)
    var izmir = core.buffer_zeroed<f64>(count: 67)
    skopje(sarajevo, &izmir, 68)
    return 0
}
)",
                            "span index out of bounds");
}

#ifdef YUGO_HAS_LLVM
namespace {
std::string function_body(const std::string& ir, std::string_view name) {
    std::istringstream lines(ir);
    std::string line, body;
    bool inside = false;
    while (std::getline(lines, line)) {
        if (!inside && line.starts_with("define") &&
            line.find("@yugo_Main_" + std::string(name) + "_") != std::string::npos) {
            inside = true;
        } else if (inside && line == "}") {
            break;
        } else if (inside) {
            body += line + "\n";
        }
    }
    return body;
}
} // namespace
TEST_CASE("flat buffer indices keep a checked vector loop", "[native][optimization][buffer-loop]") {
    const std::string izmir_source = R"(
import core
@inline(.never)
func izmir(_ n: Int, _ m: Int) -> Int {
    var edirne = core.buffer<f64>(capacity: n * n)
    var skopje = core.buffer<f64>(capacity: n * n)
    var kotor = core.buffer_zeroed<f64>(count: n * n)
    for i in 0..<(n * n) {
        edirne.append(f64(i % n + 1))
        skopje.append(f64(i % n))
    }
    for i in 0..<n {
        for k in 0..<n {
            let mostar = edirne[i * n + k]
            for j in 0..<m {
                kotor[i * n + j] += mostar * skopje[k * n + j]
            }
        }
    }
    var sarajevo = 0
    for i in 0..<(n * n) { sarajevo += Int(kotor[i]) }
    return sarajevo
}
func main() -> Int {
    for n in [0, 1, 2, 3, 4, 5, 8, 13] {
        assert(izmir(n, 0) == 0)
        assert(izmir(n, n) == n * (n * (n + 1) / 2) * (n * (n - 1) / 2))
    }
    return 67
}
)";
    auto izmir = concurrency_test::compile(izmir_source, true, Profile::Release);
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    auto sarajevo_ir = concurrency_test::llvm_ir(*izmir, 2);
    auto skopje_body = function_body(sarajevo_ir, "izmir");
    CHECK(skopje_body.find("fmul <") != std::string::npos);
    for (unsigned kotor_level : {0u, 2u}) {
        CHECK(concurrency_test::native(*izmir, kotor_level).exit_code == 67);
    }
}

TEST_CASE("a conditional write index stays behind a counted scan",
          "[native][optimization][cursor-bounds]") {
    auto sarajevo = concurrency_test::compile(R"(
import core
@inline(.never)
func drina(_ reka: WriteSpan<Int>) -> Int {
    // Keep the first element as a sentinel and compact the rest.
    var most = 1
    for i in 1..<reka.count {
        let cena = reka[i]
        reka[most] = cena
        most += if cena > 0 { 1 } else { 0 }
    }
    return most - 1
}
func main() -> Int {
    var sava = core.buffer_zeroed<Int>(count: 69)
    for n in 0...67 {
        for korak in [1, 3, 68] {
            sava[0] = -67
            sava[n + 1] = 67
            for i in 0..<n { sava[i + 1] = if i % korak == 0 { i + 1 } else { 0 } }
            let tok = sava.mutable_span()
            let broj = drina(inout tok[0..<(n + 1)])
            if broj != (n + korak - 1) / korak { return 1 }
            if sava[0] != -67 || sava[n + 1] != 67 { return 2 }
            for i in 0..<broj {
                if sava[i + 1] != i * korak + 1 { return 3 }
            }
        }
    }
    return 67
}
)",
                                              true, Profile::Release);
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    auto mostar = function_body(concurrency_test::llvm_ir(*sarajevo, 2), "drina");
    REQUIRE_FALSE(mostar.empty());
    CHECK(mostar.find("_yugo_rt_trap") == std::string::npos);
    for (unsigned kotor : {0u, 2u}) {
        CHECK(concurrency_test::native(*sarajevo, kotor).exit_code == 67);
    }
}

TEST_CASE("writes that can overtake the scan or the destination still trap",
          "[native][optimization][cursor-bounds]") {
    // Start ahead, take larger steps, scan past the end or enter with an empty span.
    for (auto [pocetak, korak, dodatak, duzina] :
         {std::tuple{1, 1, 0, 66}, std::tuple{0, 2, 0, 66}, std::tuple{0, 1, 1, 66},
          std::tuple{0, 1, 0, 0}}) {
        CAPTURE(pocetak, korak, dodatak, duzina);
        std::ostringstream izmir;
        izmir << R"(
import core
@inline(.never)
func vardar(_ reka: WriteSpan<Int>) {
    var most = )"
              << pocetak << R"(
    var i = 0
    while true {
        reka[most] = i
        most += if i != 67 { )"
              << korak << R"( } else { 0 }
        i += 1
        if i == reka.count + )"
              << dodatak << R"( { break }
    }
}
func main() -> Int {
    var ohrid = [67; 67]
    for n in [67, )"
              << duzina << R"(] {
        let tok = core.write_span(&ohrid)
        vardar(inout tok[0..<n])
    }
    return ohrid[0]
}
)";
        auto edirne = concurrency_test::compile(izmir.str(), true, Profile::Release);
        INFO(edirne->diagnostics.render_text(edirne->sources));
        REQUIRE(edirne->ok());
        for (unsigned kotor : {0u, 2u}) {
            auto bosna = concurrency_test::native(*edirne, kotor);
            CHECK(bosna.exit_code != 0);
            CHECK(bosna.err.find("span index out of bounds") != std::string::npos);
        }
    }
}

TEST_CASE("large radix buckets retain signed order and subspan boundaries",
          "[native][optimization][integer-sort]") {
    auto edirne = concurrency_test::compile(R"(
import core
func main() -> Int {
    let n = 524288
    let korak = (i64(1) << 44) + 65537
    var marica = core.buffer<i64>(capacity: n + 2)
    marica.append(67)
    // Multiplication by an odd number permutes the indices modulo n.
    for i in 0..<n { marica.append(i64((i * 67) % n - n / 2) * korak) }
    marica.append(-67)
    let tok = marica.mutable_span()
    core.sort_integers(inout tok[1..<(n + 1)])
    if marica[0] != 67 || marica[n + 1] != -67 { return 1 }
    for i in 0..<n {
        if marica[i + 1] != i64(i - n / 2) * korak { return 2 }
    }
    return 67
}
)",
                                            true, Profile::Release);
    INFO(edirne->diagnostics.render_text(edirne->sources));
    REQUIRE(edirne->ok());
    for (unsigned skopje : {0u, 2u}) {
        CHECK(concurrency_test::native(*edirne, skopje).exit_code == 67);
    }
}

TEST_CASE("paired scans preserve resets, wrapping and the odd tail",
          "[native][optimization][affine-updates]") {
    const std::string mostar_source = R"(
import core
@inline(.never)
func mostar(_ neretva: ReadSpan<u8>) -> Int {
    var zbir = 0
    var broj = 0
    for i in 0..<neretva.count {
        let bajt = neretva[i]
        if bajt == 124 {
            zbir += broj
            broj = 0
        } else {
            broj = broj * 17 + (Int(bajt) - 48)
        }
    }
    return zbir + broj
}
func main() -> Int {
    let travnik = core.string_bytes("|1||23|456|012345678901234567890|67|||/8")
    var zbir = 0
    var broj = 0
    for i in 0...travnik.count {
        if mostar(travnik[0..<i]) != zbir + broj { return 1 }
        if i < travnik.count {
            if travnik[i] == 124 {
                zbir += broj
                broj = 0
            } else {
                broj = broj * 17 + (Int(travnik[i]) - 48)
            }
        }
    }
    return 67
}
)";
    auto sarajevo = concurrency_test::compile(mostar_source, true, Profile::Release);
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    auto izmir = function_body(concurrency_test::llvm_ir(*sarajevo, 2), "mostar");
    if (sarajevo->module.target.architecture == Architecture::Arm64) {
        CHECK(izmir.find("paired.update") != std::string::npos);
    }
    for (unsigned kotor : {0u, 2u}) {
        CHECK(concurrency_test::native(*sarajevo, kotor).exit_code == 67);
    }
    auto ankara = concurrency_test::compile(mostar_source, true, Profile::Debug);
    REQUIRE(ankara->ok());
    CHECK(concurrency_test::llvm_ir(*ankara, 2).find("paired.update") == std::string::npos);
    const auto drina = concurrency_test::native(*ankara, 2);
    CHECK(drina.exit_code != 0);
    CHECK(drina.err.find("overflow") != std::string::npos);
}

TEST_CASE("inlined iterator chains keep no aggregate phi", "[native][codegen][optimization]") {
    auto c = concurrency_test::compile(R"(
import core
@inline(.never)
func ohrid_pipeline(_ values: ReadSpan<u64>, _ salt: u64) -> u64 {
    let tripled = core.map_iterator(core.copy_span_iterator(values), { [] (x: u64) -> u64 in x &* 3 &+ 1 })
    let kept = core.filter_iterator(consume tripled, { [] (y: borrowing u64) -> Bool in y % 7 != 0 })
    let mixed = core.map_iterator(consume kept, { [salt] (z: u64) -> u64 in z ^ salt })
    var total: u64 = 0
    for z in consume mixed { total = total &+ z }
    return total
}
func main() -> Int {
    var values = core.buffer<u64>(capacity: 67)
    for i in 0..<67 { values.append(u64(i)) }
    return Int(ohrid_pipeline(values.span(), 0) % 67) + 10
}
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(emitted.success);
    auto body = function_body(emitted.bytes, "ohrid_pipeline");
    INFO(body);
    REQUIRE_FALSE(body.empty());
    CHECK(body.find("= phi {") == std::string::npos);
    CHECK(body.find("urem i64") != std::string::npos);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}
TEST_CASE("fused adapter chains vectorize as one loop", "[native][codegen][optimization]") {
    // 32-bit lanes make vectorization profitable for both baseline SSE2 and NEON.
    // map, filter and map over a copied span fuse into one counted loop with the filter as a
    // select, which the loop vectorizer takes; next() chains leave a loop nested in another.
    auto c = concurrency_test::compile(R"(
import core
@inline(.never)
func ohrid_sum(_ values: ReadSpan<u32>, _ salt: u32) -> u32 {
    let tripled = core.map_iterator(core.copy_span_iterator(values), { [] (x: u32) -> u32 in x &* 3 &+ 1 })
    let kept = core.filter_iterator(consume tripled, { [] (y: borrowing u32) -> Bool in y & 4 == 0 })
    let mixed = core.map_iterator(consume kept, { [salt] (z: u32) -> u32 in z ^ salt })
    var total: u32 = 0
    for z in consume mixed { total = total &+ z }
    return total
}
func main() -> Int {
    var values = core.buffer<u32>(capacity: 67)
    for i in 0..<67 { values.append(u32(i)) }
    return Int(ohrid_sum(values.span(), 0) % 67) + 34
}
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(emitted.success);
    auto body = function_body(emitted.bytes, "ohrid_sum");
    INFO(body);
    REQUIRE_FALSE(body.empty());
    CHECK(body.find("vector.body:") != std::string::npos);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}
TEST_CASE("generic consumers of adapter chains form one loop", "[native][codegen][optimization]") {
    auto c = concurrency_test::compile(R"(
import core
@inline(.never)
func ohrid_total<I: ?Owned & core.Iterator>(_ items: I) -> u32 where I.Element == u32 {
    var total: u32 = 0
    for z in consume items { total = total &+ z }
    return total
}
func ohrid_sum(_ values: ReadSpan<u32>, _ salt: u32) -> u32 {
    let tripled = core.map_iterator(core.copy_span_iterator(values), { [] (x: u32) -> u32 in x &* 3 &+ 1 })
    let kept = core.filter_iterator(consume tripled, { [] (y: borrowing u32) -> Bool in y & 4 == 0 })
    let mixed = core.map_iterator(consume kept, { [salt] (z: u32) -> u32 in z ^ salt })
    return ohrid_total(consume mixed)
}
func main() -> Int {
    var values = core.buffer<u32>(capacity: 67)
    for i in 0..<67 { values.append(u32(i)) }
    return Int(ohrid_sum(values.span(), 0) % 67) + 34
}
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(emitted.success);
    std::istringstream lines(emitted.bytes);
    std::string line, body;
    bool inside = false;
    while (std::getline(lines, line)) {
        if (!inside && line.starts_with("define") &&
            line.find("ohrid_total") != std::string::npos) {
            inside = true;
        } else if (inside && line == "}") {
            break;
        } else if (inside) {
            body += line + "\n";
        }
    }
    INFO(body);
    REQUIRE_FALSE(body.empty());
    CHECK(body.find("vector.body:") != std::string::npos);
    CHECK(body.find("= phi {") == std::string::npos);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}
TEST_CASE("core algorithms over contiguous collections loop over their spans",
          "[native][codegen][optimization]") {
    auto c = concurrency_test::compile(R"(
import core
@inline(.never)
func ohrid_fold(_ values: borrowing core.Buffer<u64>) -> u64 {
    return core.fold(values, u64(0), { [] (total: inout u64, x: borrowing u64) in total = total &+ (x ^ 67) })
}
@inline(.never)
func ohrid_any(_ values: borrowing core.Buffer<u64>, _ key: u64) -> Bool {
    return core.any(values, { [key] (x: borrowing u64) -> Bool in x == key })
}
func main() -> Int {
    var values = core.buffer<u64>(capacity: 67)
    for i in 0..<67 { values.append(u64(i)) }
    let found = if ohrid_any(values, 60) { 46 } else { 0 }
    return Int(ohrid_fold(values) % 67) + found
}
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(emitted.success);
    for (auto name : {"ohrid_fold", "ohrid_any"}) {
        auto body = function_body(emitted.bytes, name);
        INFO(body);
        REQUIRE_FALSE(body.empty());
        CHECK(body.find("_next") == std::string::npos);
        if (std::string_view(name) == "ohrid_fold") {
            CHECK(body.find("vector.body:") != std::string::npos);
        }
    }
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}
TEST_CASE("system-allocator owners allocate and free inline", "[native][codegen][optimization]") {
    const std::string source = R"(
import core
struct Kale { let taslar: Int; deinit { print(self.taslar) } }
struct Kopru { var sol: Optional<Unique<Kopru>>; let kale: Kale }
@inline(.never)
func iznik(_ n: Int) -> Unique<Kopru> {
    return core.unique(Kopru(sol: .none, kale: Kale(taslar: n)))
}
@inline(.never)
func bursa(_ n: Int) -> Result<Unique<Kale>, Kale> {
    return core.try_unique(Kale(taslar: n), allocator: core.system_allocator())
}
func main() -> Int {
    var kopru = iznik(60)
    kopru.pointee.sol = .some(iznik(7))
    switch bursa(0) {
    case .ok(let kale): drop(kale)
    case .err(_): return 1
    }
    return kopru.pointee.kale.taslar + 7
}
)";
    auto c = concurrency_test::compile(source, true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto contextual = function_body(ir, "iznik");
    INFO(contextual);
    REQUIRE_FALSE(contextual.empty());
    CHECK(contextual.find("@malloc(") != std::string::npos);
    CHECK(contextual.find("load atomic i8, ptr @_yugo_rt_context_installed") != std::string::npos);
    CHECK(contextual.find("@_yugo_rt_unique_allocate(") != std::string::npos);
    auto system = function_body(ir, "bursa");
    INFO(system);
    REQUIRE_FALSE(system.empty());
    CHECK(system.find("@malloc(") != std::string::npos);
    CHECK(system.find("@_yugo_rt_unique_allocate(") == std::string::npos);
    CHECK(system.find("@_yugo_rt_context") == std::string::npos);
    CHECK(ir.find("call void @free(") != std::string::npos);
    CHECK(ir.find("@_yugo_rt_unique_release(") == std::string::npos);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
    CHECK(run.out == "0\n60\n7\n");
    CompileOptions options;
    options.load_module = collection_test::library;
    options.profile = Profile::Release;
    options.target.runtime = RuntimeFlavor::Instrumented;
    auto counted = compile_for_host({{"kapadokya.yugo", source}}, options);
    INFO(counted->diagnostics.render_text(counted->sources));
    REQUIRE(counted->ok());
    auto counted_ir = concurrency_test::llvm_ir(*counted, 2);
    CHECK(counted_ir.find("@malloc(") == std::string::npos);
    CHECK(counted_ir.find("call void @free(") == std::string::npos);
    CHECK(counted_ir.find("@_yugo_rt_unique_allocate(") != std::string::npos);
    CHECK(counted_ir.find("@_yugo_rt_unique_release(") != std::string::npos);
}
TEST_CASE("collection references need no null check", "[native][codegen][optimization]") {
    auto c = concurrency_test::compile(R"(
import core
@inline(.never)
func kotor(_ red: borrowing core.Deque<Int>, _ i: Int) -> Int { return red.at(i).pointee }
@inline(.never)
func budva(_ mapa: borrowing core.HashMap<Int, Int>, _ k: Int) -> Int {
    if case .some(let v) = mapa.get(k) { return v.pointee }
    return 0
}
func main() -> Int {
    var red = core.deque<Int>(capacity: 4)
    red.push_back(60)
    var mapa = core.hash_map<Int, Int>(capacity: 4)
    mapa.insert(1, 7)
    return kotor(red, 0) + budva(mapa, 1)
}
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    for (auto name : {"kotor", "budva"}) {
        INFO(name);
        REQUIRE_FALSE(function_body(ir, name).empty());
    }
    CHECK(ir.find("null reference") == std::string::npos);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}
TEST_CASE("unique to shared keeps the block and calls nothing", "[native][codegen][optimization]") {
    auto c = concurrency_test::compile(R"(
import core
struct Kale { let taslar: Int }
@inline(.never)
func edirne(_ tek: Unique<Kale>) -> Int {
    switch core.share_unique(consume tek) {
    case .err(_): return 1
    case .ok(let ortak):
        let ikinci = ortak
        return ortak.pointee.taslar + ikinci.pointee.taslar
    }
}
func main() -> Int {
    return edirne(core.unique(Kale(taslar: 30))) + 7
}
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto body = function_body(ir, "edirne");
    INFO(body);
    REQUIRE_FALSE(body.empty());
    CHECK(ir.find("_yugo_rt_unique_share") == std::string::npos);
    CHECK(body.find("ret i64 1\n") == std::string::npos);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}

TEST_CASE("region allocation is inline and region trees have no teardown walk",
          "[native][codegen][optimization][regions]") {
    auto c = concurrency_test::compile(R"(
import core
scoped struct Cvor {
    var left: Local<Cvor>? = nil
    var right: Local<Cvor>? = nil
}
@inline(.never)
func ohrid_build(_ r: borrowing core.Region, _ depth: Int) -> Local<Cvor> from r {
    if depth == 0 { return r.new(Cvor()) }
    return r.new(Cvor(left: .some(ohrid_build(r, depth - 1)), right: .some(ohrid_build(r, depth - 1))))
}
@inline(.never)
func ohrid_count(_ node: borrowing Cvor) -> Int {
    var total = 1
    if case .some(let left) = borrow node.left { total += ohrid_count(*left.pointee) }
    if case .some(let right) = borrow node.right { total += ohrid_count(*right.pointee) }
    return total
}
@inline(.never)
func ohrid_tree(_ depth: Int) -> Int {
    region struga {
        let tree = ohrid_build(struga, depth)
        return ohrid_count(*tree)
    }
}
func main() -> Int { return ohrid_tree(5) + 4 }
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(emitted.success);
    auto calls = [](const std::string& body) {
        std::vector<std::string> result;
        std::regex call(R"(call [^@]*@([A-Za-z0-9_.]+))");
        for (std::sregex_iterator it(body.begin(), body.end(), call), end; it != end; ++it) {
            result.push_back((*it)[1].str());
        }
        return result;
    };
    auto build = function_body(emitted.bytes, "ohrid_build");
    REQUIRE_FALSE(build.empty());
    for (const auto& callee : calls(build)) {
        INFO(callee);
        CHECK((callee.starts_with("yugo_Main_ohrid_build_") ||
               callee.starts_with("yugo_core_region_slow_") ||
               callee.starts_with("_yugo_rt_trap") || callee.starts_with("llvm.")));
    }
    auto tree = function_body(emitted.bytes, "ohrid_tree");
    REQUIRE_FALSE(tree.empty());
    size_t frees = 0;
    for (const auto& callee : calls(tree)) {
        INFO(callee);
        CHECK_FALSE(callee.starts_with("yugo_drop_"));
        frees += callee.starts_with("yugo_core_region_free_chunks_");
    }
    CHECK(frees == 1);
}

TEST_CASE("an ambient region is one borrowed pointer and allocates inline",
          "[native][codegen][optimization][regions][ambient]") {
    auto c = concurrency_test::compile(R"(
import core
scoped struct Cvor {
    var left: Local<Cvor>? = nil
    var right: Local<Cvor>? = nil
}
@inline(.never)
func ohrid_build(_ depth: Int) -> Local<Cvor> uses region {
    if depth == 0 { return region.new(Cvor()) }
    return region.new(Cvor(left: .some(ohrid_build(depth - 1)), right: .some(ohrid_build(depth - 1))))
}
@inline(.never)
func ohrid_count(_ node: borrowing Cvor) -> Int {
    var total = 1
    if case .some(let left) = borrow node.left { total += ohrid_count(*left.pointee) }
    if case .some(let right) = borrow node.right { total += ohrid_count(*right.pointee) }
    return total
}
@inline(.never)
func ohrid_tree(_ depth: Int) -> Int {
    region struga {
        let tree = ohrid_build(depth)
        return ohrid_count(*tree)
    }
}
func main() -> Int { return ohrid_tree(5) + 4 }
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(emitted.success);
    auto calls = [](const std::string& body) {
        std::vector<std::string> result;
        std::regex call(R"(call [^@]*@([A-Za-z0-9_.]+))");
        for (std::sregex_iterator it(body.begin(), body.end(), call), end; it != end; ++it) {
            result.push_back((*it)[1].str());
        }
        return result;
    };
    auto build = function_body(emitted.bytes, "ohrid_build");
    REQUIRE_FALSE(build.empty());
    CHECK(std::regex_search(
        emitted.bytes,
        std::regex(R"(define[^\n]*Main_ohrid_build_[0-9a-f]{20}\(i64 [^\n]*%0, ptr [^\n,]*%1\))")));
    for (const auto& callee : calls(build)) {
        INFO(callee);
        CHECK((callee.starts_with("yugo_Main_ohrid_build_") ||
               callee.starts_with("yugo_core_region_slow_") ||
               callee.starts_with("_yugo_rt_trap") || callee.starts_with("llvm.")));
    }
    auto tree = function_body(emitted.bytes, "ohrid_tree");
    REQUIRE_FALSE(tree.empty());
    size_t frees = 0;
    for (const auto& callee : calls(tree)) {
        INFO(callee);
        CHECK_FALSE(callee.starts_with("yugo_drop_"));
        frees += callee.starts_with("yugo_core_region_free_chunks_");
    }
    CHECK(frees == 1);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}

TEST_CASE("inout and borrowing parameters carry the exclusivity rule",
          "[native][codegen][optimization][noalias]") {
    std::string source = R"(
import core
import sync
protocol Brojac { mutating func dodaj(_ amount: Int) }
struct Kasa: Brojac {
    var total: Int
    mutating func dodaj(_ amount: Int) { self.total += amount }
}
@inline(.never)
func ohrid_scale(_ values: inout [Int; 8], _ factor: borrowing Int) {
    for i in 0..<8 { values[i] = values[i] * factor }
}
@inline(.never)
func ohrid_atomic(_ counter: borrowing sync.Atomic<Int>) -> Int { return counter.load(ordering: .relaxed) }
@inline(.never)
func ohrid_dynamic(_ brojac: inout any Brojac) { brojac.dodaj(60) }
func main() -> Int {
    var values: [Int; 8] = [1; 8]
    ohrid_scale(&values, 7)
    var kasa = Kasa(total: 0)
    var erased = MutRef<any Brojac>(inout kasa)
    ohrid_dynamic(&erased.pointee)
    let counter = sync.atomic(0)
    return kasa.total + values[7] + ohrid_atomic(counter)
}
)";
    collection_test::execute(source);
    auto c = concurrency_test::compile(source, true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 0, true});
    REQUIRE(emitted.success);
    auto header = [&](std::string_view name) {
        std::istringstream lines(emitted.bytes);
        std::string line;
        while (std::getline(lines, line)) {
            if (line.starts_with("define") &&
                line.find("@yugo_Main_" + std::string(name) + "_") != std::string::npos) {
                return line;
            }
        }
        return std::string();
    };
    auto scale = header("ohrid_scale");
    REQUIRE_FALSE(scale.empty());
    CHECK(scale.find("ptr noalias nonnull align 8 dereferenceable(64)") != std::string::npos);
    CHECK(scale.find("ptr noalias nonnull readonly align 8 dereferenceable(8)") !=
          std::string::npos);
    auto atomic = header("ohrid_atomic");
    REQUIRE_FALSE(atomic.empty());
    CHECK(atomic.find("noalias") == std::string::npos);
    CHECK(atomic.find("readonly") == std::string::npos);
    auto witness = header("Kasa_dodaj");
    REQUIRE_FALSE(witness.empty());
    CHECK(witness.find("readonly") == std::string::npos);
    CHECK(witness.find("noalias") != std::string::npos);
}

TEST_CASE("plain Shared copies count in place; sync.Shared copies call the atomic runtime",
          "[native][codegen][optimization][owners]") {
    auto c = concurrency_test::compile(R"(
import core
import sync
struct Kula { let visina: Int }
@inline(.never)
func travnik(_ kula: borrowing Shared<Kula>, _ puta: Int) -> Int {
    var zbir = 0
    for _ in 0..<puta {
        let kopija = kula
        zbir += kopija.pointee.visina
    }
    return zbir
}
@inline(.never)
func jajce(_ kula: borrowing sync.Shared<Kula>, _ puta: Int) -> Int {
    var zbir = 0
    for _ in 0..<puta {
        let kopija = kula
        zbir += kopija.pointee.visina
    }
    return zbir
}
@inline(.never)
func pocitelj(_ kula: borrowing Shared<Kula>) -> Weak<Kula> { return core.downgrade(kula) }
func main() -> Int {
    let lokalna = core.shared(Kula(visina: 1))
    let dijeljena = sync.shared(Kula(visina: 1))
    let slaba = pocitelj(lokalna)
    var zbir = travnik(lokalna, 30) + jajce(dijeljena, 30)
    if case .some(let opet) = core.upgrade(slaba) { zbir += opet.pointee.visina + 6 }
    return zbir
}
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
    }
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto plain = function_body(ir, "travnik");
    auto atomic = function_body(ir, "jajce");
    auto weak = function_body(ir, "pocitelj");
    INFO(plain);
    INFO(atomic);
    INFO(weak);
    REQUIRE_FALSE(plain.empty());
    REQUIRE_FALSE(atomic.empty());
    REQUIRE_FALSE(weak.empty());
    // The copy's release can never be the last one, so no release call survives, and the
    // retain is a load and a store.
    CHECK(plain.find("_yugo_rt_shared_release") == std::string::npos);
    CHECK(plain.find("atomicrmw") == std::string::npos);
    CHECK(atomic.find("_yugo_rt_shared_retain") != std::string::npos);
    CHECK(atomic.find("_yugo_rt_shared_release") != std::string::npos);
    CHECK(weak.find("store i32") != std::string::npos);
}
#endif
