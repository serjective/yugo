#include "collection_support.h"
#include <array>

using namespace yugo;
using namespace yugo::collection_test;

TEST_CASE("SipHash reference vectors and scalar witnesses agree across profiles",
          "[collections][extended-collections][hashing]") {
    // Inputs are prefixes of 00..0f; the key is 00..0f in little-endian order.
    const std::array<uint64_t, 16> vectors{
        0x726fdb47dd0e0e31, 0x74f839c593dc67fd, 0x0d6c8009d9a94f5a, 0x85676696d7fb7e2d,
        0xcf2794e0277187b7, 0x18765564cd99a68d, 0xcbc9466e58fee3ce, 0xab0200f58b01d137,
        0x93f5f5799a932462, 0x9e0082df0ba9e4b0, 0x7a5dbbc594ddb9f3, 0xf4b32f46226bada7,
        0x751e8fbc860ee5fb, 0x14ea5627c0843d90, 0xf723ca908e7af2ee, 0xa129ca6149be45e5};
    std::string source = R"(
import core
func main() -> Int {
    let belgrade = core.HashSeed(low: 506097522914230528, high: 1084818905618843912)
    var sarajevo = core.hasher(belgrade)
)";
    for (size_t i = 0; i < vectors.size(); ++i) {
        source += "assert(sarajevo.finish() == " + std::to_string(vectors[i]) + ")\n";
        source += "sarajevo.write_byte(" + std::to_string(i) + ")\n";
    }
    source += R"(
    let bosna = -9223372036854775807 - 1
    let turkiye = 9223372036854775807
    let istanbul = true
    let skopje = 'ć'
    let zagreb = "Istanbul"
    let novi_sad = b"Istanbul"
    let nis: [u8; 0] = []
    // A word followed by more input streams as its eight bytes: SipHash of 00..08. A word
    // alone is the one-word hash instead (core.Hasher).
    var split = core.hasher(belgrade)
    split.write_bytes(core.read_span(nis))
    split.combine_uint(506097522914230528)
    split.write_byte(8)
    assert(split.finish() == 11385243752477615280)
    var alone = core.hasher(belgrade)
    alone.combine_uint(506097522914230528)
    assert(alone.finish() != 10661697595502699618)
    assert(bosna.equals(bosna))
    assert(!bosna.equals(turkiye))
    assert(istanbul.equals(istanbul))
    assert(skopje.equals(skopje))
    assert(zagreb.equals(zagreb))
    assert(novi_sad.equals(novi_sad))
    assert(core.hash_value(zagreb, seed: belgrade) == core.hash_value(novi_sad, seed: belgrade))
    assert(core.hash_value(bosna, seed: belgrade) == core.hash_value(bosna, seed: belgrade))
    return 67
}
)";
    execute(source);
}

TEST_CASE("flat maps preserve collisions deletion chains and move-only ownership",
          "[collections][extended-collections][hashing][ownership]") {
    execute(R"(
import core
var bosna_keys: Int = 0
var bosna_values: Int = 0
struct BosnaKey: core.Hashable {
    let id: Int
    func equals(_ other: borrowing Self) -> Bool { return self.id == other.id }
    func hash_into(_ state: inout core.Hasher) { state.combine_uint(67) }
    deinit { unsafe { bosna_keys += 1 } }
}
struct IstanbulValue {
    var id: Int
    deinit { unsafe { bosna_values += 1 } }
}
func belgrade_work() {
    var sarajevo = core.hash_map<BosnaKey, IstanbulValue>(capacity: 0)
    for nis in 0..<67 { sarajevo.insert(BosnaKey(id: nis), IstanbulValue(id: nis)) }
    assert(sarajevo.count() == 67)
    switch sarajevo.insert(BosnaKey(id: 60), IstanbulValue(id: 67)) {
    case .none: assert(false)
    case .some(let old): assert(old.id == 60)
    }
    for nis in 0..<33 {
        let key = BosnaKey(id: nis)
        switch sarajevo.remove(key) {
        case .none: assert(false)
        case .some(let entry): let (original, value) = consume entry; assert(original.id == nis && value.id == nis)
        }
    }
    for nis in 67..<134 { sarajevo.insert(BosnaKey(id: nis), IstanbulValue(id: nis)) }
    var total = 0
    var callback = { [sum = inout total] mutating (key: borrowing BosnaKey, value: inout IstanbulValue) -> Void in
        sum.pointee += key.id
        value.id += 1
    }
    sarajevo.for_each_entry(&callback)
    assert(total == 8383)
    let wanted = BosnaKey(id: 60)
    switch sarajevo.get(wanted) { case .none: assert(false); case .some(let value): assert(value.pointee.id == 68) }
    sarajevo.clear()
    assert(sarajevo.count() == 0)
    assert(!sarajevo.contains(wanted))
    sarajevo.insert(BosnaKey(id: 67), IstanbulValue(id: 67))
}
func main() -> Int {
    belgrade_work()
    unsafe { assert(bosna_keys == 170); assert(bosna_values == 136) }
    return 67
}
)");
}

TEST_CASE("sets deque and priority queues preserve their structural contracts",
          "[collections][extended-collections]") {
    execute(R"(
import core
func main() -> Int {
    var belgrade = core.hash_set<Int>(capacity: 0)
    var sarajevo = core.hash_set<Int>(capacity: 0)
    for nis in 0..<67 { assert(belgrade.insert(nis)); assert(!belgrade.insert(nis)) }
    for nis in 60..<74 { sarajevo.insert(nis) }
    let union = belgrade.union(sarajevo)
    let common = belgrade.intersection(sarajevo)
    let difference = belgrade.difference(sarajevo)
    let symmetric = belgrade.symmetric_difference(sarajevo)
    assert(union.count() == 74 && common.count() == 7)
    assert(difference.count() == 60 && symmetric.count() == 67)
    assert(common.is_subset(belgrade) && difference.is_disjoint(sarajevo))
    var istanbul = core.deque<Int>(capacity: 3)
    for nis in 0..<3 { istanbul.push_back(nis) }
    switch istanbul.pop_front() { case .none: return 1; case .some(let value): assert(value == 0) }
    istanbul.push_back(3)
    istanbul.push_front(0)
    for nis in 0..<4 { assert(istanbul.at(nis).pointee == nis) }
    for nis in 4..<67 { istanbul.push_back(nis) }
    istanbul.at_mut(60).pointee = 67
    switch istanbul.pop_back() { case .none: return 2; case .some(let value): assert(value == 66) }
    for nis in 0..<66 {
        switch istanbul.pop_front() {
        case .none: return 3
        case .some(let value): if nis == 60 { assert(value == 67) } else { assert(value == nis) }
        }
    }
    assert(istanbul.count() == 0)
    let before = { [] (left: borrowing Int, right: borrowing Int) -> Bool in return left < right }
    var ankara = core.priority_queue(capacity: 0, before: before)
    for nis in 0..<67 { ankara.push(66 - nis) }
    for nis in 0..<67 {
        switch ankara.peek() { case .none: return 4; case .some(let value): assert(value.pointee == nis) }
        switch ankara.pop() { case .none: return 5; case .some(let value): assert(value == nis) }
    }
    assert(ankara.count() == 0)
    return 67
}
)");
}

TEST_CASE("owned UTF-8 string keys use exact byte equality",
          "[collections][extended-collections][text][hashing]") {
    execute(R"(
import core
import text
func bosna() -> Result<(), text.Error> {
    var istanbul = core.hash_map<text.String, Int>(capacity: 0)
    let first = text.string("İstanbul")?
    let second = text.string("İstanbul")?
    let third = text.string("istanbul")?
    istanbul.insert(first, 60)
    switch istanbul.insert(second, 67) { case .none: assert(false); case .some(let old): assert(old == 60) }
    istanbul.insert(third, 7)
    assert(istanbul.count() == 2)
    switch istanbul.get(first) { case .none: assert(false); case .some(let value): assert(value.pointee == 67) }
    return .ok(())
}
func main() -> Int { switch bosna() { case .err(let error): return 1; case .ok(let unit): return 67 } }
)");
}

TEST_CASE("collection loops preserve modes generic checks and early exit cleanup",
          "[collections][extended-collections][iteration]") {
    collection_test::execute(R"(
import core
var nis_drops: Int = 0
struct Balkan { let id: Int; deinit { unsafe { nis_drops += 1 } } }
func belgrade<C: core.Iterable>(_ values: borrowing C) -> Int {
    var count = 0
    for value in borrow values { count += 1 }
    return count
}
func sarajevo(_ values: core.Buffer<Balkan>) -> Optional<Int> {
    defer { print(67) }
    for value in consume values {
        if value.id == 2 { let absent: Optional<Int> = .none; return .some(absent?) }
        if value.id == 0 { continue }
    }
    return .some(67)
}
func skopje() -> core.Buffer<Balkan> {
    var values = core.buffer<Balkan>(capacity: 0)
    for index in 0..<4 { values.append(Balkan(id: index)) }
    return consume values
}
func main() -> Int {
    var belgrade_values = core.buffer<Int>(capacity: 0)
    belgrade_values.append(66)
    for value in inout belgrade_values { value.pointee += 1 }
    assert(belgrade(belgrade_values) == 1)
    for value in borrow belgrade_values { assert(value.pointee == 67) }
    let sofia = core.freeze(consume belgrade_values)
    for value in borrow sofia { assert(value.pointee == 67) }
    var ankara = [66; 3]
    for value in inout ankara { value.pointee += 1 }
    for value in borrow ankara { assert(value.pointee == 67) }
    let izmir = core.write_span(&ankara)
    for value in inout izmir { value.pointee -= 1 }
    for value in borrow izmir { assert(value.pointee == 66) }
    for value in consume ankara { assert(value == 66) }
    switch sarajevo(skopje()) { case .none: assert(true); case .some(let value): assert(false) }
    unsafe { assert(nis_drops == 4) }
    for value in consume skopje() { assert(value.id == 0); break }
    unsafe { assert(nis_drops == 8) }
    let plovdiv = [Balkan(id: 0), Balkan(id: 1), Balkan(id: 2)]
    for value in consume plovdiv { break }
    unsafe { assert(nis_drops == 11) }
    var mostar = core.hash_map_seeded<Int, Balkan>(capacity: 0, seed: core.HashSeed(low: 67, high: 7))
    mostar.insert(1, Balkan(id: 1))
    mostar.insert(2, Balkan(id: 2))
    for entry in borrow mostar { assert(entry.pointee.0 == entry.pointee.1.id) }
    for value in inout mostar { assert(value.pointee.id > 0) }
    for entry in consume mostar { let (key, value) = consume entry; assert(key == value.id) }
    var tirana = core.deque<Balkan>(capacity: 0)
    tirana.push_back(Balkan(id: 67))
    for value in borrow tirana { assert(value.pointee.id == 67) }
    for value in consume tirana { assert(value.id == 67) }
    unsafe { assert(nis_drops == 14) }
    var edirne = core.hash_set<Int>(capacity: 0)
    edirne.insert(67)
    for value in borrow edirne { assert(value.pointee == 67) }
    for value in consume edirne { assert(value == 67) }
    var bursa = core.priority_queue<Int, (borrowing Int, borrowing Int) -> Bool>(capacity: 0, before: precedes)
    bursa.push(67); bursa.push(1)
    var total = 0
    for value in borrow bursa { total += value.pointee }
    assert(total == 68)
    var prior = 0
    for value in consume bursa { assert(value >= prior); prior = value }
    return 67
}
func precedes(_ a: borrowing Int, _ b: borrowing Int) -> Bool { return a < b }
)");
}

TEST_CASE("collection algorithms borrow inputs and sort move-only elements",
          "[collections][extended-collections][algorithms]") {
    collection_test::execute(R"(
import core
struct Balkan { let id: Int; deinit {} }
func precedes(_ first: borrowing Balkan, _ second: borrowing Balkan) -> Bool { return first.id < second.id }
func main() -> Int {
    var belgrade = core.buffer<Int>(capacity: 0)
    for value in 0..<67 { belgrade.append(value) }
    var sarajevo = { [] (value: borrowing Int) -> Bool in return value == 66 }
    assert(core.any(belgrade, &sarajevo))
    assert(!core.all(belgrade, &sarajevo))
    let edirne_key = 66
    assert(core.contains(belgrade, edirne_key))
    switch core.find(belgrade, &sarajevo) { case .none: assert(false); case .some(let value): assert(value.pointee == 66) }
    var ankara = { [] (sum: inout Int, value: borrowing Int) -> Void in sum += value }
    assert(core.fold(belgrade, 0, &ankara) == 2211)
    var skopje = { [] (value: borrowing Int) -> Balkan in return Balkan(id: value) }
    let allocator = core.system_allocator()
    switch core.try_map(belgrade, allocator: allocator, &skopje) {
    case .none: assert(false)
    case .some(var result):
        core.reverse(result.mutable_span())
        assert(result.at(0).pointee.id == 66)
        var order: (borrowing Balkan, borrowing Balkan) -> Bool = precedes
        core.sort(result.mutable_span(), &order)
        for value in 0..<67 { assert(result.at(value).pointee.id == value) }
        let key = Balkan(id: 60)
        switch core.binary_search(result.span(), key, &order) { case .none: assert(false); case .some(let index): assert(index == 60) }
    }
    switch core.try_filter(belgrade, allocator: allocator, &sarajevo) {
    case .none: assert(false)
    case .some(let result): assert(result.count() == 1); assert(result.at(0).pointee == 66)
    }
    var empty: [Int; 0] = []
    core.reverse(core.write_span(&empty))
    return 67
}
)");
}

TEST_CASE("collection iteration diagnoses unsupported modes and conflicting loans",
          "[collections][extended-collections][iteration][diagnostics]") {
    const std::vector<std::pair<std::string, std::string>> cases{
        {"let belgrade = 67; for value in belgrade {}", "E0258"},
        {"var belgrade = core.hash_set<Int>(capacity: 0); for value in inout belgrade {}", "E0258"},
        {"let belgrade = [67]; for value in inout belgrade {}", "E0206"},
        {"let belgrade = [67]; let sarajevo = core.read_span(belgrade); for value in consume "
         "sarajevo {}",
         "E0258"},
        {"let belgrade = [67]; let sarajevo = core.read_span(belgrade); for value in inout "
         "sarajevo "
         "{}",
         "E0206"},
        {"var belgrade = core.buffer<Int>(capacity: 0); belgrade.append(67); for value in borrow "
         "belgrade { belgrade.append(7); print(value.pointee) }",
         "E0211"},
        {"var belgrade = [67]; let sarajevo = core.write_span(&belgrade); for value in inout "
         "sarajevo { sarajevo[0] = 7; print(value.pointee) }",
         "E0211"},
        {"var belgrade = core.buffer<Int>(capacity: 0); for value in consume belgrade {}; "
         "print(belgrade.count())",
         "E0221"},
        {"var belgrade = core.hash_map<Int, Int>(capacity: 0); belgrade.insert(67, 7); for value "
         "in borrow belgrade { value.pointee.0 = 7 }",
         "E0206"},
    };
    for (const auto& [body, code] : cases) {
        auto c = compile_source("import core\nfunc main() { " + body + " }");
        INFO(body);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(std::any_of(c->diagnostics.all().begin(), c->diagnostics.all().end(),
                          [&](const auto& d) { return d.code == code; }));
        CHECK(std::none_of(c->diagnostics.all().begin(), c->diagnostics.all().end(),
                           [](const auto& d) { return d.code == "E0901"; }));
    }
    for (bool checking : {true, false}) {
        auto c = compile_source(R"(
import core
func belgrade<C: core.ConsumingIterable>(_ values: C) {
    for value in consume values { let duplicated = value }
}
)",
                                checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0220");
    }
    auto indexed = compile_source(
        "import core\n@verify func belgrade() { let nis = [67]; for _value in borrow nis {} }");
    INFO(indexed->diagnostics.render_text(indexed->sources));
    CHECK(indexed->ok());
    auto spanned = compile_source("import core\n@verify func belgrade() { let nis = "
                                  "core.buffer_from([67]); for _value in borrow nis {} }");
    INFO(spanned->diagnostics.render_text(spanned->sources));
    CHECK(spanned->ok());
    auto verified = compile_source("import core\n@verify func belgrade() { let nis = "
                                   "core.deque_from([67]); for _value in borrow nis {} }");
    INFO(verified->diagnostics.render_text(verified->sources));
    REQUIRE_FALSE(verified->ok());
    CHECK(verified->diagnostics.all()[0].code == "E0400");
}

TEST_CASE("span reborrow and storage front extraction enforce MIR contracts",
          "[collections][extended-collections][iteration][mir]") {
    auto c = compile_source(R"(
import core
func main() {
    var belgrade = [67]
    let sarajevo = core.write_span(&belgrade)
    for value in inout sarajevo { value.pointee += 1 }
    var ankara = core.buffer<Int>(capacity: 1)
    ankara.append(67)
    for value in consume ankara { print(value) }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    bool reborrow = false, front = false;
    for (size_t f = 1; f < c->module.functions.size(); ++f) {
        for (size_t b = 1; b < c->module.functions[f].blocks.size(); ++b) {
            for (size_t i = 0; i < c->module.functions[f].blocks[b].instructions.size(); ++i) {
                auto& original = c->module.functions[f].blocks[b].instructions[i];
                if (original.op != mir::Op::SpanReborrow &&
                    original.op != mir::Op::StoragePopFront) {
                    continue;
                }
                auto bad = c->module;
                auto& instruction = bad.functions[f].blocks[b].instructions[i];
                if (instruction.op == mir::Op::SpanReborrow) {
                    reborrow = true;
                    bad.functions[f].locals[instruction.result.value].type =
                        mir::builtin(mir::Builtin::I64);
                } else {
                    front = true;
                    instruction.operands.clear();
                }
                Diagnostics diagnostics;
                CHECK_FALSE(mir::verify(bad, diagnostics));
                REQUIRE(!diagnostics.all().empty());
                CHECK(diagnostics.all()[0].code == "E0901");
            }
        }
    }
    CHECK(reborrow);
    CHECK(front);
}

TEST_CASE("front extraction compacts only initialized storage and keeps capacity",
          "[collections][extended-collections][iteration][ownership]") {
    execute(R"(
import core
import builtin
struct Balkan { let id: Int; deinit { print(self.id) } }
func main() -> Int {
    let allocator = core.system_allocator()
    switch builtin.storage_allocate<Balkan>(3, allocator) {
    case .none: return 1
    case .some(var belgrade):
        for value in 0..<3 {
            switch builtin.storage_append<Balkan>(&belgrade, Balkan(id: value)) {
            case .ok(let unit): assert(true)
            case .err(let original): return 2
            }
        }
        switch builtin.storage_pop_front<Balkan>(&belgrade) {
        case .none: return 3
        case .some(let first): assert(first.id == 0)
        }
        assert(builtin.storage_capacity<Balkan>(belgrade) == 3)
        switch builtin.storage_append<Balkan>(&belgrade, Balkan(id: 67)) {
        case .ok(let unit): assert(true)
        case .err(let original): return 4
        }
        let view = builtin.storage_read<Balkan>(belgrade)
        assert(view[0].id == 1 && view[1].id == 2 && view[2].id == 67)
        switch builtin.storage_pop<Balkan>(&belgrade) {
        case .none: return 5
        case .some(let last): assert(last.id == 67)
        }
    }
    return 67
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("collection allocation failure preserves contents inputs and allocator lifetime",
          "[collections][extended-collections][native][allocation]") {
    TempDirectory directory;
    auto shim = directory.path() / "balkan.c";
    std::string error;
    REQUIRE(write_file(shim, R"(
#include <stdint.h>
#include <stdlib.h>
typedef struct Balkan { uint64_t attempts, fail, live; } Balkan;
void* belgrade_context(void) { return calloc(1, sizeof(Balkan)); }
void sarajevo_fail(void* context, uint64_t offset) {
    Balkan* b = context; b->fail = b->attempts + offset;
}
void* ankara_allocate(void* context, uint64_t size, uint64_t alignment) {
    Balkan* b = context;
    if (++b->attempts == b->fail) return 0;
    void* p = 0;
    if (posix_memalign(&p, alignment < sizeof(void*) ? sizeof(void*) : alignment, size ? size : 1)) return 0;
    ++b->live; return p;
}
void izmir_deallocate(void* context, void* pointer, uint64_t size, uint64_t alignment) {
    (void)size; (void)alignment; Balkan* b = context;
    if (!b->live) abort(); --b->live; free(pointer);
}
void skopje_destroy(void* context) {
    Balkan* b = context; if (b->live) abort(); free(b);
}
)",
                       error));
    const std::string source = R"(
import core
@extern("C") unsafe func belgrade_context() -> *mut Void
@extern("C") unsafe func sarajevo_fail(_ context: *mut Void, _ offset: UInt)
@extern("C") unsafe func ankara_allocate(_ context: *mut Void, _ size: UInt, _ alignment: UInt) -> *mut Void
@extern("C") unsafe func izmir_deallocate(_ context: *mut Void, _ pointer: *mut Void, _ size: UInt, _ alignment: UInt)
@extern("C") unsafe func skopje_destroy(_ context: *mut Void)
var nis_drops: Int = 0
struct Balkan { let id: Int; deinit { unsafe { nis_drops += 1 } } }
func precedes(_ a: borrowing Balkan, _ b: borrowing Balkan) -> Bool { return a.id < b.id }
func main() -> Int {
    unsafe {
        let context = belgrade_context()
        switch core.make_allocator(context, allocate: ankara_allocate, deallocate: izmir_deallocate, destroy: skopje_destroy) {
        case .none: return 1
        case .some(let allocator):
            // A rehash allocates three storages (slots, hashes, controls), one block each;
            // failing any of them keeps the map as it was.
            for failure in 1...3 {
                switch core.try_hash_map_seeded<Int, Balkan>(capacity: 1, allocator: allocator, seed: core.HashSeed(low: 67, high: 7)) {
                case .none: return 2
                case .some(var map):
                    for key in 0..<6 { map.insert(key, Balkan(id: key)) }
                    let saved = nis_drops
                    sarajevo_fail(context, UInt(failure))
                    switch map.try_insert(67, Balkan(id: 67)) {
                    case .ok(let previous): return 3
                    case .err(let pair):
                        let (key, value) = consume pair
                        assert(key == 67 && value.id == 67)
                        assert(nis_drops == saved)
                    }
                    assert(nis_drops == saved + 1)
                    assert(map.count() == 6)
                    for key in 0..<6 {
                        switch map.get(key) { case .none: return 4; case .some(let value): assert(value.pointee.id == key) }
                    }
                    sarajevo_fail(context, 0)
                }
            }
            for failure in 1...1 {
                switch core.try_deque<Balkan>(capacity: 1, allocator: allocator) {
                case .none: return 5
                case .some(var deque):
                    deque.push_back(Balkan(id: 7))
                    sarajevo_fail(context, UInt(failure))
                    switch deque.try_push_front(Balkan(id: 67)) {
                    case .ok(let unit): return 6
                    case .err(let value): assert(value.id == 67)
                    }
                    assert(deque.count() == 1 && deque.at(0).pointee.id == 7)
                    sarajevo_fail(context, 0)
                }
                switch core.try_priority_queue<Balkan, (borrowing Balkan, borrowing Balkan) -> Bool>(capacity: 1, allocator: allocator, before: precedes) {
                case .err(let comparator): return 7
                case .ok(var queue):
                    queue.push(Balkan(id: 7))
                    sarajevo_fail(context, UInt(failure))
                    switch queue.try_push(Balkan(id: 67)) {
                    case .ok(let unit): return 8
                    case .err(let value): assert(value.id == 67)
                    }
                    assert(queue.count() == 1)
                    switch queue.peek() { case .none: return 9; case .some(let value): assert(value.pointee.id == 7) }
                    sarajevo_fail(context, 0)
                }
            }
            assert(nis_drops == 25)
            drop(allocator)
        }
    }
    return 67
}
)";
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = compile_source(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            for (unsigned optimization : {0u, 2u}) {
                auto object = directory.path() / "balkan.o";
                auto binary = directory.path() / "balkan";
                auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                         {OutputKind::Object, optimization, true});
                REQUIRE(emitted.success);
                REQUIRE(write_file(object, emitted.bytes, error));
                auto linked = run_process({"/usr/bin/cc", shim.string(), object.string(),
                                           YUGO_TEST_RUNTIME, "-o", binary.string()});
                INFO(linked.err);
                REQUIRE(linked.ok());
                auto run = run_process({binary.string()});
                INFO(run.err);
                CHECK(run.exit_code == 67);
            }
        }
    }
}
#endif

TEST_CASE("custom cursor iteration nested loops and seeded table churn stay coherent",
          "[collections][extended-collections][iteration]") {
    execute(R"(
import core
struct NisCursor { var index: Int; deinit {} }
struct Balkan: core.Iterable {
    typealias Element = Int
    typealias Cursor = NisCursor
    let values: [Int; 3]
    func make_cursor() -> NisCursor { return NisCursor(index: 0) }
    func next(_ cursor: inout NisCursor) -> Optional<Ref<Int>> from self {
        if cursor.index >= 3 { return .none }
        let index = cursor.index
        cursor.index += 1
        return .some(borrow self.values[index])
    }
}
func ankara<T, const N: Int>(_ values: inout [T; N]) -> Int {
    var count = 0
    for value in inout values { count += 1 }
    return count
}
func main() -> Int {
    let sarajevo = Balkan(values: [1, 2, 3])
    var count = 0
    for outer in borrow sarajevo {
        for inner in borrow sarajevo {
            if inner.pointee == 2 { continue }
            count += outer.pointee
        }
    }
    assert(count == 12)
    var array = [67; 3]
    assert(ankara(&array) == 3)
    var belgrade = core.hash_map_seeded<Int, Int>(capacity: 0, seed: core.HashSeed(low: 67, high: 7))
    var present = [false; 127]
    var expected = [0; 127]
    var random: UInt = 67
    for step in 0..<267 {
        random = random &* 1664525 &+ 1013904223
        let key = Int((random >> 8) % 127)
        if random % 3 == 0 {
            switch belgrade.remove(key) {
            case .none: assert(!present[key])
            case .some(let pair): assert(present[key] && pair.1 == expected[key])
            }
            present[key] = false
        } else {
            switch belgrade.insert(key, step) {
            case .none: assert(!present[key])
            case .some(let old): assert(present[key] && old == expected[key])
            }
            present[key] = true
            expected[key] = step
        }
    }
    var total = 0
    for key in 0..<127 {
        switch belgrade.get(key) {
        case .none: assert(!present[key])
        case .some(let value): assert(present[key] && value.pointee == expected[key]); total += 1
        }
    }
    assert(total == belgrade.count())
    var deque = core.deque<()>(capacity: 0)
    for index in 0..<67 { deque.push_front(()) }
    var units = 0
    for value in consume deque { units += 1 }
    assert(units == 67)
    return 67
}
)");
}

TEST_CASE("collection capabilities follow payloads and explicit shared owners",
          "[collections][extended-collections][capabilities]") {
    auto good = compile_source(R"(
import core
import sync
func belgrade<T: Send & Sync>(_ value: borrowing T) {}
func precedes(_ a: borrowing Int, _ b: borrowing Int) -> Bool { return a < b }
func main() {
    let sarajevo = core.hash_map<Int, Int>(capacity: 0)
    belgrade(sarajevo)
    let ankara = sync.shared(consume sarajevo)
    belgrade(ankara)
    for entry in borrow ankara.pointee {}
    let skopje = core.deque<Int>(capacity: 0)
    belgrade(skopje)
    let izmir = core.priority_queue<Int, (borrowing Int, borrowing Int) -> Bool>(capacity: 0, before: precedes)
    belgrade(izmir)
}
)");
    INFO(good->diagnostics.render_text(good->sources));
    REQUIRE(good->ok());
    for (auto source :
         {"func main() { let belgrade = core.hash_map<f64, Int>(capacity: 0) }",
          "func main() { let belgrade = core.hash_set<Int>(capacity: 0); let sarajevo = belgrade }",
          "func main() { let belgrade = core.hash_map<Int, Int>(capacity: 0); let sarajevo = "
          "sync.shared(consume belgrade); for value in inout sarajevo.pointee {} }",
          "func belgrade<T: Sync>(_ value: borrowing T) {}; func main() { let sarajevo = "
          "core.hash_map<Int, Kutu<Int>>(capacity: 0); belgrade(sarajevo) }"}) {
        auto bad = compile_source("import core\nimport sync\n" + std::string(source));
        INFO(bad->diagnostics.render_text(bad->sources));
        CHECK_FALSE(bad->ok());
    }
}
