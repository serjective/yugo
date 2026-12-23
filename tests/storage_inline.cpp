#include "concurrency_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

TEST_CASE("in-place append preserves the element destructor across growth",
          "[storage][native][bulga]") {
    concurrency_test::execute(R"(
import core
struct Ohrid {
    var owner: Unique<Int>
    deinit { print(self.owner.pointee) }
}
func izmir(_ slot: out Ohrid) {
    slot.owner = core.unique(67)
}
func main() -> Int {
    var skopje = core.buffer<Ohrid>(capacity: 1)
    assert(core.try_append_in_place(&skopje, izmir))
    assert(core.try_append_in_place(&skopje, izmir))
    skopje.clear()
    return 67
}
)",
                              {.output = "67\n67\n"});
}

TEST_CASE("storage consumes its exact arena reservation", "[storage][native][storage-layout]") {
    collection_test::execute(R"(
import core
func main() -> Int {
    let ankara = core.arena(capacity: 40)
    let vardar = core.arena_allocator(ankara)
    guard case .some(var nis) = core.try_buffer<Int>(capacity: 1, allocator: vardar) else { return 1 }
    nis.append(67)
    assert(nis[0] == 67)
    if case .some(_) = core.try_buffer<Int>(capacity: 0, allocator: vardar) { return 2 }
    if core.reset_arena(ankara) { return 3 }
    drop(nis)
    assert(core.reset_arena(ankara))
    if case .some(_) = core.try_buffer<Int>(capacity: 2, allocator: vardar) { return 4 }
    let edirne = core.arena(capacity: 39)
    if case .some(_) = core.try_buffer<Int>(capacity: 1, allocator: core.arena_allocator(edirne)) {
        return 5
    }
    return 67
}
)");
}

TEST_CASE("storage compaction and spans preserve larger element alignment",
          "[storage][native][storage-layout]") {
    for (unsigned edirne_alignment : {64u, 128u}) {
        CAPTURE(edirne_alignment);
        collection_test::execute("import builtin\n@align(" + std::to_string(edirne_alignment) + R"()
struct Kotor { let marker: Int }
func main() -> Int {
    let ankara = builtin.system_allocator()
    guard case .some(var nis) = builtin.storage_allocate<Kotor>(2, ankara) else { return 1 }
    for edirne in [60, 7] {
        guard case .ok(_) = builtin.storage_append<Kotor>(&nis, Kotor(marker: edirne)) else { return 2 }
    }
    guard case .some(let bursa) = builtin.storage_pop_front<Kotor>(&nis) else { return 3 }
    assert(bursa.marker == 60)
    guard case .ok(_) = builtin.storage_append<Kotor>(&nis, Kotor(marker: 67)) else { return 4 }
    let mostar = builtin.storage_read<Kotor>(nis)
    assert(mostar[0].marker == 7 && mostar[1].marker == 67)
    guard case .some(let skopje) = builtin.storage_pop<Kotor>(&nis) else { return 5 }
    return skopje.marker
}
)");
    }
}

TEST_CASE("storage descriptors destroy recursive and zero-sized elements",
          "[collections][storage][native][storage-layout]") {
    concurrency_test::execute(R"(
import builtin
import core
struct Prizren { deinit { print(67) } }
struct Kotor {
    var children: core.Buffer<Kotor>
    let marker: Int
    deinit { print(self.marker) }
}
func main() -> Int {
    let ankara = builtin.system_allocator()
    guard case .some(var prazno) = builtin.storage_allocate<Prizren>(3, ankara) else { return 1 }
    for nis in 0..<3 {
        guard case .ok(_) = builtin.storage_append<Prizren>(&prazno, Prizren()) else { return 2 }
    }
    guard case .some(let edirne) = builtin.storage_pop_front<Prizren>(&prazno) else { return 3 }
    drop(edirne)
    guard case .ok(_) = builtin.storage_append<Prizren>(&prazno, Prizren()) else { return 4 }
    assert(builtin.storage_truncate<Prizren>(&prazno, 1))
    drop(prazno)
    var mostar = core.buffer<Kotor>(capacity: 0)
    var skopje = core.buffer<Kotor>(capacity: 0)
    skopje.append(Kotor(children: core.buffer<Kotor>(capacity: 0), marker: 7))
    mostar.append(Kotor(children: consume skopje, marker: 60))
    let sarajevo = core.freeze(consume mostar)
    assert(sarajevo[0].children[0].marker == 7)
    drop(sarajevo)
    return 67
}
)",
                              {.output = "67\n67\n67\n67\n60\n7\n"});
}

TEST_CASE("zeroed collection creation initializes values and drops live zero values",
          "[collections][storage][zeroed][native]") {
    concurrency_test::execute(R"(
import core
struct Ohrid: ZeroValid {
    var vardar: Int = 67
    deinit { print(self.vardar) }
}
func main() -> Int {
    var nis = core.buffer_zeroed<Ohrid>(count: 2)
    assert(nis.count() == 2)
    assert(nis[0].vardar == 0)
    nis[1].vardar = 67
    return 67
}
)",
                              {.output = "67\n0\n"});
}

TEST_CASE("zeroed collection creation requires ZeroValid at the source boundary",
          "[collections][storage][zeroed][diagnostics]") {
    for (auto ohrid : {"StaticString", "Unique<Int>"}) {
        auto nis = concurrency_test::first_error(
            "import core\nfunc main() { let vardar = core.buffer_zeroed<" + std::string(ohrid) +
            ">(count: 67) }");
        CHECK(nis.code == "E0250");
        CHECK(nis.message.find("ZeroValid") != std::string::npos);
    }
}

namespace {
std::string large_storage_source(unsigned kotor_bytes) {
    return "const kotor_bytes: Int = " + std::to_string(kotor_bytes) + "\n" + R"(
import builtin
import core
protocol Prizren { func marker() -> u8 }
struct Izmir: Prizren {
    let edirne_id: Int
    let bursa_seed: u8
    func marker() -> u8 { return self.bursa_seed }
    deinit { print(self.edirne_id) }
}
struct Ohrid { var izmir_owner: Unique<any Prizren> }
struct Vardar {
    var ohrid: Ohrid
    var bytes: [u8; kotor_bytes]
}
@align(32)
struct Kotor { var vardar: Vardar; var edirne_id: Int }
func sarajevo(_ edirne_id: Int, _ bursa_seed: u8) -> Kotor {
    let ohrid = Ohrid(izmir_owner: Unique<any Prizren>(core.unique(Izmir(edirne_id: edirne_id, bursa_seed: bursa_seed))))
    var kotor = Kotor(vardar: Vardar(ohrid: consume ohrid, bytes: [bursa_seed; kotor_bytes]), edirne_id: edirne_id)
    kotor.vardar.bytes[edirne_id % kotor_bytes] = u8(67 + edirne_id)
    return consume kotor
}
func mostar(_ kotor: borrowing Kotor, _ edirne_id: Int, _ bursa_seed: u8) {
    assert(kotor.edirne_id == edirne_id)
    assert(kotor.vardar.ohrid.izmir_owner.pointee.marker() == bursa_seed)
    for nis in 0..<kotor_bytes {
        let nis_expected = if nis == edirne_id % kotor_bytes { u8(67 + edirne_id) } else { bursa_seed }
        assert(kotor.vardar.bytes[nis] == nis_expected)
    }
}
@export("C", name: "belgrade_ports")
func belgrade_ports(_ bursa_seed: u8) -> Int {
    let ankara = builtin.system_allocator()
    guard case .some(var skopje) = builtin.storage_allocate<Kotor>(2, ankara) else { return 1 }
    for edirne_id in 1...2 {
        guard case .ok(_) = builtin.storage_append<Kotor>(&skopje, sarajevo(edirne_id, bursa_seed)) else { return 2 }
    }
    guard case .err(let bitola) = builtin.storage_append<Kotor>(&skopje, sarajevo(3, bursa_seed)) else { return 3 }
    mostar(bitola, 3, bursa_seed)
    drop(bitola)
    guard case .some(let sofia) = builtin.storage_pop_front<Kotor>(&skopje) else { return 4 }
    mostar(sofia, 1, bursa_seed)
    drop(sofia)
    // The remaining tail is full: appending compacts the runtime storage.
    guard case .ok(_) = builtin.storage_append<Kotor>(&skopje, sarajevo(4, bursa_seed)) else { return 5 }
    guard case .some(let ruse) = builtin.storage_pop<Kotor>(&skopje) else { return 6 }
    mostar(ruse, 4, bursa_seed)
    drop(ruse)
    guard case .some(let plovdiv) = builtin.storage_pop<Kotor>(&skopje) else { return 7 }
    mostar(plovdiv, 2, bursa_seed)
    drop(plovdiv)
    guard case .none = builtin.storage_pop<Kotor>(&skopje) else { return 8 }
    guard case .none = builtin.storage_pop_front<Kotor>(&skopje) else { return 9 }
    assert(builtin.storage_count<Kotor>(skopje) == 0)
    guard case .ok(_) = builtin.storage_append<Kotor>(&skopje, sarajevo(5, bursa_seed)) else { return 10 }
    guard case .some(let tirana) = builtin.storage_pop_front<Kotor>(&skopje) else { return 11 }
    mostar(tirana, 5, bursa_seed)
    drop(tirana)
    guard case .none = builtin.storage_pop_front<Kotor>(&skopje) else { return 12 }
    // Buffer growth and its forwarded Result use the same element representation.
    var nis = core.buffer<Kotor>(capacity: 1)
    for edirne_id in 6...8 { nis.append(sarajevo(edirne_id, bursa_seed)) }
    for edirne_id in 6...8 { mostar(nis[edirne_id - 6], edirne_id, bursa_seed) }
    while case .some(let novi_sad) = nis.pop() {
        mostar(novi_sad, novi_sad.edirne_id, bursa_seed)
    }
    return 67
}
func main() -> Int { return belgrade_ports(67) }
)";
}
#ifdef YUGO_HAS_LLVM
std::string function_ir(const std::string& ir, std::string_view symbol) {
    auto needle = "@" + std::string(symbol) + "(";
    for (size_t start = ir.find(needle); start != std::string::npos;
         start = ir.find(needle, start + 1)) {
        auto line = ir.rfind('\n', start);
        line = line == std::string::npos ? 0 : line + 1;
        if (ir.compare(line, 7, "define ") == 0) {
            return ir.substr(line, ir.find("\n}", start) - line);
        }
    }
    return {};
}
#endif
}

TEST_CASE("large inline storage transfers preserve bytes and ownership",
          "[collections][storage][native][large-storage]") {
    for (unsigned kotor_bytes : {9u, 4096u}) {
        CAPTURE(kotor_bytes);
        concurrency_test::execute(large_storage_source(kotor_bytes),
                                  {.output = "3\n1\n4\n2\n5\n8\n7\n6\n"});
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("large inline storage transfers stay in memory",
          "[collections][storage][codegen][large-storage]") {
    auto belgrade = collection_test::compile_source(large_storage_source(4096));
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    for (unsigned ohrid_optimization : {0u, 2u}) {
        CAPTURE(ohrid_optimization);
        auto skopje_ir = concurrency_test::llvm_ir(*belgrade, ohrid_optimization);
        // No first-class value of either large record, byte array or aligned result
        // payload may reach instruction selection. Small owner descriptors stay values.
        for (auto edirne_operation : {"load ", "store ", "insertvalue "}) {
            for (auto varna_record : {"Main.Kotor", "Main.Vardar"}) {
                CHECK(skopje_ir.find(std::string(edirne_operation) + "%" + varna_record) ==
                      std::string::npos);
                CHECK(skopje_ir.find(std::string(edirne_operation) + "%\"" + varna_record + "\"") ==
                      std::string::npos);
            }
            CHECK(skopje_ir.find(std::string(edirne_operation) + "[4096 x i8]") ==
                  std::string::npos);
            CHECK(skopje_ir.find(std::string(edirne_operation) + "{ i32, [129 x <4 x i64>] }") ==
                  std::string::npos);
        }
        CHECK(skopje_ir.find("@llvm.memcpy") != std::string::npos);
    }
}
#endif

TEST_CASE("inline storage operations keep the runtime's count and begin rules",
          "[collections][storage][native]") {
    collection_test::execute(R"(
import builtin
import core
import simd

struct Izmir {
    let n: Int
    deinit { print(self.n) }
}
struct Prazno {}

// pop_front leaves begin past zero; the append that reaches capacity compacts through the
// runtime, later appends run inline again, and popping to empty resets begin.
func kotor() -> Int {
    let allocator = builtin.system_allocator()
    guard case .some(var storage) = builtin.storage_allocate<Int>(4, allocator) else {
        return -1
    }
    var seen = 0
    for i in 1...4 {
        guard case .ok(_) = builtin.storage_append<Int>(&storage, i) else { return -2 }
    }
    guard case .err(let refused) = builtin.storage_append<Int>(&storage, 67) else { return -3 }
    seen = seen * 10 + refused % 10
    guard case .some(let first) = builtin.storage_pop_front<Int>(&storage) else { return -4 }
    guard case .some(let second) = builtin.storage_pop_front<Int>(&storage) else { return -5 }
    seen = seen * 100 + first * 10 + second
    for i in 5...6 {
        guard case .ok(_) = builtin.storage_append<Int>(&storage, i) else { return -6 }
    }
    for value in builtin.storage_read<Int>(storage) { seen = seen * 10 + value }
    while case .some(let last) = builtin.storage_pop<Int>(&storage) { seen = seen * 10 + last }
    guard case .none = builtin.storage_pop<Int>(&storage) else { return -7 }
    guard case .none = builtin.storage_pop_front<Int>(&storage) else { return -8 }
    guard case .ok(_) = builtin.storage_append<Int>(&storage, 9) else { return -9 }
    guard case .some(let again) = builtin.storage_pop_front<Int>(&storage) else { return -10 }
    print(seen * 10 + again)
    return builtin.storage_count<Int>(storage)
}

// Elements with destructors move out bitwise and drop exactly once, in order.
func sarajevo() -> Int {
    var bridges = core.buffer<Izmir>(capacity: 2)
    for i in 1...5 { bridges.append(Izmir(n: i)) }
    var total = 0
    while case .some(let item) = bridges.pop() { total += item.n }
    bridges.append(Izmir(n: 60))
    for item in consume bridges { total += item.n }
    return total
}

// Over-aligned and zero-sized elements use the same stride arithmetic.
func mostar() -> Int {
    var lanes = core.buffer<simd.Vector<f64, 8>>(capacity: 1)
    for i in 0..<9 { lanes.append([f64(i); 8]) }
    var total = 0.0
    while case .some(let v) = lanes.pop() { total += simd.sum_lanes(v) }
    var empty = core.buffer<Prazno>(capacity: 0)
    for _ in 0..<7 { empty.append(Prazno()) }
    var popped = 0
    while case .some(_) = empty.pop() { popped += 1 }
    return Int(total) + popped
}

func main() -> Int {
    return kotor() + (sarajevo() - 75) + (mostar() - 295) + 67
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("recursive storage drop glue shares one element descriptor",
          "[storage][codegen][storage-layout]") {
    auto kotor = collection_test::compile_source(R"(
import builtin
struct Kotor { var children: Storage<Kotor> }
func main() -> Int {
    let ankara = builtin.system_allocator()
    guard case .some(let nis) = builtin.storage_allocate<Kotor>(0, ankara) else { return 1 }
    return 67
}
)");
    INFO(kotor->diagnostics.render_text(kotor->sources));
    REQUIRE(kotor->ok());
    auto edirne =
        emit_llvm(kotor->module, kotor->sources, kotor->diagnostics, {OutputKind::LLVM, 0, true});
    REQUIRE(edirne.success);
    CHECK(edirne.bytes.find("@yugo_owner_type_1 = internal constant") != std::string::npos);
    CHECK(edirne.bytes.find("@yugo_owner_type_2") == std::string::npos);
}

TEST_CASE("buffer append and pop make no runtime call until the storage grows",
          "[collections][storage][codegen]") {
    auto c = collection_test::compile_source(R"(
import core
@export("C", name: "doldur") func doldur(_ n: Int) -> Int {
    var bridges = core.buffer<Int>(capacity: n)
    for i in 0..<n { bridges.append(i) }
    var total = 0
    while case .some(let value) = bridges.pop() { total = total &+ value }
    return total
}
func main() -> Int { return doldur(67) - 2144 }
)",
                                             true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        INFO(optimization);
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::LLVM, optimization, true});
        REQUIRE(emitted.success);
        auto ir = emitted.bytes;
        CHECK(ir.find("call i8 @_yugo_rt_storage_pop(") == std::string::npos);
        CHECK(ir.find("call i8 @_yugo_rt_storage_pop_front(") == std::string::npos);
        CHECK(ir.find("@_yugo_rt_storage_append(") != std::string::npos);
        if (optimization == 0) {
            CHECK(ir.find("declare i8 @_yugo_rt_storage_append(ptr, ptr, ptr) #") !=
                  std::string::npos);
        } else {
            auto body = function_ir(ir, "doldur");
            REQUIRE_FALSE(body.empty());
            CHECK(body.find("_yugo_rt_storage_pop") == std::string::npos);
        }
    }
}
#endif

TEST_CASE("storage truncate and byte append keep the runtime's rules",
          "[collections][storage][native]") {
    collection_test::execute(R"(
import builtin
import core

struct Izmir {
    let n: Int
    deinit { print(self.n) }
}

// Truncation destroys the tail last to first, ignores a longer count, refuses a negative
// one and resets begin when it empties the storage.
func ohrid() -> Int {
    let allocator = builtin.system_allocator()
    guard case .some(var storage) = builtin.storage_allocate<Izmir>(6, allocator) else {
        return -1
    }
    for i in 1...6 {
        guard case .ok(_) = builtin.storage_append<Izmir>(&storage, Izmir(n: i)) else {
            return -2
        }
    }
    guard case .some(let first) = builtin.storage_pop_front<Izmir>(&storage) else { return -3 }
    drop(first)
    if builtin.storage_truncate<Izmir>(&storage, -1) { return -4 }
    if !builtin.storage_truncate<Izmir>(&storage, 67) { return -5 }
    if !builtin.storage_truncate<Izmir>(&storage, 2) { return -6 }
    var seen = 0
    let kept = builtin.storage_read<Izmir>(storage)
    for i in 0..<kept.count { seen = seen * 10 + kept[i].n }
    if !builtin.storage_truncate<Izmir>(&storage, 0) { return -7 }
    // With begin back at 0, six appends fit without compacting.
    for i in 7...12 {
        guard case .ok(_) = builtin.storage_append<Izmir>(&storage, Izmir(n: i)) else {
            return -8
        }
    }
    let refilled = builtin.storage_read<Izmir>(storage)
    seen = seen * 100 + refilled[0].n * 10 + refilled[5].n % 10
    print(seen)
    return builtin.storage_count<Izmir>(storage)
}

// Bytes without drop glue truncate inline.
func prizren() -> Int {
    var bytes = core.buffer<u8>(capacity: 4)
    for i in 0..<4 { bytes.append(u8(i + 1)) }
    var total = 0
    let allocator = builtin.system_allocator()
    guard case .some(var storage) = builtin.storage_allocate<u8>(4, allocator) else { return -1 }
    for i in 0..<4 {
        guard case .ok(_) = builtin.storage_append<u8>(&storage, u8(i + 5)) else { return -2 }
    }
    guard case .some(let front) = builtin.storage_pop_front<u8>(&storage) else { return -3 }
    if !builtin.storage_truncate<u8>(&storage, 1) { return -4 }
    let rest = builtin.storage_read<u8>(storage)
    total = Int(front) * 10 + Int(rest[0])
    if !builtin.storage_truncate<u8>(&storage, 0) { return -5 }
    for i in 0..<4 {
        guard case .ok(_) = builtin.storage_append<u8>(&storage, u8(i)) else { return -6 }
    }
    return total + builtin.storage_count<u8>(storage) + bytes.count()
}

// Byte appends are all or nothing, compact like append when the tail is short, and read
// sliced spans from their offset.
func bitola() -> Int {
    let allocator = builtin.system_allocator()
    guard case .some(var storage) = builtin.storage_allocate<u8>(8, allocator) else { return -1 }
    let first: [u8; 5] = [1, 2, 3, 4, 5]
    if !builtin.storage_append_bytes(&storage, core.read_span(first)) { return -2 }
    guard case .some(_) = builtin.storage_pop_front<u8>(&storage) else { return -3 }
    guard case .some(_) = builtin.storage_pop_front<u8>(&storage) else { return -4 }
    let second: [u8; 6] = [9, 6, 7, 8, 9, 0]
    let view = core.read_span(second)
    // begin 2, count 3: five more fit only after compacting.
    if !builtin.storage_append_bytes(&storage, builtin.slice_read<u8>(view, 1, 5)) { return -5 }
    if builtin.storage_append_bytes(&storage, builtin.slice_read<u8>(view, 0, 1)) { return -6 }
    if !builtin.storage_append_bytes(&storage, builtin.slice_read<u8>(view, 6, 0)) { return -7 }
    var seen = 0
    for byte in builtin.storage_read<u8>(storage) { seen = seen * 10 + Int(byte) }
    print(seen)
    return builtin.storage_count<u8>(storage)
}

func main() -> Int {
    return ohrid() + (prizren() - 64) + (bitola() - 8) + 61
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("byte append copies in one memcpy and plain truncation calls no runtime",
          "[collections][storage][codegen]") {
    auto c = collection_test::compile_source(R"(
import builtin
import core
struct Izmir {
    let n: Int
    deinit { print(self.n) }
}
@export("C", name: "kopiraj") func kopiraj(_ n: Int) -> Int {
    let allocator = builtin.system_allocator()
    guard case .some(var storage) = builtin.storage_allocate<u8>(n, allocator) else { return -1 }
    let bytes: [u8; 4] = [6, 7, 6, 7]
    // A length known only at run time keeps the copy a memcpy at O2.
    let part = builtin.slice_read<u8>(core.read_span(bytes), 0, 1 + n % 4)
    while builtin.storage_append_bytes(&storage, part) {}
    let full = builtin.storage_count<u8>(storage)
    if !builtin.storage_truncate<u8>(&storage, 1) { return -2 }
    return full + builtin.storage_count<u8>(storage)
}
@export("C", name: "kes") func kes(_ n: Int) -> Int {
    var bridges = core.buffer<Izmir>(capacity: n)
    for i in 0..<n { bridges.append(Izmir(n: i)) }
    bridges.truncate(count: 1)
    return bridges.count()
}
func main() -> Int { return kopiraj(67) + kes(2) - 66 }
)",
                                             true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        INFO(optimization);
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::LLVM, optimization, true});
        REQUIRE(emitted.success);
        auto copy = function_ir(emitted.bytes, "kopiraj");
        REQUIRE_FALSE(copy.empty());
        CHECK(copy.find("@llvm.memcpy") != std::string::npos);
        CHECK(copy.find("@_yugo_rt_storage_append_bytes(") != std::string::npos);
        CHECK(copy.find("@_yugo_rt_storage_truncate(") == std::string::npos);
        CHECK(emitted.bytes.find("@_yugo_rt_storage_truncate(") != std::string::npos);
    }
}
#endif

TEST_CASE("uninitialized extension adds slots in one step and keeps the runtime's rules",
          "[collections][storage][native]") {
    collection_test::execute(R"(
import builtin
import core

func main() -> Int {
    let allocator = builtin.system_allocator()
    guard case .some(var slots) = builtin.storage_allocate<Uninit<Int>>(4, allocator) else {
        return 1
    }
    if !builtin.storage_extend_uninit<Int>(&slots, 3) { return 2 }
    if builtin.storage_count<Uninit<Int>>(slots) != 3 { return 3 }
    unsafe {
        let view = builtin.storage_write<Uninit<Int>>(&slots)
        builtin.raw_initialize<Int>(builtin.raw_cast<Uninit<Int>, Int>(&view[1]), 60)
        builtin.raw_initialize<Int>(builtin.raw_cast<Uninit<Int>, Int>(&view[2]), 7)
    }
    guard case .some(_) = builtin.storage_pop_front<Uninit<Int>>(&slots) else { return 4 }
    // begin 1, count 2: two more fit only after compacting, which keeps the written slots.
    if !builtin.storage_extend_uninit<Int>(&slots, 2) { return 5 }
    if builtin.storage_extend_uninit<Int>(&slots, 1) { return 6 }
    if builtin.storage_extend_uninit<Int>(&slots, -1) { return 7 }
    if !builtin.storage_extend_uninit<Int>(&slots, 0) { return 8 }
    var total = 0
    unsafe {
        let view = builtin.storage_read<Uninit<Int>>(slots)
        total = builtin.raw_read_copy<Int>(builtin.raw_cast_const<Uninit<Int>, Int>(&view[0])) +
                builtin.raw_read_copy<Int>(builtin.raw_cast_const<Uninit<Int>, Int>(&view[1]))
    }
    // A Columns, HashMap and Deque are made on these slots.
    var sarajevo = core.columns<Prenos>(capacity: 300)
    sarajevo.append(Prenos(a: 1, b: 2))
    return total + builtin.storage_count<Uninit<Int>>(slots) - 4 + sarajevo.count() - 1
}
struct Prenos: core.Columnar {
    var a: Int
    var b: u8
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("collection slots are made in one step", "[collections][storage][codegen]") {
    auto c = collection_test::compile_source(R"(
import builtin
import core
struct Prenos: core.Columnar {
    var a: Int
    var b: u8
}
@export("C", name: "napravi") func napravi(_ n: Int) -> Int {
    let sarajevo = core.columns<Prenos>(capacity: n)
    return sarajevo.capacity()
}
func main() -> Int { return napravi(67) }
)",
                                             true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        INFO(optimization);
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::LLVM, optimization, true});
        REQUIRE(emitted.success);
        const auto& ir = emitted.bytes;
        CHECK(ir.find("@_yugo_rt_storage_extend_uninit(") != std::string::npos);
        if (optimization == 0) {
            auto begin = ir.find("_core_try_collection_slots_");
            REQUIRE(begin != std::string::npos);
            begin = ir.rfind("\ndefine ", begin);
            auto body = ir.substr(begin, ir.find("\n}\n", begin) - begin);
            INFO(body);
            CHECK(body.find("_core_Buffer_append_") == std::string::npos);
            CHECK(body.find("_core_Buffer_try_append_") == std::string::npos);
        }
    }
}
#endif

TEST_CASE("a storage cannot append a view of its own bytes", "[collections][storage][borrow]") {
    auto c = collection_test::compile_source(R"(
import builtin
func main() -> Int {
    let allocator = builtin.system_allocator()
    guard case .some(var carsija) = builtin.storage_allocate<u8>(67, allocator) else { return 1 }
    guard case .ok(_) = builtin.storage_append<u8>(&carsija, 67) else { return 2 }
    let own = builtin.storage_read<u8>(carsija)
    if builtin.storage_append_bytes(&carsija, own) { return 67 }
    return 3
}
)");
    auto text = c->diagnostics.render_text(c->sources);
    INFO(text);
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0211");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("optimized loops are aligned to 32-byte fetch blocks", "[native][codegen]") {
    auto c = collection_test::compile_source(R"(
@export("C", name: "topla") func topla(_ n: Int) -> Int {
    var total = 0
    var i = 0
    while i < n {
        total = (total ^ i) &* 67
        i += 1
    }
    return total
}
func main() -> Int { return topla(1) + 67 }
)",
                                             true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto assembly = [&](unsigned optimization) {
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Assembly, optimization, true});
        REQUIRE(emitted.success);
        return emitted.bytes;
    };
    CHECK(assembly(2).find(".p2align\t5") != std::string::npos);
    CHECK(assembly(0).find(".p2align\t5") == std::string::npos);
}
#endif
