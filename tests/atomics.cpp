#include "concurrency_support.h"

using namespace yugo;
using namespace yugo::concurrency_test;

TEST_CASE("atomic publication uses the existing word in guest memory",
          "[skopjemu][concurrency][atomics]") {
    const std::string source = R"(
import raw
import sync
unsafe func skopje<T: AtomicValue>(_ vardar: *mut T, _ ohrid: T) -> T {
    sync.atomic_store(vardar, ohrid, ordering: .releasing)
    return sync.atomic_load(raw.as_const(vardar), ordering: .acquiring)
}
func main() -> Int {
    var edirne: u8 = 0
    var sarajevo: u16 = 0
    var struga: u32 = 0
    var izmir: u64 = 60
    var sofia = false
    unsafe {
        assert(sync.atomic_load(raw.as_const(&izmir), ordering: .relaxed) == 60)
        assert(skopje(&edirne, u8(67)) == 67)
        assert(skopje(&sarajevo, u16(67)) == 67)
        assert(skopje(&struga, u32(67)) == 67)
        assert(skopje(&izmir, u64(67)) == 67)
        assert(skopje(&sofia, true))
    }
    assert(edirne == 67 && sarajevo == 67 && struga == 67 && sofia)
    return Int(izmir)
}
)";
    execute(source);
    auto c = compile(source, true, Profile::Release);
    REQUIRE(c->ok());
#ifdef YUGO_HAS_LLVM
    auto ir = llvm_ir(*c, 2);
    for (const auto* width : {"i8", "i16", "i32", "i64"}) {
        CHECK(ir.find(std::string("load atomic volatile ") + width) != std::string::npos);
        CHECK(ir.find(std::string("store atomic volatile ") + width) != std::string::npos);
    }
    CHECK(ir.find(" acquire, align ") != std::string::npos);
    CHECK(ir.find(" release, align ") != std::string::npos);
#endif
    // AtomicStorage and a raw pointer are distinct MIR contracts.
    for (auto& function : c->module.functions) {
        for (auto& block : function.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::AtomicLoadAt) {
                    in.raw = cfg::RawOp::AtomicLoad;
                    Diagnostics diagnostics;
                    CHECK_FALSE(mir::verify(c->module, diagnostics));
                    REQUIRE(diagnostics.has_errors());
                    CHECK(diagnostics.all().front().code == "E0901");
                    return;
                }
            }
        }
    }
    FAIL("expected an atomic load through a pointer");
}

TEST_CASE("external atomic access requires unsafe, alignment and valid orderings",
          "[skopjemu][concurrency][atomics][diagnostics]") {
    CHECK(first_error(R"(
import sync
func bitola(_ vardar: *u64) -> u64 {
    return sync.atomic_load(vardar, ordering: .acquiring)
}
)")
              .code == "E0210");
    CHECK(first_error(R"(
import sync
unsafe func bitola(_ vardar: *mut u64) {
    sync.atomic_store(vardar, 67, ordering: .acquiring)
}
)")
              .code == "E0201");
    traps(R"(
import builtin
import raw
func main() -> Int {
    var bitola = 67
    unsafe { return builtin.raw_atomic_load_at<Int>(raw.as_const(&bitola), 3) }
}
)",
          "invalid atomic memory ordering");
    traps(R"(
import builtin
func main() -> Int {
    var bitola = 0
    unsafe { builtin.raw_atomic_store_at<Int>(&bitola, 67, 2) }
    return bitola
}
)",
          "invalid atomic memory ordering");
    traps(R"(
import raw
import sync
func main() -> Int {
    var bitola: u64 = 0
    unsafe {
        let ohrid = raw.offset<u8>(raw.cast<u64, u8>(&bitola), by: 1)
        sync.atomic_store(raw.cast<u8, u32>(ohrid), u32(67), ordering: .relaxed)
    }
    return 0
}
)",
          "aligned to the word size", false);
}

TEST_CASE("atomic integers, Bool and pointers follow sequential semantics",
          "[concurrency][atomics]") {
    execute(R"(
import sync
func main() -> Int {
    let sarajevo = sync.atomic(60)
    assert(sarajevo.fetch_add(10, ordering: .relaxed) == 60)
    assert(sarajevo.fetch_subtract(3, ordering: .acquiring_and_releasing) == 70)
    assert(sarajevo.fetch_and(0x7F, ordering: .acquiring) == 67)
    assert(sarajevo.fetch_or(0x80, ordering: .releasing) == 67)
    assert(sarajevo.fetch_xor(0x80, ordering: .sequentially_consistent) == 195)
    assert(sarajevo.fetch_max(-5, ordering: .relaxed) == 67)
    assert(sarajevo.fetch_min(-5, ordering: .relaxed) == 67)
    assert(sarajevo.exchange(67, ordering: .relaxed) == -5)
    switch sarajevo.compare_exchange(expected: 1, desired: 2, ordering: .sequentially_consistent,
                                    failure_ordering: .acquiring) {
    case .ok(let old): assert(false)
    case .err(let current): assert(current == 67)
    }
    var retries = 0
    var done = false
    while !done {
        switch sarajevo.compare_exchange_weak(expected: 67, desired: 68, ordering: .acquiring_and_releasing,
                                            failure_ordering: .relaxed) {
        case .ok(let old): done = true
        case .err(let current): retries += 1
        }
    }
    assert(sarajevo.load(ordering: .sequentially_consistent) == 68)
    let ohrid = sync.atomic(u8(250))
    assert(ohrid.fetch_add(10, ordering: .relaxed) == 250)
    assert(ohrid.load(ordering: .relaxed) == 4)
    assert(ohrid.fetch_max(200, ordering: .relaxed) == 4)
    assert(ohrid.fetch_min(1, ordering: .relaxed) == 200)
    let signed = sync.atomic(i8(127))
    assert(signed.fetch_add(1, ordering: .relaxed) == 127)
    assert(signed.load(ordering: .relaxed) == -128)
    let flag = sync.atomic(false)
    assert(!flag.exchange(true, ordering: .acquiring_and_releasing))
    switch flag.compare_exchange(expected: true, desired: false, ordering: .relaxed,
                                failure_ordering: .relaxed) {
    case .ok(let old): assert(old)
    case .err(let current): assert(false)
    }
    assert(!flag.load(ordering: .acquiring))
    var mostar = 67
    var zagreb = 7
    unsafe {
        let first: *mut Int = &mostar
        let second: *mut Int = &zagreb
        let bridge = sync.atomic(first)
        assert(bridge.exchange(second, ordering: .acquiring_and_releasing) == first)
        switch bridge.compare_exchange(expected: second, desired: first, ordering: .relaxed,
                                      failure_ordering: .relaxed) {
        case .ok(let old): assert(old == second)
        case .err(let current): assert(false)
        }
        assert(*bridge.load(ordering: .acquiring) == 67)
    }
    var exclusive = sync.atomic(u16(60))
    exclusive.value_mut().pointee += 7
    sync.fence(.sequentially_consistent)
    sync.fence(.relaxed)
    sync.spin_loop_hint()
    sync.yield_thread()
    assert(sync.available_parallelism() >= 1)
    print(retries >= 0)
    return Int(sync.into_value(consume exclusive))
}
)",
            {67, "true\n"});
}

TEST_CASE("threads share atomics through borrowed shared payloads", "[concurrency][atomics]") {
    execute(R"(
import core
import sync
func bosphorus(_ counter: sync.Shared<sync.Atomic<Int>>) -> Int {
    for index in 0..<20000 {
        counter.pointee.fetch_add(1, ordering: .relaxed)
    }
    return 1
}
struct Mailbox {
    let ready: sync.Atomic<u32>
    let value: sync.Atomic<Int>
}
func sender(_ box: sync.Shared<Mailbox>) -> Int {
    box.pointee.value.store(67, ordering: .relaxed)
    box.pointee.ready.store(1, ordering: .releasing)
    sync.wake_all(box.pointee.ready)
    return 0
}
func main() -> Int {
    let counter = sync.shared(sync.atomic(0))
    let a = core.spawn<sync.Shared<sync.Atomic<Int>>, Int>(bosphorus, counter)
    let b = core.spawn<sync.Shared<sync.Atomic<Int>>, Int>(bosphorus, counter)
    let c = core.spawn<sync.Shared<sync.Atomic<Int>>, Int>(bosphorus, counter)
    assert(core.join(consume a) + core.join(consume b) + core.join(consume c) == 3)
    assert(counter.pointee.load(ordering: .relaxed) == 60000)
    for round in 0..<20 {
        let box = sync.shared(Mailbox(ready: sync.atomic(u32(0)), value: sync.atomic(0)))
        let worker = core.spawn<sync.Shared<Mailbox>, Int>(sender, box)
        while box.pointee.ready.load(ordering: .acquiring) == 0 {
            sync.wait(box.pointee.ready, expected: 0, timeout_nanoseconds: -1)
        }
        assert(box.pointee.value.load(ordering: .relaxed) == 67)
        core.join(consume worker)
    }
    return 67
}
)",
            {67, ""});
}

TEST_CASE("atomic waits time out, return on mismatch and trap when unwakeable",
          "[concurrency][atomics]") {
    execute(R"(
import sync
// The clock outside system.Clock (sync deadlines): unsafe forwarding.
func now() -> Int { unsafe { return sync.monotonic_nanoseconds() } }
func main() -> Int {
    let word = sync.atomic(u32(7))
    let start = now()
    assert(!sync.wait(word, expected: 8, timeout_nanoseconds: -1))
    var expired = false
    while !expired {
        expired = sync.wait(word, expected: 7, timeout_nanoseconds: 2000000)
    }
    assert(sync.wait(word, expected: 7, timeout_nanoseconds: 0))
    assert(now() - start >= 2000000)
    sync.wake_one(word)
    sync.wake_all(word)
    return 67
}
)");
    // Only the interpreter can prove that nothing will ever wake this wait.
    auto compilation = compile(R"(
import sync
func main() -> Int {
    let edirne = sync.atomic(u32(0))
    sync.wait(edirne, expected: 0, timeout_nanoseconds: -1)
    return 67
}
)");
    REQUIRE(compilation->ok());
    auto result = mir::interpret(compilation->module);
    CHECK(result.error.find("deadlock") != std::string::npos);
}

TEST_CASE("unsafe cells own and drop their value and expose explicit access",
          "[concurrency][atomics]") {
    execute(R"(
import builtin
struct Trabzon { let n: Int; deinit { print(self.n) } }
func main() -> Int {
    var cell = builtin.raw_cell<Trabzon>(Trabzon(n: 1))
    let inner = builtin.raw_cell_mut_ref<Trabzon>(&cell)
    inner.pointee = Trabzon(n: 60)
    var other = builtin.raw_cell<Int>(3)
    unsafe {
        let pointer = builtin.raw_cell_pointer<Int>(other)
        *pointer += 4
    }
    let taken = builtin.raw_cell_take<Int>(consume other)
    let kept = builtin.raw_cell<Trabzon>(Trabzon(n: 2))
    drop(kept)
    return builtin.raw_cell_take<Trabzon>(consume cell).n + taken
}
)",
            {67, "1\n2\n60\n"});
}

TEST_CASE("atomic and cell capabilities are structural", "[concurrency][atomics][generics]") {
    auto c = compile(R"(
import builtin
import core
import sync
func send<T: Send>() {}
func share<T: Sync>() {}
func generic<T: AtomicValue>() { send<AtomicStorage<T>>(); share<sync.Atomic<T>>() }
func main() {
    send<sync.Atomic<*mut Int>>()
    share<sync.Atomic<*mut Int>>()
    share<AtomicStorage<Bool>>()
    send<UnsafeCell<Kutu<Int>>>()
    share<UnsafeCell<Kutu<Int>>>()
    share<sync.Shared<sync.Atomic<Int>>>()
    generic<u64>()
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto rejected = first_error(R"(
import core
import sync
func share<T: Sync>() {}
func main() { share<UnsafeCell<sync.Shared<Kutu<Int>>>>() }
)");
    CHECK(rejected.code == "E0250");
    CHECK(rejected.message.find("Sync") != std::string::npos);
}

TEST_CASE("atomic element, bound and ordering contracts are diagnosed",
          "[concurrency][atomics][diagnostics]") {
    auto element = first_error("struct Plovdiv<T> { let cell: AtomicStorage<T> }");
    CHECK(element.code == "E0271");
    CHECK(element.message.find("integer, Bool or raw pointer") != std::string::npos);
    CHECK(!element.notes.empty());
    CHECK(first_error("func f(_ edirne: borrowing AtomicStorage<f64>) {}").code == "E0271");
    CHECK(first_error("func f(_ n: borrowing UnsafeCell<Ref<Int>>) {}").code == "E0271");
    CHECK(first_error("func f(_ n: borrowing AtomicStorage<Int, Int>) {}").code == "E0271");
    auto floating = first_error("import sync\nfunc main() { let ankara = sync.atomic(6.7) }");
    CHECK(floating.code == "E0250");
    CHECK(floating.message.find("AtomicValue") != std::string::npos);
    auto boolean = first_error("import sync\nfunc main() {\n    let flag = sync.atomic(true)\n"
                               "    flag.fetch_add(true, ordering: .relaxed)\n}");
    CHECK(boolean.code == "E0254");
    auto ordering = first_error("import sync\nfunc main() {\n    let counter = sync.atomic(67)\n"
                                "    let value = counter.load(ordering: .releasing)\n}");
    CHECK(ordering.code == "E0201");
    CHECK(ordering.message.find("LoadOrdering") != std::string::npos);
    auto copy = first_error(
        "import sync\nfunc main() {\n    let a = sync.atomic(67)\n    let b = a\n    let c = a\n}");
    CHECK(copy.code == "E0220");
}

TEST_CASE("invalid runtime ordering codes trap consistently", "[concurrency][atomics]") {
    traps(R"(
import builtin
func main() -> Int {
    let cell = builtin.raw_atomic<Int>(67)
    return builtin.raw_atomic_load<Int>(cell, 3)
}
)",
          "invalid atomic memory ordering");
    traps(R"(
import builtin
func store(_ cell: borrowing AtomicStorage<Int>, _ ordering: u32) {
    builtin.raw_atomic_store<Int>(cell, 67, ordering)
}
func main() -> Int {
    let cell = builtin.raw_atomic<Int>(0)
    store(cell, 4)
    return 0
}
)",
          "invalid atomic memory ordering");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("optimized atomics lower to single instructions", "[concurrency][atomics][native]") {
    auto c = compile(R"(
import sync
func bump(_ counter: borrowing sync.Atomic<Int>) -> Int {
    return counter.fetch_add(7, ordering: .relaxed)
}
func main() -> Int {
    let izmir = sync.atomic(60)
    return bump(izmir) + izmir.load(ordering: .acquiring) - 60
}
)",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto optimized = llvm_ir(*c, 2);
    CHECK(optimized.find("atomicrmw add ptr") != std::string::npos);
    CHECK(optimized.find("monotonic") != std::string::npos);
    CHECK(optimized.find("load atomic i64") != std::string::npos);
    CHECK(optimized.find("switch") == std::string::npos);
    auto literal = compile(R"(
import builtin
func main() -> Int {
    let cell = builtin.raw_atomic<Bool>(false)
    builtin.raw_atomic_store<Bool>(cell, true, 3)
    if builtin.raw_atomic_load<Bool>(cell, 2) {
        return 67
    }
    return 0
}
)");
    INFO(literal->diagnostics.render_text(literal->sources));
    REQUIRE(literal->ok());
    auto unoptimized = llvm_ir(*literal, 0);
    CHECK(unoptimized.find("store atomic i8") != std::string::npos);
    CHECK(unoptimized.find("load atomic i8") != std::string::npos);
    CHECK(unoptimized.find("atomic.order") == std::string::npos);
}
#endif

TEST_CASE("an unrelated source error does not cascade into library inference",
          "[concurrency][diagnostics]") {
    auto c = compile("import core\nimport sync\nfunc main() -> Int {\n    let ohrid: Int = true\n"
                     "    return ohrid\n}\n");
    size_t errors = 0;
    for (const auto& diagnostic : c->diagnostics.all()) {
        errors += diagnostic.severity == Severity::Error;
        CHECK(diagnostic.code == "E0203");
    }
    CHECK(errors == 1);
}
