#include "concurrency_support.h"

using namespace yugo;
using namespace yugo::concurrency_test;

TEST_CASE("locks, condition variables and parkers coordinate threads",
          "[concurrency][sync]") {
    execute(R"(
import core
import sync
func main() -> Int {
    let counter = sync.lock(60)
    let seven = counter.with({ [] consuming (n: inout Int) -> Int in
        n += 7
        return n })
    assert(seven == 67)
    let workers = core.scoped_spawn({ [c = borrow counter] consuming () -> Int in
        for index in 0..<200 {
            c.pointee.with({ [] consuming (n: inout Int) -> () in n += 1; return () })
        }
        return 0 })
    for index in 0..<200 {
        counter.with({ [] consuming (n: inout Int) -> () in n -= 1; return () })
    }
    core.join_scoped(consume workers)
    switch counter.try_with({ [] consuming (n: inout Int) -> Int in return n }) {
    case .ok(let value): assert(value == 67)
    case .err(let body): return 0
    }
    var owned = sync.lock(1)
    owned.value_mut().pointee = 2
    let izmit = core.mutex(0)
    let ready = sync.condvar()
    let token = sync.parker()
    let producer = core.scoped_spawn({ [m = borrow izmit, c = borrow ready, p = borrow token] consuming () -> Int in
        for step in 0..<5 {
            let held = core.lock_mutex(m.pointee)
            held.pointee += 1
            drop(held)
            c.pointee.notify_all()
        }
        p.pointee.unpark()
        return 0 })
    var predicate = { [] mutating (value: borrowing Int) -> Bool in return value < 5 }
    let held = core.lock_mutex(izmit)
    let done = ready.wait_while(consume held, izmit, &predicate)
    let value = done.pointee
    drop(done)
    token.park()
    core.join_scoped(consume producer)
    assert(!token.park_timeout(nanoseconds: 1000))
    token.unpark()
    assert(token.park_timeout(nanoseconds: 1000))
    let again = core.lock_mutex(izmit)
    let (back, expired) = ready.wait_timeout(consume again, izmit, nanoseconds: 1000)
    assert(expired)
    return value + back.pointee + 57
}
)");
}

TEST_CASE("once cells, reader-writer locks, wait groups and barriers",
          "[concurrency][sync]") {
    execute(R"(
import core
import sync
struct Kars { let n: Int; deinit { print(self.n) } }
func main() -> Int {
    let gate = sync.once()
    var runs = 0
    assert(gate.call({ [r = inout runs] consuming () -> () in r.pointee += 1; return () }))
    assert(!gate.call({ [r = inout runs] consuming () -> () in r.pointee += 10; return () }))
    assert(runs == 1 && gate.is_completed())
    let cell = sync.once_cell<Int>()
    switch cell.get() {
    case .some(let early): return 0
    case .none: print(0)
    }
    let first = cell.get_or_init({ [] consuming () -> Int in return 60 })
    switch cell.set(5) {
    case .ok(let unit): return 0
    case .err(let rejected): assert(rejected == 5)
    }
    if true {
        let owned = sync.once_cell<Kars>()
        switch owned.set(Kars(n: 3)) {
        case .ok(let unit): print(1)
        case .err(let rejected): return 0
        }
    }
    let table = sync.rw_lock(4)
    let group = sync.wait_group()
    group.add(2)
    let reader = core.scoped_spawn({ [t = borrow table, g = borrow group] consuming () -> Int in
        let seen = t.pointee.read({ [] consuming (v: borrowing Int) -> Int in return v })
        g.pointee.done()
        return seen })
    let writer = core.scoped_spawn({ [t = borrow table, g = borrow group] consuming () -> Int in
        t.pointee.write({ [] consuming (v: inout Int) -> () in v += 3; return () })
        g.pointee.done()
        return 0 })
    group.wait()
    let observed = core.join_scoped(consume reader)
    core.join_scoped(consume writer)
    assert(observed == 4 || observed == 7)
    let fence = sync.barrier(count: 3)
    let a = core.scoped_spawn({ [b = borrow fence] consuming () -> Int in
        if b.pointee.arrive() { return 1 }
        return 0 })
    let b = core.scoped_spawn({ [b = borrow fence] consuming () -> Int in
        if b.pointee.arrive() { return 1 }
        return 0 })
    var leaders = 0
    if fence.arrive() { leaders += 1 }
    leaders += core.join_scoped(consume a) + core.join_scoped(consume b)
    assert(leaders == 1)
    return first.pointee + table.read({ [] consuming (v: borrowing Int) -> Int in return v })
}
)",
            {67, "0\n1\n3\n"});
}

TEST_CASE("channels deliver in order, disconnect and preserve ownership",
          "[concurrency][channels]") {
    execute(R"(
import core
import sync
struct Bolu { let n: Int; deinit { print(self.n) } }
func producer(_ tx: sync.Sender<Int>) -> Int {
    for index in 0..<50 {
        switch tx.send(index) {
        case .ok(let unit): {}
        case .err(let value): return 0
        }
    }
    return 1
}
func main() -> Int {
    let (tx, rx) = sync.channel<Int>(capacity: 4)
    let a = core.spawn<sync.Sender<Int>, Int>(producer, tx.clone())
    let b = core.spawn<sync.Sender<Int>, Int>(producer, tx.clone())
    drop(tx)
    var total = 0
    var count = 0
    var open = true
    while open {
        switch rx.recv() {
        case .some(let value):
            total += value
            count += 1
        case .none: open = false
        }
    }
    assert(core.join(consume a) + core.join(consume b) == 2)
    assert(count == 100 && total == 2450)
    let (ltx, lrx) = sync.unbounded_channel<Bolu>()
    ltx.send(Bolu(n: 3))
    ltx.send(Bolu(n: 4))
    switch lrx.try_recv() {
    case .some(let first): assert(first.n == 3)
    case .none: return 0
    }
    drop(lrx)
    switch ltx.send(Bolu(n: 5)) {
    case .ok(let unit): return 0
    case .err(let back): assert(back.n == 5)
    }
    let (ttx, trx) = sync.channel<Int>(capacity: 1)
    switch trx.recv_timeout(nanoseconds: 1000) {
    case .some(let v): return 0
    case .none: print(6)
    }
    switch ttx.try_send(1) {
    case .ok(let unit): {}
    case .err(let v): return 0
    }
    switch ttx.try_send(2) {
    case .ok(let unit): return 0
    case .err(let v): assert(v == 2)
    }
    let extra = trx.clone()
    ttx.close()
    switch extra.recv() {
    case .some(let v): assert(v == 1)
    case .none: return 0
    }
    switch trx.recv() {
    case .some(let v): return 0
    case .none: return 67
    }
}
)",
            {67, "3\n5\n6\n4\n"});
}

TEST_CASE("thread pools run owned jobs and parallel_for fills disjoint chunks",
          "[concurrency][pool]") {
    execute(R"(
import core
import sync
func main() -> Int {
    var values = [0; 1000]
    let scale = 2
    let fill = { [scale = scale] (chunk: WriteSpan<Int>, offset: Int) -> () in
        for index in 0..<chunk.count { chunk[index] = (offset + index) * scale }
        return () }
    sync.parallel_for(core.write_span(&values), grain: 50, fill)
    var total = 0
    for index in 0..<1000 { total += values[index] }
    assert(total == 999000)
    let hits = sync.shared(sync.atomic(0))
    if true {
        let pool = sync.thread_pool(threads: 3)
        assert(pool.threads() == 3)
        for job in 0..<20 {
            pool.execute({ [h = hits] consuming () -> () in
                h.pointee.fetch_add(1, ordering: .relaxed)
                return () })
        }
    }
    return hits.pointee.load(ordering: .relaxed) + 47
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("sync primitives stay correct under repeated native contention",
          "[concurrency][sync][native]") {
    auto c = compile(R"(
import core
import sync
func main() -> Int {
    let total = sync.lock(0)
    let table = sync.rw_lock(0)
    let (tx, rx) = sync.channel<Int>(capacity: 2)
    let hits = sync.atomic(0)
    let a = core.scoped_spawn({ [t = borrow total, r = borrow table, s = tx.clone(), h = borrow hits] consuming () -> Int in
        for index in 0..<500 {
            t.pointee.with({ [] consuming (n: inout Int) -> () in n += 1; return () })
            r.pointee.write({ [] consuming (n: inout Int) -> () in n += 2; return () })
            s.send(1)
            h.pointee.fetch_add(1, ordering: .relaxed)
        }
        return 0 })
    let b = core.scoped_spawn({ [t = borrow total, r = borrow table, s = consume tx] consuming () -> Int in
        for index in 0..<500 {
            t.pointee.with({ [] consuming (n: inout Int) -> () in n += 1; return () })
            let seen = r.pointee.read({ [] consuming (n: borrowing Int) -> Int in return n })
            assert(seen % 2 == 0)
            s.send(1)
        }
        return 0 })
    var received = 0
    var open = true
    while open {
        switch rx.recv() {
        case .some(let value): received += value
        case .none: open = false
        }
    }
    core.join_scoped(consume a)
    core.join_scoped(consume b)
    assert(received == 1000 && hits.load(ordering: .relaxed) == 500)
    let sum = total.with({ [] consuming (n: inout Int) -> Int in return n })
    let doubled = table.read({ [] consuming (n: borrowing Int) -> Int in return n })
    return sum + doubled - 1933
}
)",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "stress.o", binary = directory.path() / "stress";
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, true});
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked = run_process(
            {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        REQUIRE(linked.ok());
        for (int run = 0; run < 100; ++run) {
            auto result = run_process({binary.string()});
            INFO(result.err);
            REQUIRE(result.exit_code == 67);
        }
    }
}
#endif

#ifdef YUGO_HAS_LLVM
// Channels, barriers, condition variables and reader-writer locks skip the wake system call
// when no waiter is registered. Every handoff below alternates sleeping and waking, so a
// lost wakeup shows up as a hang (the run's deadline) or a wrong count.
TEST_CASE("sync wakeups reach every registered waiter under native contention",
          "[concurrency][sync][native]") {
    auto c = compile(R"(
import core
import sync
func main() -> Int {
    let (tx, rx) = sync.channel<Int>(capacity: 1)
    let received = sync.atomic(0)
    let producer_a = core.scoped_spawn({ [s = tx.clone()] consuming () -> Int in
        for index in 0..<300 { _ = s.send(1) }
        return 0 })
    let producer_b = core.scoped_spawn({ [s = tx.clone()] consuming () -> Int in
        for index in 0..<300 { _ = s.send(1) }
        return 0 })
    drop(tx)
    let consumer_a = core.scoped_spawn({ [r = rx.clone(), t = borrow received] consuming () -> Int in
        var mine = 0
        while case .some(let value) = r.recv() { mine += value }
        t.pointee.fetch_add(mine, ordering: .relaxed)
        return 0 })
    var mine = 0
    while case .some(let value) = rx.recv() { mine += value }
    received.fetch_add(mine, ordering: .relaxed)
    core.join_scoped(consume producer_a)
    core.join_scoped(consume producer_b)
    core.join_scoped(consume consumer_a)
    assert(received.load(ordering: .relaxed) == 600)

    let (quiet_tx, quiet_rx) = sync.channel<Int>(capacity: 4)
    assert(quiet_rx.recv_timeout(nanoseconds: 1000000) == .none)
    let waiting = core.scoped_spawn({ [r = quiet_rx.clone()] consuming () -> Int in
        switch r.recv() {
        case .some(let value): return value
        case .none: return 0
        }
    })
    quiet_tx.close()
    assert(core.join_scoped(consume waiting) == 0)

    let fence = sync.barrier(count: 3)
    let racer_a = core.scoped_spawn({ [b = borrow fence] consuming () -> Int in
        var led = 0
        for round in 0..<200 { if b.pointee.arrive() { led += 1 } }
        return led })
    let racer_b = core.scoped_spawn({ [b = borrow fence] consuming () -> Int in
        var led = 0
        for round in 0..<200 { if b.pointee.arrive() { led += 1 } }
        return led })
    var led = 0
    for round in 0..<200 { if fence.arrive() { led += 1 } }
    led += core.join_scoped(consume racer_a) + core.join_scoped(consume racer_b)
    assert(led == 200)

    let turn = core.mutex(0)
    let flipped = sync.condvar()
    let odd = core.scoped_spawn({ [m = borrow turn, c = borrow flipped] consuming () -> Int in
        for round in 0..<200 {
            var mine = { [] mutating (value: borrowing Int) -> Bool in return value % 2 == 0 }
            let held = c.pointee.wait_while(core.lock_mutex(m.pointee), m.pointee, &mine)
            held.pointee += 1
            drop(held)
            c.pointee.notify_all()
        }
        return 0 })
    for round in 0..<200 {
        var mine = { [] mutating (value: borrowing Int) -> Bool in return value % 2 == 1 }
        let held = flipped.wait_while(core.lock_mutex(turn), turn, &mine)
        held.pointee += 1
        drop(held)
        flipped.notify_one()
    }
    core.join_scoped(consume odd)
    let flips = core.lock_mutex(turn).pointee

    let table = sync.rw_lock(0)
    let writer = core.scoped_spawn({ [t = borrow table] consuming () -> Int in
        for round in 0..<300 { t.pointee.write({ [] consuming (v: inout Int) -> () in v += 1; return () }) }
        return 0 })
    var last = 0
    while last < 300 {
        let seen = table.read({ [] consuming (v: borrowing Int) -> Int in return v })
        assert(seen >= last)
        last = seen
    }
    core.join_scoped(consume writer)
    return flips - 400 + last - 300 + 67
}
)",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "wakeups.o", binary = directory.path() / "wakeups";
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, true});
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked =
            run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        REQUIRE(linked.ok());
        for (int run = 0; run < 50; ++run) {
            auto result = run_process({binary.string()});
            INFO(result.err);
            REQUIRE_FALSE(result.timed_out);
            REQUIRE(result.exit_code == 67);
        }
    }
}
#endif

TEST_CASE("sync misuse is diagnosed or trapped", "[concurrency][sync][diagnostics]") {
    auto izmir = first_error(R"(
import core
import sync
func main() {
    let bazen = sync.thread_pool(threads: 2)
    let saz = core.shared(67)
    bazen.parallel_for(count: 2, grain: 1, { [nota = borrow saz]
        (od: Int, kraj: Int, nit: Int) -> () in
        _ = nota.pointee.pointee
        return ()
    })
}
)");
    CHECK(izmir.code == "E0250");
    CHECK(izmir.message.find("Sync") != std::string::npos);
    auto shared = first_error(R"(
import core
import sync
func share<T: Sync>() {}
func main() { share<sync.Lock<Kutu<Int>>>() }
)");
    CHECK(shared.code.empty());
    auto rw =
        first_error("import core\nimport sync\nfunc main() { let r = sync.rw_lock(core.kutu(1)) }");
    CHECK(rw.code == "E0250");
    CHECK(rw.message.find("Sync") != std::string::npos);
    traps(R"(
import sync
func main() -> Int {
    let (tx, rx) = sync.channel<Int>(capacity: 0)
    return 0
}
)",
          "capacity of at least one");
    auto deadlock = compile(R"(
import sync
func main() -> Int {
    let lock = sync.lock(1)
    return lock.with({ [l = borrow lock] consuming (n: inout Int) -> Int in
        return l.pointee.with({ [] consuming (m: inout Int) -> Int in return m }) })
}
)");
    INFO(deadlock->diagnostics.render_text(deadlock->sources));
    REQUIRE(deadlock->ok());
    auto result = mir::interpret(deadlock->module, {}, 20000000);
    CHECK(result.error.find("deadlock") != std::string::npos);
}
