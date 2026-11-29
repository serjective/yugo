#include "concurrency_support.h"

using namespace yugo;
using namespace yugo::concurrency_test;

TEST_CASE("executors run spawned futures on worker threads", "[async][executors]") {
    execute(R"(
import core
import task
async func square(_ n: Int) -> Int {
    await task.yield_now()
    return n * n
}
func main() -> Int {
    let pool = task.executor(threads: 2)
    assert(pool.threads() == 2)
    let a = pool.spawn(square(7))
    let b = pool.spawn(square(3))
    var total = 0
    switch task.block_on(consume a) {
    case .some(let x): total += x
    case .none: return 0
    }
    switch task.block_on(consume b) {
    case .some(let y): total += y
    case .none: return 0
    }
    // Many short tasks; detached handles keep their tasks running.
    var handles = core.buffer<task.JoinHandle<Int>>(capacity: 64)
    for index in 0..<64 {
        handles.append(pool.spawn(square(index)))
    }
    var sum = 0
    var joining = true
    while joining {
        switch handles.pop() {
        case .some(let handle):
            switch task.block_on(consume handle) {
            case .some(let value): sum += value
            case .none: return 0
            }
        case .none: joining = false
        }
    }
    assert(sum == 85344)
    let detached = pool.spawn(square(5))
    drop(detached)
    return total + 9
}
)");
}

TEST_CASE("join handles abort tasks and report completion", "[async][executors]") {
    execute(R"(
import core
import task
struct Kars { let n: Int; deinit { print(self.n) } }
async func forever(_ guardian: Kars) -> Int {
    await task.sleep(nanoseconds: 60000000000)
    return guardian.n
}
async func quick() -> Int {
    return 67
}
func main() -> Int {
    let pool = task.executor(threads: 1)
    let stuck = pool.spawn(forever(Kars(n: 3)))
    stuck.abort()
    switch task.block_on(consume stuck) {
    case .some(let never): return 0
    case .none: print(4)
    }
    let done = pool.spawn(quick())
    var result = 0
    switch task.block_on(consume done) {
    case .some(let value): result = value
    case .none: return 0
    }
    return result
}
)",
            {67, "3\n4\n"});
}

TEST_CASE("local executors run non-Send futures on the calling thread", "[async][executors]") {
    execute(R"(
import core
import task
async func tick(_ log: Shared<Kutu<Int>>, _ step: Int, _ rounds: Int) {
    for index in 0..<rounds {
        await task.yield_now()
        let held = core.write_kutu<Int>(log.pointee)
        held.pointee = held.pointee * 10 + step
    }
}
func main() -> Int {
    let log = core.shared(core.kutu<Int>(0))
    var local = task.local_executor()
    local.spawn(tick(log, 1, 2))
    local.spawn(tick(log, 2, 1))
    local.run()
    drop(local)
    let seen = core.read_kutu<Int>(log.pointee)
    print(seen.pointee)
    return 67
}
)",
            {67, "121\n"});
}

TEST_CASE("async channels deliver in order and disconnect", "[async][channels]") {
    execute(R"(
import core
import task
async func producer(_ tx: task.Sender<Int>, _ base: Int) -> Int {
    for index in 0..<10 {
        switch await tx.send(base + index) {
        case .ok(let unit): {}
        case .err(let value): return 0
        }
    }
    return 1
}
async func consumer(_ rx: task.Receiver<Int>) -> Int {
    var total = 0
    var open = true
    while open {
        switch await rx.recv() {
        case .some(let value): total += value
        case .none: open = false
        }
    }
    return total
}
func main() -> Int {
    let pool = task.executor(threads: 3)
    let (tx, rx) = task.channel<Int>(capacity: 2)
    let p1 = pool.spawn(producer(tx.clone(), 0))
    let p2 = pool.spawn(producer(tx.clone(), 100))
    drop(tx)
    let c = pool.spawn(consumer(consume rx))
    var total = 0
    switch task.block_on(consume c) {
    case .some(let sum): total = sum
    case .none: return 0
    }
    assert(total == 1090)
    let (utx, urx) = task.unbounded_channel<Int>()
    for index in 0..<5 {
        switch utx.try_send(index) {
        case .ok(let unit): {}
        case .err(let value): return 0
        }
    }
    utx.close()
    switch utx.try_send(9) {
    case .ok(let unit): return 0
    case .err(let back): assert(back == 9)
    }
    var drained = 0
    var open = true
    while open {
        switch urx.try_recv() {
        case .some(let value): drained += value
        case .none: open = false
        }
    }
    assert(drained == 10)
    let a = task.block_on(consume p1)
    let b = task.block_on(consume p2)
    return total - 1023
}
)");
    traps(R"(
import task
func main() -> Int {
    let (tx, rx) = task.channel<Int>(capacity: 0)
    return 0
}
)",
          "capacity of at least one");
}

TEST_CASE("timers, timeouts and cancellation tokens wake tasks", "[async][timers]") {
    execute(R"(
import core
import sync
import task
async func sleeper(_ token: task.CancellationToken) -> Int {
    await task.sleep(nanoseconds: 1000000)
    token.cancel()
    return 5
}
async func waiter(_ token: task.CancellationToken) -> Int {
    await token.cancelled()
    return 2
}
async func forever() -> Int {
    await task.sleep(nanoseconds: 60000000000)
    return 99
}
// The clock outside system.Clock (sync deadlines): unsafe forwarding.
func now() -> Int { unsafe { return sync.monotonic_nanoseconds() } }
func main() -> Int {
    let start = now()
    task.block_on(task.sleep(nanoseconds: 2000000))
    assert(now() - start >= 2000000)
    let pool = task.executor(threads: 2)
    let token = task.cancellation_token()
    let w = pool.spawn(waiter(token))
    let s = pool.spawn(sleeper(token))
    var total = 0
    switch task.block_on(consume w) {
    case .some(let two): total += two
    case .none: return 0
    }
    switch task.block_on(consume s) {
    case .some(let five): total += five
    case .none: return 0
    }
    assert(token.is_cancelled())
    switch task.block_on(task.timeout(nanoseconds: 1000000, forever())) {
    case .some(let never): return 0
    case .none: total += 60
    }
    switch task.block_on(task.timeout(nanoseconds: 1000000000, task.sleep(nanoseconds: 1000))) {
    case .some(let unit): return total
    case .none: return 0
    }
}
)");
}

TEST_CASE("spawned futures must be Send", "[async][executors][diagnostics]") {
    auto diagnostic = first_error(R"(
import core
import task
async func tick(_ log: Shared<Kutu<Int>>) -> Int {
    await task.yield_now()
    return 1
}
func main() -> Int {
    let pool = task.executor(threads: 1)
    let log = core.shared(core.kutu<Int>(0))
    let handle = pool.spawn(tick(log))
    return 0
}
)");
    CHECK(diagnostic.code == "E0250");
    bool labelled = false;
    for (const auto& label : diagnostic.labels) {
        labelled |= label.message == "'Shared<Kutu<i64>>' is held across a suspension";
    }
    CHECK(labelled);
}
