#include "../src/mir/scheduler.h"
#include "concurrency_support.h"
#include <chrono>

using namespace yugo;
using namespace yugo::concurrency_test;

namespace {
mir::Interpretation interpreted(const std::string& source) {
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    return mir::interpret(c->module, {}, 20000000);
}
}

TEST_CASE("interpreter threads switch only at blocking points in FIFO order",
          "[concurrency][interpreter]") {
    const std::string source = R"(
import core
import sync
func worker(_ id: Int) -> Int {
    print(id)
    sync.yield_thread()
    print(id + 10)
    return id
}
func main() -> Int {
    let a = core.spawn<Int, Int>(worker, 1)
    let b = core.spawn<Int, Int>(worker, 2)
    print(0)
    sync.yield_thread()
    print(3)
    let total = core.join(consume a) + core.join(consume b)
    return total + 64
}
)";
    auto first = interpreted(source);
    INFO(first.error);
    REQUIRE(first.ok());
    CHECK(first.result == 67);
    CHECK(first.output == "0\n1\n2\n3\n11\n12\n");
    auto second = interpreted(source);
    CHECK(second.output == first.output);
}

TEST_CASE("interpreter threads detect deadlocks and use virtual time",
          "[concurrency][interpreter]") {
    auto deadlock = interpreted(R"(
import core
import sync
func stuck(_ word: sync.Shared<sync.Atomic<u32>>) -> Int {
    sync.wait(word.pointee, expected: 0, timeout_nanoseconds: -1)
    return 1
}
func main() -> Int {
    let word = sync.shared(sync.atomic(u32(0)))
    let t = core.spawn<sync.Shared<sync.Atomic<u32>>, Int>(stuck, word)
    return core.join(consume t)
}
)");
    CHECK(deadlock.error.find("deadlock") != std::string::npos);
    auto locked = interpreted(R"(
import core
import sync
func holder(_ lock: sync.Shared<Mutex<Int>>) -> Int {
    let held = core.lock_mutex(lock.pointee)
    sync.yield_thread()
    held.pointee += 60
    return 7
}
func main() -> Int {
    let lock = sync.shared(core.mutex(0))
    let t = core.spawn<sync.Shared<Mutex<Int>>, Int>(holder, lock)
    sync.yield_thread()
    let held = core.lock_mutex(lock.pointee)
    let value = held.pointee
    drop(held)
    return value + core.join(consume t)
}
)");
    INFO(locked.error);
    CHECK(locked.result == 67);
    auto timed = interpreted(R"(
import core
import sync
func sleeper(_ word: sync.Shared<sync.Atomic<u32>>) -> Int {
    while !sync.wait(word.pointee, expected: 0, timeout_nanoseconds: 5000) {}
    word.pointee.store(1, ordering: .releasing)
    sync.wake_one(word.pointee)
    return 0
}
// The clock outside system.Clock (sync deadlines): unsafe forwarding.
func now() -> Int { unsafe { return sync.monotonic_nanoseconds() } }
func main() -> Int {
    let word = sync.shared(sync.atomic(u32(0)))
    let start = now()
    let t = core.spawn<sync.Shared<sync.Atomic<u32>>, Int>(sleeper, word)
    while word.pointee.load(ordering: .acquiring) == 0 {
        sync.wait(word.pointee, expected: 0, timeout_nanoseconds: -1)
    }
    core.join(consume t)
    return now() - start + 62
}
)");
    INFO(timed.error);
    CHECK(timed.result == 5062);
}

TEST_CASE("interpreter threads report worker traps and bound live threads",
          "[concurrency][interpreter]") {
    auto failed = interpreted(R"(
import core
import sync
func explode(_ n: Int) -> Int {
    assert(n == 0)
    return n
}
func main() -> Int {
    let t = core.spawn<Int, Int>(explode, 67)
    return core.join(consume t)
}
)");
    CHECK(failed.error.find("assertion failed") != std::string::npos);
    CHECK(failed.trap_span.file);
    auto limited = interpreted(R"(
import core
import sync
func park(_ word: sync.Shared<sync.Atomic<u32>>) -> Int {
    while word.pointee.load(ordering: .acquiring) == 0 {
        sync.wait(word.pointee, expected: 0, timeout_nanoseconds: -1)
    }
    return 1
}
func main() -> Int {
    let word = sync.shared(sync.atomic(u32(0)))
    var handles = core.buffer<Thread<Int>>(capacity: 70)
    var refused = 0
    for index in 0..<70 {
        switch core.try_spawn<sync.Shared<sync.Atomic<u32>>, Int>(park, word) {
        case .ok(let thread): handles.append(consume thread)
        case .err(let input): refused += 1
        }
    }
    word.pointee.store(1, ordering: .releasing)
    sync.wake_all(word.pointee)
    var joined = 0
    var draining = true
    while draining {
        switch handles.pop() {
        case .some(let thread): joined += core.join(consume thread)
        case .none: draining = false
        }
    }
    return joined + refused
}
)");
    INFO(limited.error);
    CHECK(limited.result == 70);
    auto abandoned = interpreted(R"(
import core
import sync
func forever(_ word: sync.Shared<sync.Atomic<u32>>) -> Int {
    sync.wait(word.pointee, expected: 0, timeout_nanoseconds: -1)
    return 0
}
func main() -> Int {
    let word = sync.shared(sync.atomic(u32(0)))
    let t = core.spawn<sync.Shared<sync.Atomic<u32>>, Int>(forever, word)
    sync.yield_thread()
    drop(t)
    return 67
}
)");
    INFO(abandoned.error);
    CHECK(abandoned.ok());
    CHECK(abandoned.result == 67);
}

TEST_CASE("the interpreter scheduler wakes one host thread per switch and recycles threads",
          "[concurrency][interpreter]") {
    using mir::interpreter_detail::Scheduler;
    Scheduler scheduler;
    constexpr size_t threads = 1024, rounds = 10;
    Scheduler::SpawnOptions options{size_t{1} << 20, false, true};
    std::vector<Scheduler::ThreadId> ids, first_ids;
    size_t arrived = 0, finished = 0, generation = 0;
    std::vector<Scheduler::ThreadId> waiting;
    std::vector<size_t> order;
    auto start = std::chrono::steady_clock::now();
    for (int group = 0; group < 2; ++group) {
        ids.clear();
        order.clear();
        for (size_t t = 0; t < threads; ++t) {
            auto id = scheduler.spawn(
                [&, t] {
                    try {
                        for (size_t round = 0; round < rounds; ++round) {
                            if (round == 0) {
                                order.push_back(t);
                            }
                            if (++arrived == threads) {
                                arrived = 0;
                                ++generation;
                                for (auto waiter : waiting) {
                                    scheduler.wake(waiter);
                                }
                                waiting.clear();
                                continue;
                            }
                            auto seen = generation;
                            while (seen == generation) {
                                waiting.push_back(scheduler.current());
                                scheduler.block();
                            }
                        }
                    } catch (const Scheduler::Abort&) {
                    }
                    if (++finished % threads == 0) {
                        scheduler.wake(0);
                    }
                },
                options);
            REQUIRE(id);
            ids.push_back(*id);
        }
        while (finished < threads * (group + 1)) {
            scheduler.block();
        }
        for (size_t t = 0; t < threads; ++t) {
            REQUIRE(order[t] == t);
        }
        for (auto id : ids) {
            CHECK(scheduler.finished(id));
            scheduler.reap(id);
        }
        if (group == 0) {
            first_ids = ids;
        }
    }
    std::sort(ids.begin(), ids.end());
    std::sort(first_ids.begin(), first_ids.end());
    CHECK(ids == first_ids);
    CHECK(generation == 2 * rounds);
    auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    CHECK(seconds < 20.0);
    size_t limited = 0;
    while (scheduler.spawn([] {})) {
        ++limited;
    }
    CHECK(limited == Scheduler::live_limit - 1);
    bool unwound = false, ran = false;
    auto blocked = scheduler.spawn(
        [&] {
            try {
                scheduler.block();
            } catch (const Scheduler::Abort&) {
                unwound = true;
            }
        },
        options);
    auto unstarted = scheduler.spawn([&] { ran = true; }, options);
    REQUIRE(blocked);
    REQUIRE(unstarted);
    scheduler.yield();
    scheduler.cancel(*blocked);
    scheduler.yield();
    CHECK(unwound);
    CHECK(ran);
    auto never = scheduler.spawn([&] { ran = false; }, options);
    REQUIRE(never);
    scheduler.cancel(*never);
    scheduler.yield();
    CHECK(scheduler.finished(*never));
    CHECK(ran);
    scheduler.shutdown();
}

TEST_CASE("interpreter IO parking yields to producers and respects timers and cancellation",
          "[concurrency][interpreter][system][reactor]") {
    using mir::interpreter_detail::Scheduler;
    Scheduler ankara;
    std::vector<int> belgrade;
    uint64_t izmir = 0, mostar = 0;
    auto edirne = ankara.spawn([&] {
        belgrade.push_back(1);
        izmir = ankara.park_io(2000000);
        belgrade.push_back(4);
        ankara.advance(izmir);
    });
    auto sofia = ankara.spawn([&] {
        belgrade.push_back(2);
        mostar = ankara.park_io(3000000);
        belgrade.push_back(5);
        ankara.wake(0);
    });
    auto nis = ankara.spawn([&] { belgrade.push_back(3); });
    REQUIRE(edirne);
    REQUIRE(sofia);
    REQUIRE(nis);
    CHECK(ankara.block(67));
    CHECK(izmir == 67);
    CHECK(belgrade == std::vector<int>{1, 2, 3, 4});
    CHECK_FALSE(ankara.block());
    CHECK(mostar == 3000000);
    CHECK(belgrade == std::vector<int>{1, 2, 3, 4, 5});
    bool cancelled = false;
    auto kotor = ankara.spawn([&] {
        try {
            ankara.park_io(1000000000);
        } catch (const Scheduler::Abort&) {
            cancelled = true;
        }
    });
    REQUIRE(kotor);
    ankara.yield();
    ankara.cancel(*kotor);
    ankara.yield();
    CHECK(cancelled);
    ankara.shutdown();
}
