#include "concurrency_support.h"

using namespace yugo;
using namespace yugo::concurrency_test;

TEST_CASE("scoped threads borrow caller data and join before it ends",
          "[concurrency][scoped]") {
    execute(R"(
import core
struct Kotor { let n: Int; deinit { print(self.n) } }
func fill(_ part: WriteSpan<Int>, _ value: Int) -> Int {
    for index in 0..<part.count { part[index] = value + index }
    return part.count
}
func total(_ view: ReadSpan<Int>) -> Int {
    var sum = 0
    for index in 0..<view.count { sum += view[index] }
    return sum
}
func main() -> Int {
    let sarajevo = [10, 20, 30, 7]
    let first = core.scoped_spawn({ [v = core.read_span(sarajevo)] consuming () -> Int in
        return total(v) })
    let second = core.scoped_spawn({ [v = borrow sarajevo] consuming () -> Int in
        return v.pointee[3] })
    let seen = sarajevo[0]
    assert(core.join_scoped(consume first) == 67)
    assert(core.join_scoped(consume second) + seen == 17)
    var counter = 60
    let bump = core.scoped_spawn({ [target = inout counter] consuming () -> Int in
        target.pointee += 7
        return 1 })
    assert(core.join_scoped(consume bump) == 1)
    var cells = [0, 0, 0, 0, 0, 0]
    let (left, right) = core.split_write(core.write_span(&cells), at: 3)
    let a = core.scoped_spawn({ [part = consume left] consuming () -> Int in
        return fill(consume part, 10) })
    let b = core.scoped_spawn({ [part = consume right] consuming () -> Int in
        return fill(consume part, 20) })
    assert(core.join_scoped(consume a) + core.join_scoped(consume b) == 6)
    assert(cells[0] == 10 && cells[2] == 12 && cells[3] == 20 && cells[5] == 22)
    if true {
        let dropped = core.scoped_spawn({ [] consuming () -> Kotor in return Kotor(n: 5) })
    }
    switch core.try_scoped_spawn({ [] consuming () -> Kotor in return Kotor(n: 6) }) {
    case .ok(let thread): let kept = core.join_scoped(consume thread)
    case .err(let callback): return 0
    }
    print(7)
    return counter
}
)",
            {67, "5\n6\n7\n"});
}

TEST_CASE("scoped threads share synchronized state and nest", "[concurrency][scoped]") {
    execute(R"(
import core
import sync
func main() -> Int {
    let izmir = sync.atomic(0)
    let lock = core.mutex(0)
    let outer = core.scoped_spawn({ [hits = borrow izmir, total = borrow lock] consuming () -> Int in
        let inner = core.scoped_spawn({ [hits = hits] consuming () -> Int in
            hits.pointee.fetch_add(60, ordering: .relaxed)
            return 0 })
        let held = core.lock_mutex(total.pointee)
        held.pointee += 7
        drop(held)
        return core.join_scoped(consume inner)
    })
    core.join_scoped(consume outer)
    let held = core.lock_mutex(lock)
    return izmir.load(ordering: .relaxed) + held.pointee
}
)");
}

TEST_CASE("scoped thread handles keep captured borrows until join",
          "[concurrency][scoped][diagnostics]") {
    auto mutation = first_error(R"(
import core
func main() -> Int {
    var counter = 60
    let bump = core.scoped_spawn({ [target = inout counter] consuming () -> Int in
        target.pointee += 7
        return 1 })
    counter = 1
    return core.join_scoped(consume bump)
}
)");
    CHECK(mutation.code == "E0211");
    REQUIRE(!mutation.labels.empty());
    CHECK(mutation.labels[0].message == "scoped thread starts here");
    CHECK(mutation.notes.at(0).find("joined or its handle is dropped") != std::string::npos);
    auto read = first_error(R"(
import core
func main() -> Int {
    var counter = 60
    let bump = core.scoped_spawn({ [target = inout counter] consuming () -> Int in
        target.pointee += 7
        return 1 })
    let seen = counter
    return core.join_scoped(consume bump) + seen
}
)");
    CHECK(read.code == "E0211");
    CHECK(read.message.find("read conflicts") != std::string::npos);
    auto shared = first_error(R"(
import core
func main() -> Int {
    var data = [60, 7]
    let reader = core.scoped_spawn({ [v = borrow data] consuming () -> Int in return v.pointee[0] })
    let seen = data[1]
    data[0] = 1
    return core.join_scoped(consume reader) + seen
}
)");
    CHECK(shared.code == "E0211");
    CHECK(first_error(R"(
import core
func main() -> Int {
    var counter = 60
    let bump = core.scoped_spawn({ [target = inout counter] consuming () -> Int in
        target.pointee += 7
        return 1 })
    core.join_scoped(consume bump)
    counter += 0
    return counter
}
)")
              .code.empty());
}

TEST_CASE("scoped thread storage and capability contracts are enforced",
          "[concurrency][scoped][diagnostics]") {
    for (bool checking : {true, false}) {
        auto kutu = first_error(R"(
import core
func main() -> Int {
    let box = core.kutu(67)
    let t = core.scoped_spawn({ [k = borrow box] consuming () -> Int in return 1 })
    return core.join_scoped(consume t)
}
)",
                                checking);
        CHECK(kutu.code == "E0250");
        CHECK(kutu.message.find("Send") != std::string::npos);
        auto guard = first_error(R"(
import core
func main() -> Int {
    let m = core.mutex(1)
    let g = core.lock_mutex(m)
    let t = core.scoped_spawn({ [held = consume g] consuming () -> Int in return 1 })
    return core.join_scoped(consume t)
}
)",
                                 checking);
        CHECK(guard.code == "E0250");
        auto owned = first_error(R"(
import core
func main() -> Int {
    var n = 67
    let t = core.spawn_closure({ [v = borrow n] consuming () -> Int in return v.pointee })
    return core.join(consume t)
}
)",
                                 checking);
        CHECK(owned.code == "E0250");
        CHECK(owned.message.find("owned") != std::string::npos);
        CHECK(first_error("struct Holder { let t: ScopedThread<Int> }", checking).code ==
              "E0217");
        CHECK(first_error("func f(_ t: Shared<ScopedThread<Int>>) {}", checking).code == "E0270");
        auto pointee = first_error(R"(
import core
func main() -> Int {
    let t = core.scoped_spawn({ [] consuming () -> Int in return 67 })
    return t.pointee
}
)",
                                   checking);
        CHECK(pointee.code == "E0272");
        auto result = first_error(R"(
import core
func main() -> Int {
    var n = 67
    let t = core.scoped_spawn({ [v = borrow n] consuming () -> Ref<Int> from self in return v })
    return 0
}
)",
                                  checking);
        CHECK(!result.code.empty());
    }
}

TEST_CASE("views are Send and Sync according to their pointee", "[concurrency][scoped]") {
    auto c = compile(R"(
import core
func send<T: ?Owned & CallOnce<() -> Int> & Send>(_ value: T) -> Int { return (consume value)() }
scoped struct Pair { let a: Ref<Int>; let b: ReadSpan<Int>; let n: Int }
func main() -> Int {
    var n = 60
    let values = [1, 2]
    var box = core.kutu(7)
    let pair = Pair(a: borrow n, b: core.read_span(values), n: 3)
    let r = send({ [pair = pair] consuming () -> Int in return pair.a.pointee })
    let m = send({ [k = inout box] consuming () -> Int in return 7 })
    return r + m
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto rejected = first_error(R"(
func send<T: Send>() {}
func main() { send<Ref<Kutu<Int>>>() }
)");
    CHECK(rejected.code == "E0250");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("scoped threads run concurrently on native targets", "[concurrency][scoped][native]") {
    execute(R"(
import core
import sync
func arrive(_ mine: borrowing sync.Atomic<u32>, _ theirs: borrowing sync.Atomic<u32>) -> Int {
    mine.store(1, ordering: .releasing)
    sync.wake_all(mine)
    while theirs.load(ordering: .acquiring) == 0 {
        sync.wait(theirs, expected: 0, timeout_nanoseconds: -1)
    }
    return 1
}
func main() -> Int {
    var total = 0
    for round in 0..<25 {
        let ankara = sync.atomic(u32(0))
        let konya = sync.atomic(u32(0))
        let a = core.scoped_spawn({ [x = borrow ankara, y = borrow konya] consuming () -> Int in
            return arrive(x.pointee, y.pointee) })
        let b = core.scoped_spawn({ [x = borrow konya, y = borrow ankara] consuming () -> Int in
            return arrive(x.pointee, y.pointee) })
        total += core.join_scoped(consume a) + core.join_scoped(consume b)
    }
    return total + 17
}
)");
}
#endif
