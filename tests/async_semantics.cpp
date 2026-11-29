#include "concurrency_support.h"

using namespace yugo;
using namespace yugo::concurrency_test;

namespace {
Expectation printing(std::string output) {
    Expectation expected;
    expected.output = std::move(output);
    return expected;
}
constexpr const char* poller = R"(
struct Noop: core.Wake { func wake() {} }
func noopContext() -> core.Context {
    return core.context(core.waker(sync.Shared<any core.Wake & Send & Sync>(sync.shared(Noop()))))
}
func pollOnce<F: ?Owned & core.Future>(
    _ future: inout F, _ context: borrowing core.Context
) -> Bool {
    unsafe {
        switch future.poll(context) {
        case .ready(let value): return true
        case .pending: return false
        }
    }
}
)";
}

TEST_CASE("async calls build lazy frames that await in place", "[async]") {
    execute(R"(
import core
import sync
import task
async func sarajevo(_ values: borrowing [Int; 3]) -> Int {
    print(1)
    await task.yield_now()
    print(3)
    return values[0] + values[1] + values[2]
}
async func istanbul(_ base: Int) -> Int {
    let numbers = [60, 5, base]
    let pending = sarajevo(numbers)
    print(0)
    return await consume pending
}
func main() -> Int {
    let future = istanbul(2)
    print(-1)
    return task.block_on(consume future)
}
)",
            printing("-1\n0\n1\n3\n"));
}

TEST_CASE("joined awaits poll every unfinished future on each wakeup", "[async]") {
    execute(R"(
import core
import sync
import task
async func tick(_ name: Int, _ rounds: Int) -> Int {
    var step = 0
    while step < rounds {
        print(name * 10 + step)
        await task.yield_now()
        step += 1
    }
    return name
}
async func both() -> Int {
    let (a, b) = await (tick(1, 2), tick(2, 3))
    return a + b + 64
}
func main() -> Int {
    return task.block_on(both())
}
)",
            printing("10\n20\n11\n21\n22\n"));
}

TEST_CASE("select runs the first ready arm after cancelling the losers", "[async]") {
    execute(R"(
import core
import sync
import task
struct Kars { let n: Int; deinit { print(self.n) } }
async func slow(_ tag: Kars, _ rounds: Int) -> Int {
    var step = 0
    while step < rounds {
        await task.yield_now()
        step += 1
    }
    return tag.n
}
async func race() -> Int {
    select {
    case let first = await slow(Kars(n: 1), 3):
        return first
    case let second = await slow(Kars(n: 2), 1):
        print(9)
        return second + 65
    }
}
func main() -> Int {
    return task.block_on(race())
}
)",
            printing("2\n1\n9\n"));
}

TEST_CASE("dropping a frame cancels it like a return at its suspension", "[async]") {
    execute(std::string(R"(
import core
import sync
import task
struct Kars { let n: Int; deinit { print(self.n) } }
async func edirne(_ first: Kars) -> Int {
    let second = Kars(n: 2)
    defer { print(3) }
    await task.yield_now()
    await task.yield_now()
    return first.n + second.n
}
)") + poller + R"(
func main() -> Int {
    let context = noopContext()
    let unstarted = edirne(Kars(n: 1))
    drop(unstarted)
    print(4)
    var started = edirne(Kars(n: 5))
    assert(!pollOnce(&started, context))
    drop(started)
    return 67
}
)",
            printing("1\n4\n3\n2\n5\n"));
}

TEST_CASE("borrows and guards stay live across await", "[async]") {
    execute(R"(
import core
import sync
import task
async func bosna(_ counter: inout Int, _ lock: borrowing Mutex<Int>) -> Int {
    let held = core.lock_mutex(lock)
    held.pointee += 60
    await task.yield_now()
    counter += 7
    drop(held)
    return counter
}
async func mostar(_ a: inout Int, _ b: borrowing Int) -> Int {
    await task.yield_now()
    a += b
    return a
}
func main() -> Int {
    var counter = 0
    let lock = core.mutex(0)
    let total = task.block_on(bosna(&counter, lock))
    var left = 60
    let right = 7
    assert(task.block_on(mostar(&left, right)) == 67 && left == 67)
    let held = core.lock_mutex(lock)
    return held.pointee + total
}
)",
            {});
}

TEST_CASE("generic futures, boxed recursion and library futures await alike", "[async]") {
    execute(R"(
import core
import sync
import task
async func fibonacci(_ n: Int) -> Int {
    if n < 2 {
        return n
    }
    let a = await core.boxed(fibonacci(n - 1))
    let b = await core.boxed(fibonacci(n - 2))
    return a + b
}
async func wrap<F: core.Future>(_ inner: F) -> F.Output {
    return await consume inner
}
func main() -> Int {
    task.block_on(task.yield_now())
    return task.block_on(wrap(fibonacci(10))) + 12
}
)",
            {});
}

TEST_CASE("the poll contract traps on completed and moved futures", "[async]") {
    auto source = [](std::string body) {
        return std::string(R"(
import core
import sync
import task
async func quick() -> Int {
    return 67
}
async func slowly() -> Int {
    await task.yield_now()
    return 67
}
)") + poller + "func main() -> Int {\n    let context = noopContext()\n" +
               body + "    return 0\n}\n";
    };
    traps(source("    var f = quick()\n    assert(pollOnce(&f, context))\n"
                 "    pollOnce(&f, context)\n"),
          "a completed future was polled again");
    // Native code cannot observe a move; only the interpreter checks frame identity.
    traps(source("    var f = slowly()\n    assert(!pollOnce(&f, context))\n"
                 "    var g = consume f\n    pollOnce(&g, context)\n"),
          "a future moved after its first poll", false);
}

TEST_CASE("frames borrow their arguments until they complete or drop", "[async][diagnostics]") {
    auto shared = first_error(R"(
import core
import sync
import task
async func reader(_ value: borrowing Int) -> Int {
    await task.yield_now()
    return value
}
func main() -> Int {
    var ankara = 60
    let pending = reader(ankara)
    ankara += 7
    return task.block_on(consume pending)
}
)");
    CHECK(shared.code == "E0211");
    REQUIRE(shared.labels.size() == 2);
    CHECK(shared.labels[0].message == "this future borrows its argument here");
    CHECK(shared.labels[1].message == "the future is still used here");
    auto exclusive = first_error(R"(
import core
import sync
import task
async func writer(_ value: inout Int) -> Int {
    value += 7
    return value
}
func main() -> Int {
    var ankara = 60
    let pending = writer(&ankara)
    let seen = ankara
    return task.block_on(consume pending) + seen
}
)");
    CHECK(exclusive.code == "E0211");
    CHECK(exclusive.message.find("read conflicts") != std::string::npos);
    auto unchecked = first_error(R"(
import core
import sync
import task
async func reader(_ value: borrowing Int) -> Int {
    return value
}
func main() -> Int {
    let ankara = 67
    return task.block_on(reader(ankara))
}
)",
                                 false);
    CHECK(unchecked.code.empty());
}

TEST_CASE("indexes computed before a suspension stay resident across it", "[async][generators]") {
    execute(R"(
import core
import sync
import task
effect Girdi { mutating suspend func more() -> Int }
struct Sayac: Girdi {
    var n: Int
    mutating func more() -> Int { self.n += 1; return self.n }
}
async func bir(_ v: Int) -> Int {
    await task.yield_now()
    return v
}
// Each element is stored through an index computed before the suspension.
async func bursa() -> Int {
    var arr = [0, 0, 0, 0]
    var i = 0
    while i < 4 {
        arr[i] += await bir(i + 1)
        i += 1
    }
    return arr[0] * 1000 + arr[1] * 100 + arr[2] * 10 + arr[3]
}
func kars(_ v: Int) -> Int uses Yield<Int> {
    yield v
    return v
}
func edirne() -> yields Int {
    var arr = [0; 4]
    var i = 0
    while i < 4 {
        arr[i] = await kars(i + 1)
        i += 1
    }
    yield arr[0] * 1000 + arr[1] * 100 + arr[2] * 10 + arr[3]
}
func izmir() -> Int uses Girdi {
    var arr = [0; 4]
    var i = 0
    while i < 4 {
        arr[i] = await Girdi.more()
        i += 1
    }
    return arr[0] * 1000 + arr[1] * 100 + arr[2] * 10 + arr[3]
}
func main() -> Int {
    print(task.block_on(bursa()))
    var last = 0
    for x in edirne() { last = x }
    print(last)
    var sayac = Sayac(n: 0)
    provide Girdi = &sayac {
        print(await izmir())
    }
    return 67
}
)",
            {67, "1234\n1234\n1234\n"});
}

TEST_CASE("frame residency and layout are visible in MIR", "[async][mir]") {
    auto c = compile(R"(
import core
import sync
import task
async func trabzon(_ values: borrowing [Int; 3]) -> Int {
    let scratch = values[0] * 2
    await task.yield_now()
    return values[1] + values[2]
}
func main() -> Int {
    let numbers = [1, 60, 7]
    return task.block_on(trabzon(numbers))
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const mir::Function* body = nullptr;
    for (const auto& function : c->module.functions) {
        if (function.name == "Main.trabzon") {
            body = &function;
        }
    }
    REQUIRE(body);
    REQUIRE(body->coroutine);
    const auto& frame = c->module.types.coroutine(body->coroutine->frame);
    CHECK(frame.laid_out);
    // The borrowed array pointer and the awaited YieldNow; `scratch` is dead at the
    // suspension and the context never crosses it.
    CHECK(body->coroutine->resident.size() == 2);
    CHECK(frame.size == 24);
    CHECK(frame.alignment == 8);
    auto dump = mir::dump(c->module);
    CHECK(dump.find("suspend resume bb") != std::string::npos);
    CHECK(dump.find("coroutine Main.trabzon.frame size 24") != std::string::npos);
}

TEST_CASE("sequential awaits share frame bytes", "[async][mir]") {
    auto c = compile(R"(
import core
import sync
import task
async func leaf(_ n: Int) -> Int {
    await task.yield_now()
    return n
}
async func sequential(_ n: Int) -> Int {
    let a = await leaf(n)
    let b = await leaf(n + 1)
    let c = await leaf(n + 2)
    return a + b + c
}
async func joined(_ n: Int) -> Int {
    let (a, b) = await (leaf(n), leaf(n + 1))
    return a + b
}
func main() -> Int {
    return task.block_on(sequential(20)) + task.block_on(joined(2)) - 1
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto offsets = [&](std::string_view name) {
        std::vector<uint64_t> result;
        for (const auto& function : c->module.functions) {
            if (function.name != name) {
                continue;
            }
            const auto& frame = c->module.types.coroutine(function.coroutine->frame);
            for (size_t k = 0; k < function.coroutine->resident.size(); ++k) {
                auto local = function.coroutine->resident[k];
                if (c->module.types[function.locals[local.value].type].kind ==
                    mir::TypeKind::Coroutine) {
                    result.push_back(frame.slots[k + 1]);
                }
            }
        }
        return result;
    };
    auto sequential = offsets("Main.sequential");
    REQUIRE(sequential.size() == 3);
    CHECK(sequential[0] == sequential[1]);
    CHECK(sequential[1] == sequential[2]);
    auto joined = offsets("Main.joined");
    REQUIRE(joined.size() == 2);
    CHECK(joined[0] != joined[1]);
    execute(R"(
import core
import sync
import task
async func leaf(_ n: Int) -> Int {
    await task.yield_now()
    return n
}
async func sequential(_ n: Int) -> Int {
    let a = await leaf(n)
    let b = await leaf(n + 1)
    let c = await leaf(n + 2)
    return a + b + c
}
func main() -> Int {
    return task.block_on(sequential(21)) + 1
}
)",
            {});
}

TEST_CASE("void async functions complete with the empty tuple", "[async]") {
    execute(R"(
import core
import sync
import task
async func greet(_ n: Int) {
    await task.yield_now()
    print(n)
}
async func both() -> Int {
    await greet(1)
    let (a, b) = await (greet(2), greet(3))
    select {
    case let unit = await greet(4):
        print(5)
    }
    return 67
}
func main() -> Int {
    return task.block_on(both())
}
)",
            printing("1\n2\n3\n4\n5\n"));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("native frames are stepped in place and inline at O2", "[async][native]") {
    auto c = compile(R"(
import core
import sync
import task
async func sarajevo(_ values: borrowing [Int; 3]) -> Int {
    await task.yield_now()
    return values[0] + values[1] + values[2]
}
async func istanbul() -> Int {
    let numbers = [60, 5, 2]
    return await sarajevo(numbers)
}
func main() -> Int {
    return task.block_on(istanbul())
}
)",
                     true, Profile::Release);
    REQUIRE(c->ok());
    auto debug = llvm_ir(*c, 0);
    CHECK(debug.find("sarajevo.step(ptr") != std::string::npos);
    CHECK(debug.find("call void @") != std::string::npos);
    CHECK(llvm_ir(*c, 2).find("sarajevo.step") == std::string::npos);
}
#endif

TEST_CASE("async closures build lazy frames that borrow, mutate or consume the closure",
          "[async][closures]") {
    execute(R"(
import core
import sync
import task
async func iki_kat(_ n: Int) -> Int {
    await task.yield_now()
    return n * 2
}
func calistir<F: CallOnce<() -> Gelecek>, Gelecek: core.Future>(_ f: F) -> Gelecek.Output {
    return task.block_on((consume f)())
}
async func pazar() -> Int {
    let taban = 10
    let ekle = { [taban] async (n: Int) -> Int in
        print(2)
        let doubled = await iki_kat(n)
        return doubled + taban
    }
    let pending = ekle(5)
    print(1)
    let first = await consume pending
    let second = await ekle(1)
    var sayac = { [var adet = 0] mutating async () -> Int in
        await task.yield_now()
        adet += 1
        return adet
    }
    let a = await sayac()
    let b = await sayac()
    let tek = { [] async () -> Int in 3 }
    return first + second + a + b + await tek()
}
func main() -> Int {
    let sahip = { [] consuming async () -> Int in
        await task.yield_now()
        return 20
    }
    let havuz = task.executor(threads: 2)
    let handle = havuz.spawn((consume sahip)())
    var spawned = 0
    switch task.block_on(consume handle) {
    case .some(let value): spawned = value
    case .none: return 0
    }
    let generic = calistir({ [] consuming async () -> Int in return 9 })
    return task.block_on(pazar()) + spawned + generic
}
)",
            printing("1\n2\n2\n"));
}

TEST_CASE("dropping an async closure's frame cancels it and drops what it owns once",
          "[async][closures]") {
    execute(R"(
import core
import sync
import task
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
func main() -> Int {
    let kapija = Kapija(broj: 67)
    let bekle = { [consume kapija] consuming async () -> Int in
        await task.yield_now()
        return kapija.broj
    }
    let pending = (consume bekle)()
    print(1)
    drop(pending)
    print(2)
    return 67
}
)",
            printing("1\n67\n2\n"));
}

TEST_CASE("async closure diagnostics (E0211, E0250, E0263)", "[async][closures][diagnostics]") {
    auto moved = first_error(R"(
import core
import sync
import task
async func f() -> Int {
    let c = { [] async () -> Int in return 67 }
    let pending = c()
    let gone = consume c
    drop(gone)
    return await consume pending
}
func main() -> Int { return 0 }
)");
    CHECK(moved.code == "E0211");
    auto twice = first_error(R"(
import core
import sync
import task
async func f() -> Int {
    var c = { [var n = 0] mutating async () -> Int in
        n += 1
        return n
    }
    let a = c()
    let b = c()
    let (x, y) = await (consume a, consume b)
    return x + y
}
func main() -> Int { return 0 }
)");
    CHECK(twice.code == "E0211");
    auto spawned = first_error(R"(
import core
import sync
import task
func main() -> Int {
    let c = { [] async () -> Int in return 67 }
    let havuz = task.executor(threads: 1)
    let handle = havuz.spawn(c())
    drop(handle)
    return 0
}
)");
    CHECK(spawned.code == "E0250");
    auto value = first_error(R"(
import core
func main() -> Int {
    let f: () -> Int = { [] async () -> Int in return 1 }
    return f()
}
)");
    CHECK(value.code == "E0263");
    CHECK(value.message.find("cannot be a function value") != std::string::npos);
    auto result = first_error(R"(
import core
func main() -> Int {
    let f = { [] async () in return }
    return 0
}
)");
    CHECK(result.code == "E0263");
    CHECK(result.message.find("writes its result type") != std::string::npos);
}
