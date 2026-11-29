#include "concurrency_support.h"

using namespace yugo;
using namespace yugo::concurrency_test;

TEST_CASE("await placement is restricted to async function bodies", "[async][diagnostics]") {
    auto outside = first_error(R"(
import core
import task
func main() -> Int {
    return await task.yield_now()
}
)");
    CHECK(outside.code == "E0263");
    REQUIRE(outside.labels.size() == 1);
    CHECK(outside.labels[0].message == "this function is not async");
    CHECK(outside.notes.at(0).find("task.block_on") != std::string::npos);
    auto closure = first_error(R"(
import core
import task
async func konya() -> Int {
    let c = { [] () -> Int in
        await task.yield_now()
        return 1 }
    return c()
}
func main() -> Int { return 0 }
)");
    CHECK(closure.code == "E0263");
    CHECK(closure.message == "'await' requires an async closure");
    REQUIRE(closure.labels.size() == 1);
    CHECK(closure.labels[0].message == "this closure is not async");
    CHECK(closure.notes.at(0).find("async () -> T in") != std::string::npos);
    auto deferred = first_error(R"(
import core
import task
async func konya() -> Int {
    defer { await task.yield_now() }
    return 1
}
func main() -> Int { return 0 }
)");
    CHECK(deferred.code == "E0284");
    auto entry = first_error("import core\nasync func main() -> Int { return 0 }\n");
    CHECK(entry.code == "E0263");
    CHECK(entry.message == "main cannot be async");
    auto scoped = first_error(R"(
import core
async func view(_ x: borrowing Int) -> Ref<Int> from x { return core.ref(x) }
func main() -> Int { return 0 }
)");
    CHECK(scoped.code == "E0263");
    CHECK(scoped.message.find("owned value") != std::string::npos);
    auto value = first_error(R"(
import core
async func izmir() -> Int { return 1 }
func main() -> Int {
    let make = izmir
    return 0
}
)");
    CHECK(value.code == "E0263");
    CHECK(value.message.find("function values") != std::string::npos);
    auto reflected = first_error(R"(
import core
async func izmir(_ base: Int) -> Int { return base }
func count<F: core.Future>(_ future: F) -> Int {
    return #field_count(F)
}
func main() -> Int { return count(izmir(67)) }
)");
    CHECK(reflected.code == "E0350");
    CHECK(reflected.message == "compiler implementation fields are opaque");
    auto library =
        first_error("async func izmir() -> Int { return 1 }\nfunc main() -> Int { return 0 }\n");
    CHECK(library.code == "E0263");
    CHECK(library.notes.at(0).find("import core") != std::string::npos);
}

TEST_CASE("await operands must be futures transferred by name", "[async][diagnostics]") {
    auto named = first_error(R"(
import core
async func izmir() -> Int { return 1 }
async func konya() -> Int {
    let pending = izmir()
    return await pending
}
func main() -> Int { return 0 }
)");
    CHECK(named.code == "E0264");
    REQUIRE(named.fixes.size() == 1);
    CHECK(named.fixes[0].replacement == "consume ");
    CHECK(named.fixes[0].machine_applicable);
    CHECK(named.fixes[0].span.begin == named.span.begin);
    auto scalar = first_error(R"(
import core
async func konya() -> Int {
    return await 67
}
func main() -> Int { return 0 }
)");
    CHECK(scalar.code == "E0266");
    auto arms =
        std::string("import core\nimport task\nasync func konya() -> Int {\n    let x = await (");
    for (int i = 0; i < 17; ++i) {
        arms += std::string(i ? ", " : "") + "task.yield_now()";
    }
    arms += ")\n    return 0\n}\nfunc main() -> Int { return 0 }\n";
    CHECK(first_error(arms).code == "E0252");
}

TEST_CASE("frames that hold themselves inline are rejected", "[async][diagnostics]") {
    auto recursive = first_error(R"(
import core
async func endless(_ n: Int) -> Int {
    if n == 0 { return 0 }
    return await endless(n - 1)
}
func main() -> Int { return 0 }
)");
    CHECK(recursive.code == "E0265");
    REQUIRE(!recursive.labels.empty());
    CHECK(recursive.labels[0].message.find("holds this across a suspension") != std::string::npos);
    CHECK(recursive.notes.at(0).find("core.BoxedFuture") != std::string::npos);
}

TEST_CASE("frame capabilities follow what they hold across await", "[async][diagnostics]") {
    auto guard = first_error(R"(
import core
import task
func requireSend<T: ?Owned & core.Future & Send>(_ value: T) {}
async func holder(_ lock: borrowing Mutex<Int>) -> Int {
    let held = core.lock_mutex(lock)
    await task.yield_now()
    return held.pointee
}
func main() {
    let lock = core.mutex(67)
    requireSend(holder(lock))
}
)");
    CHECK(guard.code == "E0250");
    CHECK(guard.message.find("does not satisfy Send") != std::string::npos);
    bool labelled = false;
    for (const auto& label : guard.labels) {
        labelled |= label.message.find("is held across a suspension") != std::string::npos;
    }
    CHECK(labelled);
    auto released = first_error(R"(
import core
import task
func requireSend<T: ?Owned & core.Future & Send>(_ value: T) {}
async func holder(_ lock: borrowing Mutex<Int>) -> Int {
    let held = core.lock_mutex(lock)
    let value = held.pointee
    drop(held)
    await task.yield_now()
    return value
}
func main() {
    let lock = core.mutex(67)
    requireSend(holder(lock))
}
)");
    CHECK(released.code.empty());
}

TEST_CASE("async functions have no proof model", "[async][diagnostics]") {
    auto verified = first_error(R"(
import core
@verify
async func checked(_ x: Int) -> Int {
    return x
}
func main() -> Int { return 0 }
)");
    CHECK(verified.code == "E0400");
}
