#include "concurrency_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using namespace yugo::concurrency_test;

namespace {
std::vector<std::pair<std::string, std::string>> errors(const std::string& source) {
    auto c = compile(source);
    std::vector<std::pair<std::string, std::string>> result;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            result.emplace_back(diagnostic.code, std::string(c->sources.text(diagnostic.span)));
        }
    }
    return result;
}
}

TEST_CASE("generators run lazily, yield in order and stay finished", "[generators]") {
    execute(R"(
import core
func sarajevo(upTo n: Int) -> yields Int {
    print(0)
    for i in 0..<n {
        print(i + 1)
        yield i * 10
    }
    print(99)
}
func main() -> Int {
    var total = 0
    var cities = sarajevo(upTo: 3)
    print(-1)
    while let value = cities.next() {
        total += value
    }
    if case .some(_) = cities.next() { return 1 }
    if case .some(_) = cities.next() { return 2 }
    return total + 37
}
)",
            {67, "-1\n0\n1\n2\n3\n99\n"});
}

TEST_CASE("for-in consumes a generator; breaking or dropping runs its cleanup",
          "[generators][ownership]") {
    execute(R"(
import core
struct Kapija { let id: Int; deinit { print(self.id) } }
func gates(_ n: Int) -> yields Int {
    let outer = Kapija(id: 100)
    defer { print(200) }
    for i in 0..<n {
        let inner = Kapija(id: i)
        yield i
    }
}
func izmir(_ first: Int, _ count: Int) -> yields Int {
    var value = first
    for i in 0..<count {
        yield value
        value += 1
    }
}
func main() -> Int {
    var total = 0
    for g in consume gates(5) {
        total += g
        if g == 2 { break }
    }
    print(-1)
    let unstarted = gates(3)
    print(-2)
    for x in consume izmir(10, 4) { total += x }
    return total + 18
}
)",
            {67, "0\n1\n2\n200\n100\n-1\n-2\n"});
}

TEST_CASE("generic, method and borrowed-parameter generators", "[generators]") {
    execute(R"(
import core
func evens<T: core.Integer>(_ limit: T) -> yields T {
    var i: T = 0
    while i < limit {
        yield i
        i += 2
    }
}
struct Mostar {
    let base: Int
    func arches(_ count: Int) -> yields Int {
        for i in 0..<count { yield self.base + i }
    }
}
func elements(_ values: borrowing [Int; 3]) -> yields Int {
    for v in borrow values { yield v.pointee }
}
func sum<I: ?Owned & core.Iterator>(_ items: I) -> Int where I.Element == Int {
    var total = 0
    for x in consume items { total += x }
    return total
}
func main() -> Int {
    var total = 0
    for x in consume evens(u8(7)) { total += Int(x) }
    let bridge = Mostar(base: 10)
    for a in consume bridge.arches(3) { total += a }
    let values = [7, 8, 7]
    total += sum(elements(values))
    return total
}
)");
}

TEST_CASE("a generic borrowing generator bound before its first use", "[generators]") {
    execute(R"(
import core
func pair<T: Copyable>(_ value: borrowing T, _ n: Int) -> yields Int {
    yield n
    yield n + 1
}
func main() -> Int {
    var total = 0
    var values = pair(true, 33)
    while let value = values.next() { total += value }
    return total
}
)");
}
TEST_CASE("generators yield owned noncopyable values and hold them across suspension",
          "[generators][ownership]") {
    execute(R"(
import core
struct Kapija { let id: Int; deinit { print(self.id) } }
func build(_ ids: [Int; 3]) -> yields Kapija {
    let keep = Kapija(id: 50)
    for i in 0..<3 {
        yield Kapija(id: ids[i])
    }
    print(keep.id + 1)
}
func main() -> Int {
    var total = 0
    for gate in consume build([7, 20, 40]) {
        total += gate.id
    }
    return total
}
)",
            {67, "7\n20\n40\n51\n50\n"});
}

TEST_CASE("generator diagnostics use stable codes and precise ranges",
          "[generators][diagnostics]") {
    using Expected = std::vector<std::pair<std::string, std::string>>;
    CHECK(errors("import core\nfunc windows() -> yields Int {\n    var values = [1, 2, 3]\n"
                 "    let view = borrow values\n    yield view.pointee[0]\n"
                 "    yield view.pointee[1]\n}") == Expected{{"E0231", "yield view.pointee[0]"}});
    CHECK(errors("import core\nfunc each() -> yields Int {\n    let values = [1, 2, 3]\n"
                 "    for v in borrow values { yield v.pointee }\n}") ==
          Expected{{"E0231", "yield v.pointee"}});
    CHECK(errors("import core\nfunc each(_ values: borrowing [Int; 3]) -> yields Int {\n"
                 "    for v in borrow values { yield v.pointee }\n}")
              .empty());
    CHECK(errors("import core\nfunc late() -> Int {\n    yield 67\n    return 0\n}") ==
          Expected{{"E0230", "yield 67"}});
    CHECK(errors("import core\nfunc parse() -> Result<Int, Bool> { return .ok(1) }\n"
                 "func numbers() -> yields Int {\n    let n = parse()?\n    yield n\n}") ==
          Expected{{"E0230", "parse()?"}});
    CHECK(errors("import core\nfunc numbers() -> yields Int { yield 1 }\n"
                 "func main() -> Int {\n    let f = numbers\n    return 0\n}") ==
          Expected{{"E0230", "numbers"}});
    CHECK(errors("import core\nfunc view(_ x: borrowing Int) -> yields Ref<Int> { yield borrow x "
                 "}")
              .front()
              .first == "E0230");
    CHECK(errors("import core\nfunc main() -> yields Int { yield 67 }").front().first == "E0230");
    CHECK(errors("import core\nasync func numbers() -> yields Int { yield 67 }").empty());
    CHECK(errors("func numbers() -> yields Int { yield 67 }") ==
          Expected{{"E0230", "func numbers() -> yields Int { yield 67 }"}});
    CHECK(errors("import core\nfunc numbers() -> yields Int {\n    defer { yield 1 }\n"
                 "    yield 2\n}")
              .front()
              .first == "E0284");
    {
        auto recursive = first_error("import core\nfunc walk(_ n: Int) -> yields Int {\n"
                                     "    if n > 0 {\n        for x in consume walk(n - 1) "
                                     "{ yield x }\n    }\n    yield n\n}");
        CHECK(recursive.code == "E0265");
        CHECK(recursive.message.find("generator 'Main.walk'") != std::string::npos);
    }
    auto c = compile("import core\nfunc windows() -> yields Int {\n    var values = [1, 2, 3]\n"
                     "    let view = borrow values\n    yield view.pointee[0]\n"
                     "    yield view.pointee[1]\n}");
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    REQUIRE(diagnostic.labels.size() == 2);
    CHECK(c->sources.text(diagnostic.labels[0].span) == "borrow values");
    CHECK(c->sources.text(diagnostic.labels[1].span) == "view.pointee[1]");
}

TEST_CASE("valid generators agree with the borrow checker disabled", "[generators]") {
    const std::string source = R"(
import core
func triangle(_ rows: Int) -> yields Int {
    var sum = 0
    for row in 1...rows {
        sum += row
        yield sum
    }
}
func main() -> Int {
    var last = 0
    var count = 0
    var numbers = triangle(11)
    while let value = numbers.next() {
        last = value
        count += 1
    }
    return last + count - 10
}
)";
    for (bool checking : {true, false}) {
        auto c = compile(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module, {}, 5000000);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
    }
}

TEST_CASE("the generators example agrees in every profile and borrow mode",
          "[generators][acceptance]") {
    std::string error;
    auto path =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" / "generators.yugo";
    auto source = read_file(path, error);
    INFO(error);
    REQUIRE(source);
    execute(*source, {67, "mostar\nizmir\nhome\n"});
}

TEST_CASE("an O2 generator loop inlines its step function", "[generators][native]") {
#ifndef YUGO_HAS_LLVM
    SKIP("the LLVM backend is not built");
#else
    auto c = compile(R"(
import core
func counting(_ n: Int) -> yields Int {
    var i = 0
    while i < n {
        yield i
        i += 1
    }
}
func main() -> Int {
    var total = 0
    for i in consume counting(67) { total += 1 }
    return total
}
)",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = llvm_ir(*c, 2);
    INFO(ir);
    CHECK(ir.find(".step") == std::string::npos);
    CHECK(ir.find("ret i32 67") != std::string::npos);
#endif
}

TEST_CASE("Yield<T> helpers yield through the generator that awaits them and return a value",
          "[generators]") {
    Expectation expected;
    expected.output = "-1\n67\n-2\n";
    execute(R"(
import core
effect Saat { func now() -> Int }
struct Sabit: Saat { func now() -> Int { return 4 } }
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
func ciftler(_ a: Int) -> Int uses Yield<Int> {
    yield a
    yield a + 1
    return 2
}
func ic_ice() -> Int uses Yield<Int> {
    let first = await ciftler(10)
    let second = await ciftler(20)
    return first + second
}
func her_biri<T: Copyable>(_ values: borrowing [T; 3]) -> Void uses Yield<T> {
    for i in 0..<3 {
        yield values[i]
    }
}
func kontrol(_ n: Optional<Int>) -> Optional<Int> uses Yield<Int> {
    let value = n?
    yield value
    return .some(value + 1)
}
func zamanli() -> Int uses Yield<Int>, Saat {
    yield Saat.now()
    return 0
}
func gezi(_ values: borrowing [Int; 3]) -> yields Int uses Saat {
    let count = await ic_ice()
    yield count
    await her_biri(values)
    switch await kontrol(.some(5)) {
    case .some(let v): yield v
    case .none: yield 0
    }
    switch await kontrol(.none) {
    case .some(let v): yield v
    case .none: yield 100
    }
    let _ = await zamanli()
}
func kapilar() -> Int uses Yield<Int> {
    let kapija = Kapija(broj: 67)
    yield 1
    yield kapija.broj
    return 0
}
func dis() -> yields Int {
    let _ = await kapilar()
}
func main() -> Int {
    let values = [1, 2, 3]
    var total = 0
    provide Saat = Sabit() {
        for value in consume gezi(values) {
            total += value
        }
    }
    var g = dis()
    switch g.next() {
    case .some(let v): total += v
    case .none: return 0
    }
    print(-1)
    drop(g)
    print(-2)
    return total - 121
}
)",
            expected);
}

TEST_CASE("Yield<T> diagnostics use stable codes and precise ranges", "[generators][diagnostics]") {
    using Expected = std::vector<std::pair<std::string, std::string>>;
    const std::string ikili = "import core\nfunc ikili(_ a: Int) -> Int uses Yield<Int> {\n"
                              "    yield a\n    return 1\n}\n";
    auto first = [&](const std::string& body) { return errors(ikili + body).at(0); };
    CHECK(first("async func f() -> Int { return await ikili(1) }\n").first == "E0230");
    CHECK(first("async func g() -> Int { return 1 }\n"
                "func h() -> yields Int {\n    let x = await g()\n    yield x\n}\n") ==
          std::pair<std::string, std::string>{"E0230", "g()"});
    CHECK(first("func h() -> yields Bool {\n    let x = await ikili(1)\n    yield x == 1\n}\n") ==
          std::pair<std::string, std::string>{"E0230", "ikili(1)"});
    CHECK(first("func h() -> yields Int {\n    let (a, b) = await (ikili(1), ikili(2))\n"
                "    yield a + b\n}\n")
              .first == "E0230");
    CHECK(errors(ikili + "func h() -> Int uses Yield<Int> {\n    yield true\n    return 0\n}\n") ==
          Expected{{"E0203", "true"}});
    CHECK(first("func r(_ n: Int) -> Int uses Yield<Int> {\n"
                "    if n > 0 { let _ = await r(n - 1) }\n    return n\n}\n")
              .first == "E0265");
    CHECK(errors(ikili + "func main() { let f = ikili }\n") == Expected{{"E0230", "ikili"}});
    CHECK(errors(ikili + "async func f() -> Int uses Yield<Int> { return 1 }\n") ==
          Expected{{"E0230", "Yield<Int>"}});
    CHECK(errors(ikili + "func f() -> yields Int uses Yield<Int> { yield 1 }\n") ==
          Expected{{"E0230", "Yield<Int>"}});
    CHECK(errors(ikili + "func main() { let c = { [] () -> Int uses Yield<Int> in return 1 } }\n")
              .at(0) == std::pair<std::string, std::string>{"E0230", "Yield<Int>"});
    CHECK(errors(ikili + "func f(_ x: borrowing Int) -> Int uses Yield<Ref<Int>> { return 1 }\n") ==
          Expected{{"E0230", "Yield<Ref<Int>>"}});
    CHECK(first("func h() -> yields Int {\n    select {\n"
                "    case let a = await ikili(1): yield a\n    }\n}\n")
              .first == "E0230");
    CHECK(first("func uzun(_ v: borrowing [Int; 2]) -> Int uses Yield<Int> {\n"
                "    yield v[0]\n    return 0\n}\n"
                "func h() -> yields Int {\n    let values = [1, 2]\n"
                "    let _ = await uzun(values)\n}\n")
              .first == "E0231");
}

TEST_CASE("async generators await and yield under for await, and stop early",
          "[generators][async]") {
    Expectation expected;
    expected.output = "3\n3\n-1\n";
    execute(R"(
import core
import task
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
async func iki_kat(_ x: Int) -> Int {
    await task.yield_now()
    return x * 2
}
// Awaits and yields; dropped early, it destroys what it holds.
async func sayilar(_ n: Int) -> yields Int {
    let _kapija = Kapija(broj: 3)
    var i = 1
    while i <= n {
        yield await iki_kat(i)
        i += 1
    }
}
// A hand-written asynchronous sequence: pending once before each element.
struct Geri: core.AsyncIterator {
    typealias Element = Int
    var kalan: Int
    var bekledi: Bool
    unsafe mutating func poll_next(_ context: borrowing core.Context) -> core.AsyncNext<Int> {
        if self.kalan == 0 {
            return .done
        }
        if !self.bekledi {
            self.bekledi = true
            context.waker.wake()
            return .pending
        }
        self.bekledi = false
        self.kalan -= 1
        return .ready(self.kalan)
    }
}
func iki(_ a: Int) -> Int uses Yield<Int> {
    yield a
    yield a + 1
    return a + 2
}
async func tekrar<T: Copyable>(_ v: T, _ n: Int) -> yields T {
    var i = 0
    while i < n {
        await task.yield_now()
        yield v
        i += 1
    }
}
async func yardimli() -> yields Int {
    let r = await iki(10)
    await task.yield_now()
    yield r
}
async func ic_ice() -> yields Int {
    for await a in tekrar(3, 2) {
        for await b in yardimli() {
            yield a * b
        }
    }
}
struct Sayac {
    var n: Int
    async func say(_ k: Int) -> yields Int {
        var i = 0
        while i < k {
            await task.yield_now()
            yield self.n + i
            i += 1
        }
    }
}
// Unlike a generator, it stays in place once polled: a borrow of its local survives a yield.
async func pencereler() -> yields Int {
    let values = [10, 20, 37]
    for v in borrow values {
        await task.yield_now()
        yield v.pointee
    }
}
async func drain<S: core.AsyncIterator>(_ s: S) -> Int where S.Element == Int {
    var t = 0
    for await x in consume s {
        t += x
    }
    return t
}
async func topla() -> Int {
    var total = 0
    _ = sayilar(3)
    for await x in sayilar(4) {
        total += x
    }
    for await y in sayilar(100) {
        if y > 4 {
            break
        }
        total += y
    }
    for await z in Geri(kalan: 6, bekledi: false) {
        total += z
    }
    dis: for await a in tekrar(1, 2) {
        for await b in tekrar(2, 5) {
            total += a * b
            continue dis
        }
    }
    for await p in ic_ice() {
        total += p
    }
    let sayac = Sayac(n: 100)
    for await q in sayac.say(2) {
        total += q
    }
    total += await drain(tekrar(5, 3))
    for await w in pencereler() {
        total += w
    }
    return total
}
func main() -> Int {
    let t = task.block_on(topla())
    print(-1)
    return t - 459
}
)",
            expected);
}

TEST_CASE("async generator diagnostics use stable codes and precise ranges",
          "[generators][diagnostics]") {
    const std::string sayilar =
        "import core\nimport task\n"
        "async func g() -> yields Int { await task.yield_now(); yield 67 }\n"
        "func s() -> yields Int { yield 67 }\n";
    auto loop = [&](const std::string& head) {
        return sayilar + "async func f() -> Int {\n    var t = 0\n" + head +
               " { t += x }\n    return t\n}\nfunc main() {}\n";
    };
    CHECK(errors(loop("    for x in g()")) ==
          std::vector<std::pair<std::string, std::string>>{{"E0258", "g()"}});
    auto plain = loop("    for x in g()");
    auto c = compile(plain);
    std::string fixed = plain;
    for (const auto& d : c->diagnostics.all()) {
        for (const auto& fix : d.fixes) {
            if (fix.machine_applicable) {
                fixed.replace(fix.span.begin, fix.span.end - fix.span.begin, fix.replacement);
            }
        }
    }
    CHECK(fixed == loop("    for await x in g()"));
    CHECK(errors(fixed).empty());
    CHECK(errors(loop("    for await x in s()")) ==
          std::vector<std::pair<std::string, std::string>>{{"E0258", "s()"}});
    CHECK(errors(loop("    for await x in 0..<3")) ==
          std::vector<std::pair<std::string, std::string>>{{"E0258", "0..<3"}});
    CHECK(errors(loop("    let a = g()\n    for await x in a")) ==
          std::vector<std::pair<std::string, std::string>>{{"E0258", "a"}});
    CHECK(errors(loop("    var a = g()\n    for await x in borrow a")) ==
          std::vector<std::pair<std::string, std::string>>{{"E0258", "borrow a"}});
    CHECK(errors(loop("    let a = g()\n    for await x in consume a")).empty());
    CHECK(errors(sayilar + "func main() -> Int {\n    var t = 0\n"
                           "    for await x in g() { t += x }\n    return t\n}\n")
              .front()
              .first == "E0263");
    CHECK(errors(sayilar + "async func f() -> Int { return await g() }\nfunc main() {}\n") ==
          std::vector<std::pair<std::string, std::string>>{{"E0230", "g()"}});
    CHECK(errors(sayilar + "func main() -> Int { return task.block_on(g()) }\n").front().first ==
          "E0250");
    CHECK(errors(sayilar + "async func f() -> Int {\n"
                           "    defer { for await x in g() { print(x) } }\n    return 1\n}\n"
                           "func main() {}\n")
              .front()
              .first == "E0284");
    CHECK(errors(sayilar + "async func v(_ a: borrowing [Int; 2]) -> yields ReadSpan<Int> {\n"
                           "    yield a.span()\n}\nfunc main() {}\n")
              .front()
              .first == "E0263");
}
