#include "borrow_harness.h"
#include "gpu_support.h"
#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/format.h"
#include "yugo/interpreter.h"
#include "yugo/system_host.h"
#include <algorithm>
#include <cctype>
#include <sstream>

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
std::unique_ptr<Compilation> check(const std::string& source) {
    CompileOptions options;
    options.load_module = collection_test::library;
    return compile_for_host({{"effects.yugo", source}}, options);
}
Codes errors(const std::string& source) {
    auto c = check(source);
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
std::string fixed(const std::string& source) {
    auto c = check(source);
    std::vector<FixIt> fixes;
    for (const auto& d : c->diagnostics.all()) {
        for (const auto& fix : d.fixes) {
            if (fix.machine_applicable && fix.group == 0) {
                fixes.push_back(fix);
            }
        }
    }
    std::sort(fixes.begin(), fixes.end(),
              [](const FixIt& a, const FixIt& b) { return a.span.begin > b.span.begin; });
    auto text = source;
    for (const auto& fix : fixes) {
        text.replace(fix.span.begin, fix.span.end - fix.span.begin, fix.replacement);
    }
    return text;
}
}

TEST_CASE("effect declarations and uses clauses check and leave programs unchanged",
          "[effects][native]") {
    test::check_native_parity(R"(effect Clock: Sync {
    func monotonic() -> Int
}
effect Entropy {
    mutating func fill() -> Int
}
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
protocol Sofra {
    func serve(_ n: Int) -> Int uses Clock
}
struct Kebab: Sofra {
    func serve(_ n: Int) -> Int uses Clock { return n }
}
func renew_belgrade(_ n: Int) -> Int uses Entropy, Clock {
    const if true { return n } else { return 0 }
}
@default_handler(Clock) func os_clock() -> FixedClock { return FixedClock(tick: 67) }
func main() -> Int {
    return FixedClock(tick: 67).monotonic()
}
)",
                              67);
}

TEST_CASE("invalid effect declarations report E0702", "[effects]") {
    CHECK(errors(R"(protocol Plain { func f() -> Int }
effect Clock: Copyable, Plain {
    static func make() -> Int
    func same(_ other: Self) -> Bool
    func view() -> Ref<Int> from self
    func inner() uses Clock
}
protocol Child: Clock {}
effect Hidden { associatedtype Item }
func main() {}
)") == Codes{{"E0714", "Copyable"},
             {"E0714", "Plain"},
             {"E0702", "func"},
             {"E0702", "func"},
             {"E0702", "func"},
             {"E0702", "func"},
             {"E0702", "protocol Child: Clock {}"},
             {"E0702", "associatedtype Item"}});
    CHECK(errors(R"(protocol Plain { func f() -> Int }
effect Clock { func monotonic() -> Int }
struct Sat: Clock { func monotonic() -> Int { return 67 } }
@default_handler(Plain) func a() -> Sat { return Sat() }
@default_handler(Clock) func b(_ n: Int) -> Sat { return Sat() }
@default_handler(Clock) func c() -> Int { return 67 }
@default_handler(Clock) func d() -> Sat { return Sat() }
@default_handler(Clock) func e() -> Sat { return Sat() }
func main() {}
)") == Codes{{"E0702", "default_handler"},
             {"E0702", "default_handler"},
             {"E0702", "default_handler"},
             {"E0702", "default_handler"}});
}

TEST_CASE("uses clauses name visible effects once (E0701, E0242)", "[effects]") {
    auto source = R"(protocol Plain { func f() -> Int }
effect Clock { func monotonic() -> Int }
func ohrid() -> Int uses Plain, Missing, Clock, Clock { return 67 }
effect Priv { func y() }
public effect Pub { func x() }
public func mostar() uses Priv, Pub {}
func main() {}
)";
    CHECK(errors(source) ==
          Codes{{"E0701", "Plain"}, {"E0701", "Missing"}, {"E0701", "Clock"}, {"E0242", "Priv"}});
    auto repaired = fixed(source);
    CHECK(repaired.find("func ohrid() -> Int uses Clock { return 67 }") != std::string::npos);
    CHECK(errors(repaired) == Codes{{"E0242", "Priv"}});
}

TEST_CASE("roots, const, C-linked and GPU entries cannot declare uses (E0703)", "[effects]") {
    auto source = R"(effect Clock { func monotonic() -> Int }
const func izmir() -> Int uses Clock { return 1 }
@extern("C") unsafe func konya() uses Clock
@export("C") func bursa() uses Clock {}
@test func trabzon() uses Clock {}
spec func edirne(_ n: Int) -> Bool uses Clock { return true }
func main() -> Int uses Clock { return 67 }
)";
    auto c = check(source);
    std::vector<std::string> messages;
    for (const auto& d : c->diagnostics.all()) {
        CHECK(d.code == "E0703");
        REQUIRE(d.fixes.size() == 1);
        CHECK(d.fixes[0].machine_applicable);
        messages.push_back(d.message);
    }
    std::sort(messages.begin(), messages.end());
    CHECK(messages ==
          std::vector<std::string>{"'uses' is not allowed on a @test function",
                                   "'uses' is not allowed on a C-linked function",
                                   "'uses' is not allowed on a C-linked function",
                                   "'uses' is not allowed on a const function",
                                   "'uses' is not allowed on a specification or proof function",
                                   "'uses' is not allowed on main"});
    auto repaired = fixed(source);
    CHECK(repaired.find("uses") == std::string::npos);
    CHECK(errors(repaired).empty());
}

TEST_CASE("verified code cannot use, install or contract effects yet (E0703, E0400, E0413)",
          "[effects]") {
    auto declared = R"(effect Saat { func tik() -> Int }
@verify func nis(_ n: Int) -> Int uses Saat requires n >= 0 ensures result >= 0 { return n }
func main() -> Int { return 67 }
)";
    auto nis = check(declared);
    REQUIRE(nis->diagnostics.all().size() == 1);
    const auto& verified = nis->diagnostics.all().front();
    CHECK(verified.code == "E0703");
    CHECK(verified.message == "'uses' is not allowed on a verified function");
    CHECK(nis->sources.text(verified.span) == "uses Saat");
    REQUIRE(verified.fixes.size() == 1);
    CHECK(verified.fixes[0].machine_applicable);
    CHECK(fixed(declared).find("uses") == std::string::npos);

    auto installed = R"(effect Saat { func tik() -> Int }
struct SabitSaat: Saat {
    func tik() -> Int { return 67 }
}
func oku() -> Int uses Saat { return Saat.tik() }
@verify func pirot(_ n: Int) -> Int requires n >= 0 ensures result >= 0 {
    provide Saat = SabitSaat() {
        let _read = oku()
    }
    return n
}
func main() -> Int { return pirot(67) }
)";
    CHECK(errors(installed) == Codes{{"E0400", "provide Saat = SabitSaat()"}});

    auto contracted = R"(effect Sayac {
    func next() -> Int ensures result >= 0
}
func main() -> Int { return 67 }
)";
    CHECK(errors(contracted) == Codes{{"E0413", "ensures result >= 0"}});

    const std::vector<std::pair<const char*, std::string>> json_cases = {
        {declared, "E0703"}, {installed, "E0400"}, {contracted, "E0413"}};
    for (const auto& [source, code] : json_cases) {
        auto c = check(source);
        auto json = c->diagnostics.render_json(c->sources);
        CHECK(json.starts_with("{\"schemaVersion\":1,\"diagnostics\":["));
        CHECK(json.find("\"code\":\"" + code + "\"") != std::string::npos);
    }
}

TEST_CASE("witnesses use exactly their requirement's effects (E0704)", "[effects]") {
    auto source = R"(effect Clock { func monotonic() -> Int }
effect Entropy { mutating func fill() -> Int }
protocol Sofra {
    func serve() -> Int uses Clock
    func clear() -> Int
    func taste() -> Int uses Clock, Entropy
}
struct Kebab: Sofra {
    func serve() -> Int { return 1 }
    func clear() -> Int uses Clock { return 2 }
    func taste() -> Int uses Entropy where Int: Copyable { return 3 }
}
func main() {}
)";
    CHECK(errors(source) ==
          Codes{{"E0704", "func serve() -> Int { return 1 }"},
                {"E0704", "func clear() -> Int uses Clock { return 2 }"},
                {"E0704", "func taste() -> Int uses Entropy where Int: Copyable { return "
                          "3 }"}});
    auto repaired = fixed(source);
    CHECK(repaired.find("func serve() -> Int uses Clock { return 1 }") != std::string::npos);
    CHECK(repaired.find("func clear() -> Int { return 2 }") != std::string::npos);
    CHECK(repaired.find("func taste() -> Int uses Clock, Entropy where") != std::string::npos);
    CHECK(errors(repaired).empty());
}

TEST_CASE("bodies of functions that use effects are checked when unused", "[effects]") {
    CHECK(errors(R"(effect Clock { func monotonic() -> Int }
func sarajevo() -> Int uses Clock { return true }
func main() {}
)") == Codes{{"E0203", "true"}});
}

TEST_CASE("source main retains default effect handlers in test builds", "[effects][test-runner]") {
    const std::string source = R"(import core
effect Saat { func read() -> Int }
struct Ankara: Saat { func read() -> Int { return 67 } }
@default_handler(Saat) func ankara_clock() -> Ankara { return Ankara() }
func belgrade_read() -> Int uses Saat { return Saat.read() }
func main() -> Int { return belgrade_read() }
@test func sarajevo_entry() { assert(main() == 67) }
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        CompileOptions options;
        options.load_module = collection_test::library;
        options.profile = profile;
        options.test = true;
        auto c = compile_for_host({{"ankara.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        REQUIRE(c->module.tests.size() == 1);
        mir::InterpretOptions run_options;
        run_options.entry = c->module.tests[0].entry;
        auto result = mir::interpret(c->module, run_options);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 0);
    }
}

namespace {
const std::string saat = R"(effect Clock {
    func monotonic() -> Int
}
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
)";
}

TEST_CASE("performs reach the provided handler through calls", "[effects][native]") {
    test::check_native_parity(saat + R"(
func ohrid() -> Int uses Clock { return Clock.monotonic() + 7 }
func mostar(_ n: Int) -> Int uses Clock { return ohrid() + n }
func main() -> Int {
    provide Clock = FixedClock(tick: 50) {
        return mostar(10)
    }
}
)",
                              67);
}

TEST_CASE("an inner provide shadows an outer one for its block", "[effects][native]") {
    test::check_native_parity(saat + R"(
func read_izmir() -> Int uses Clock { return Clock.monotonic() }
func main() -> Int {
    var total = 0
    provide Clock = FixedClock(tick: 60) {
        total += read_izmir()
        provide Clock = FixedClock(tick: 3) {
            total += read_izmir() + read_izmir()
        }
        total += read_izmir() - 59
    }
    return total
}
)",
                              67);
}

TEST_CASE("an owned handler is dropped after the body's locals", "[effects][native]") {
    test::check_native_parity(R"(effect Clock { func monotonic() -> Int }
struct Saat: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
    deinit { print(self.tick) }
}
struct Kapija { let id: Int; deinit { print(self.id) } }
func main() -> Int {
    provide Clock = Saat(tick: 2) {
        let kapija = Kapija(id: 1)
        print(Clock.monotonic() + kapija.id)
    }
    return 67
}
)",
                              67, "3\n1\n2\n");
}

TEST_CASE("lent handlers: '&' mutates in place, 'borrow' shares", "[effects][native]") {
    test::check_native_parity(R"(effect Counter { mutating func next() -> Int }
effect Clock { func monotonic() -> Int }
struct Sayac: Counter {
    var n: Int
    mutating func next() -> Int { self.n += 1; return self.n }
}
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
func tick_bursa() -> Int uses Counter { return Counter.next() }
func both() -> Int uses Clock, Counter { return Clock.monotonic() + tick_bursa() }
func main() -> Int {
    var counter = Sayac(n: 60)
    let clock = FixedClock(tick: 0)
    provide Counter = &counter, Clock = borrow clock {
        for _ in 0..<5 { _ = both() }
    }
    provide Counter = &counter { _ = tick_bursa() }
    counter.n += 1
    return counter.n
}
)",
                              67);
}

TEST_CASE("roots use an effect's default handler", "[effects][native]") {
    test::check_native_parity(saat + R"(
@default_handler(Clock) func os_clock() -> FixedClock { return FixedClock(tick: 30) }
let start: Int = ohrid()
func ohrid() -> Int uses Clock { return Clock.monotonic() }
func main() -> Int {
    var total = start
    total += ohrid()
    provide Clock = FixedClock(tick: 7) { total += ohrid() }
    return total
}
)",
                              67);
}

TEST_CASE("handler types specialize; methods and requirements carry evidence",
          "[effects][native]") {
    test::check_native_parity(saat + R"(
struct Double: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick * 2 }
}
protocol Sofra { func serve() -> Int uses Clock }
struct Kebab: Sofra {
    let extra: Int
    func serve() -> Int uses Clock { return Clock.monotonic() + self.extra }
}
func feast<T: Sofra>(_ t: borrowing T) -> Int uses Clock { return t.serve() }
func staged() -> Int uses Clock {
    const if true { return Clock.monotonic() } else { return 0 }
}
func main() -> Int {
    let kebab = Kebab(extra: 1)
    var total = 0
    provide Clock = FixedClock(tick: 10) { total += feast(kebab) + staged() }
    provide Clock = Double(tick: 11) { total += feast(kebab) + staged() }
    return total + 1
}
)",
                              67);
}

TEST_CASE("a missing handler reports E0700 with a fix-it declaring the effect", "[effects]") {
    auto source = saat + R"(
func ohrid() -> Int { return Clock.monotonic() }
func mostar() -> Int { return ohrid() + ohrid() }
func main() -> Int {
    provide Clock = FixedClock(tick: 67) { return mostar() }
}
)";
    CHECK(errors(source) == Codes{{"E0700", "Clock"}});
    auto once = fixed(source);
    CHECK(once.find("func ohrid() -> Int uses Clock {") != std::string::npos);
    CHECK(errors(once) == Codes{{"E0700", "ohrid()"}});
    auto twice = fixed(once);
    CHECK(twice.find("func mostar() -> Int uses Clock {") != std::string::npos);
    CHECK(errors(twice).empty());
    CHECK(errors(saat + "func main() -> Int { return Clock.monotonic() }\n") ==
          Codes{{"E0700", "Clock"}});
}

TEST_CASE("invalid handler bindings report E0706", "[effects]") {
    CHECK(errors(saat + R"(effect Counter { mutating func next() -> Int }
struct Sayac: Counter {
    var n: Int
    mutating func next() -> Int { self.n += 1; return self.n }
}
func main() {
    let fixed = Sayac(n: 1)
    var counter = Sayac(n: 1)
    provide Clock = 67 {}
    provide Counter = borrow counter {}
    provide Counter = &fixed {}
    provide Clock = FixedClock(tick: 1), Clock = FixedClock(tick: 2) {}
    provide Clock = &FixedClock(tick: 3) {}
}
)") == Codes{{"E0706", "67"},
             {"E0706", "borrow counter"},
             {"E0706", "fixed"},
             {"E0706", "Clock"},
             {"E0706", "FixedClock(tick: 3)"}});
}

TEST_CASE("a declared effect the body never needs warns W0006", "[effects]") {
    auto source = saat + R"(effect Entropy { mutating func fill() -> Int }
func trabzon() -> Int uses Clock, Entropy { return Clock.monotonic() }
func main() {}
)";
    auto c = check(source);
    std::vector<std::string> codes;
    for (const auto& d : c->diagnostics.all()) {
        codes.push_back(d.code);
    }
    REQUIRE(codes == std::vector<std::string>{"W0006"});
    const auto& warning = c->diagnostics.all()[0];
    REQUIRE(warning.fixes.size() == 1);
    CHECK_FALSE(warning.fixes[0].machine_applicable);
    CHECK(c->sources.text(warning.fixes[0].span) == ", Entropy");
}

TEST_CASE("effects combine with explicit generics, staging, recursion and generic handlers",
          "[effects][native]") {
    test::check_native_parity(R"(effect Clock { func monotonic() -> Int }
effect Log { mutating func record(_ value: Int, into total: inout Int) -> Bool }
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
struct Wrapped<C: Clock>: Clock {
    let inner: C
    func monotonic() -> Int { return self.inner.monotonic() + 1 }
}
struct Defter: Log {
    var count: Int
    mutating func record(_ value: Int, into total: inout Int) -> Bool {
        self.count += 1
        total += value
        return true
    }
}
func pick<T: Copyable>(_ x: T, _ y: T) -> T uses Clock {
    if Clock.monotonic() > 0 { return x }
    return y
}
func staged<T>(_ x: borrowing T) -> Int uses Clock {
    const if #size_of(T) == 8 { return Clock.monotonic() } else { return 0 }
}
func fib(_ n: Int) -> Int uses Clock {
    if n < 2 { return Clock.monotonic() }
    return fib(n - 1) + fib(n - 2)
}
struct Kutija<T> {
    let value: T
    func get(_ n: Int) -> Int uses Clock { return n + Clock.monotonic() }
}
func logAll(_ total: inout Int) -> Int uses Log {
    _ = Log.record(3, into: &total)
    _ = Log.record(4, into: &total)
    return total
}
func main() -> Int {
    var total = 0
    provide Clock = Wrapped<FixedClock>(inner: FixedClock(tick: 0)) {
        total += pick(10, 20) + pick<Int>(1, 2)
        total += staged(total) + staged(true)
        total += fib(5) + Kutija<Int>(value: 3).get(10)
    }
    var defter = Defter(count: 0)
    var sum = 0
    provide Log = &defter { total += logAll(&sum) }
    return total + defter.count * 14 + 1
}
)",
                              67);
}

TEST_CASE("leaving a provide early drops its handler on every path", "[effects][native]") {
    test::check_native_parity(R"(effect Clock { func monotonic() -> Int }
struct Saat: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
    deinit { print(self.tick) }
}
func early(_ n: Int) -> Int {
    provide Clock = Saat(tick: 100 + n) {
        if n > 0 { return Clock.monotonic() }
    }
    return 0
}
func main() -> Int {
    var total = 0
    for i in 0..<4 {
        provide Clock = Saat(tick: i) {
            if i == 1 { continue }
            if i == 3 { break }
            total += Clock.monotonic()
        }
    }
    total += early(1) - 101
    total += early(0)
    return total + 65
}
)",
                              67, "0\n1\n2\n3\n101\n100\n");
}

TEST_CASE("methods get E0700 fix-its; unknown operations are E0201", "[effects]") {
    auto source = saat + R"(struct Kasa {
    let n: Int
    func read() -> Int { return Clock.monotonic() + self.n }
}
func mostar() -> Int uses Clock { return Clock.tick() }
func main() {}
)";
    CHECK(errors(source) == Codes{{"E0700", "Clock"}, {"E0201", "Clock.tick"}});
    CHECK(fixed(source).find("func read() -> Int uses Clock { return") != std::string::npos);
}

TEST_CASE("dynamic handlers dispatch through witness tables", "[effects][native]") {
    collection_test::execute(R"(import core
effect Clock { func monotonic() -> Int }
effect Counter { mutating func next() -> Int }
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
struct Double: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick * 2 }
}
struct Sayac: Counter {
    var n: Int
    mutating func next() -> Int { self.n += 1; return self.n }
}
func ohrid() -> Int uses Clock { return Clock.monotonic() + 1 }
func count_konya() -> Int uses Counter { return Counter.next() }
func choose(_ n: Int) -> Unique<any Clock> {
    if n > 0 { return Unique<any Clock>(core.unique(FixedClock(tick: 20))) }
    return Unique<any Clock>(core.unique(Double(tick: 3)))
}
func main() -> Int {
    var total = 0
    provide Clock = choose(1) { total += ohrid() + Clock.monotonic() }
    let erased = choose(0)
    provide Clock = borrow erased.pointee { total += ohrid() - 1 }
    let shared = Shared<any Clock & Send & Sync>(core.shared(FixedClock(tick: 5)))
    provide Clock = shared { total += ohrid() }
    provide Counter = Unique<any Counter>(core.unique(Sayac(n: 12))) {
        _ = count_konya()
        total += count_konya()
    }
    return total
}
)");
}

TEST_CASE("handlers reached through read-only references cannot serve mutating effects",
          "[effects]") {
    CHECK(errors(R"(import core
effect Counter { mutating func next() -> Int }
struct Sayac: Counter {
    var n: Int
    mutating func next() -> Int { self.n += 1; return self.n }
}
func main() {
    let shared = core.shared(Sayac(n: 1))
    provide Counter = shared {}
}
)") == Codes{{"E0706", "shared"}});
}

TEST_CASE("closures capture the enclosing handler with [E]", "[effects][native]") {
    test::check_native_parity(R"(effect Clock { func monotonic() -> Int }
effect Counter { mutating func next() -> Int }
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
struct Sayac: Counter {
    var n: Int
    mutating func next() -> Int { self.n += 1; return self.n }
}
func fold_sarajevo<F: ?Owned & Call<(Int) -> Int>>(_ count: Int, _ f: borrowing F) -> Int {
    var total = 0
    for i in 0..<count { total += f(i) }
    return total
}
func sum_bursa() -> Int uses Clock {
    return fold_sarajevo(3, { [Clock] (i: Int) -> Int in return i + Clock.monotonic() })
}
func count_edirne() -> Int uses Counter {
    var bump = { [Counter] mutating () -> Int in return Counter.next() }
    _ = bump()
    return bump()
}
func consumed() -> Int uses Clock {
    let once = { [Clock, extra = 1] consuming () -> Int in return Clock.monotonic() + extra }
    return (consume once)()
}
func nested() -> Int uses Clock {
    let outer = { [Clock] () -> Int in
        let inner = { [Clock] () -> Int in return Clock.monotonic() }
        return inner() + 1
    }
    return outer()
}
func main() -> Int {
    provide Clock = FixedClock(tick: 10), Counter = Sayac(n: 0) {
        return sum_bursa() + count_edirne() + consumed() + nested() + 10
    }
}
)",
                              67);
}

TEST_CASE("closures report missing captures and read-only captured handlers", "[effects]") {
    auto source = saat + R"(func ohrid() -> Int uses Clock {
    let read = { [] () -> Int in return Clock.monotonic() }
    return read()
}
func main() {}
)";
    CHECK(errors(source) == Codes{{"E0700", "Clock"}});
    auto repaired = fixed(source);
    CHECK(repaired.find("{ [Clock] () -> Int in") != std::string::npos);
    CHECK(errors(repaired).empty());
    CHECK(errors(R"(effect Counter { mutating func next() -> Int }
func tick() -> Int uses Counter {
    let read = { [Counter] () -> Int in return Counter.next() }
    return read()
}
func main() {}
)") == Codes{{"E0206", "Counter"}});
}

TEST_CASE("async functions and generators hold evidence in their frames", "[effects][native]") {
    collection_test::execute(R"(import core
import task
effect Clock { func monotonic() -> Int }
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
async func sarajevo() -> Int uses Clock {
    await task.yield_now()
    return Clock.monotonic()
}
async func istanbul() -> Int uses Clock {
    let first = await sarajevo()
    return first + Clock.monotonic()
}
func fill() -> yields Int uses Clock {
    yield Clock.monotonic()
    yield 7
}
func main() -> Int {
    provide Clock = FixedClock(tick: 20) {
        var total = task.block_on(istanbul())
        for value in consume fill() { total += value }
        return total
    }
}
)");
}

TEST_CASE("kernels install concrete handlers; dynamic ones cannot run on the GPU",
          "[effects][gpu][simulator]") {
    gpu_test::simulate(R"(import gpu
effect Scale { func factor() -> f32 }
struct Twice: Scale { func factor() -> f32 { return 2.0 } }
func scaled(_ v: f32) -> f32 uses Scale { return v * Scale.factor() }
@kernel
func kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let i = t.global_index
    guard Int(i.value) < x.count else { return }
    provide Scale = Twice() { y.write(i, scaled(x[i.value])) }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 64)?
    var ys = device.buffer<f32>(count: 64)?
    let w = xs.write()
    for i in 0..<64 { w[i] = f32(i) }
    device.run(kotor, grid: (64, 1, 1), group: (32, 1, 1), (xs.read(), ys.write()))?
    let r = ys.read()
    return .ok(Int(r[33]) + 1)
}
func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): return 1 } }
)");
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = gpu_test::compile_source(R"(import gpu
effect Scale { func factor() -> f32 }
struct Twice: Scale { func factor() -> f32 { return 2.0 } }
func scaled(_ v: f32) -> f32 uses Scale { return v * Scale.factor() }
@kernel
func kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let twice = Twice()
    let erased = Ref<any Scale>(borrow twice)
    provide Scale = erased { y.write(t.global_index, scaled(1.0)) }
}
func main() {}
)",
                                                options);
    bool dynamic = false;
    for (const auto& diagnostic : compilation->diagnostics.all()) {
        dynamic |= diagnostic.code == "E0603" &&
                   diagnostic.message.find("dynamic protocol values") != std::string::npos;
    }
    CHECK(dynamic);
}

TEST_CASE("contextual allocators serve the convenience factories inside provide",
          "[effects][context][native]") {
    collection_test::execute(R"yugo(import core
func main() -> Int {
    let arena = core.arena(capacity: 4096)
    var total = 0
    provide core.Alloc = core.arena_allocator(arena) {
        let owner = core.shared(60)
        var values = core.buffer<Int>(capacity: 4)
        values.append(7)
        assert(!core.reset_arena(arena))     // both live in the arena
        total = owner.pointee + values.at(0).pointee
    }
    assert(core.reset_arena(arena))          // and were released with the block
    let outside = core.shared(0)
    assert(core.reset_arena(arena))          // the system allocator again
    return total + outside.pointee
}
)yugo");
}

TEST_CASE("context slots read as empty until installed, on every thread",
          "[effects][context][native]") {
    collection_test::execute(R"yugo(import core
func main() -> Int {
    let arena = core.arena(capacity: 4096)
    let before = core.shared(60)
    let first = core.spawn_closure({ [arena] consuming () -> Int in
        let held = core.shared(1)
        return if core.reset_arena(arena) { held.pointee } else { 100 }
    })
    if core.join(consume first) != 1 { return 1 }
    var total = 0
    provide core.Alloc = core.arena_allocator(arena) {
        let held = core.shared(2)
        if core.reset_arena(arena) { return 2 }
        total = held.pointee
        drop(held)
        // A thread started here inherits the arena.
        let inherited = core.spawn_closure({ [arena] consuming () -> Int in
            let inner = core.shared(3)
            return if core.reset_arena(arena) { 100 } else { inner.pointee }
        })
        total += core.join(consume inherited)
    }
    let after = core.spawn_closure({ [arena] consuming () -> Int in
        let held = core.shared(4)
        return if core.reset_arena(arena) { held.pointee } else { 100 }
    })
    total += core.join(consume after)
    if !core.reset_arena(arena) { return 3 }
    return before.pointee + total - 2
}
)yugo");
}

TEST_CASE("a contextual console captures print, io output and the default log",
          "[effects][context][native]") {
    collection_test::execute(R"yugo(import core
import io
import sync
struct Kayit: core.ConsoleWriter {
    let bytes: sync.Atomic<Int>
    let lines: sync.Atomic<Int>
    func write(_ stream: core.ConsoleStream, _ data: ReadSpan<u8>) {
        _ = self.bytes.fetch_add(data.count, ordering: .relaxed)
        for i in 0..<data.count {
            if data[i] == 10 { _ = self.lines.fetch_add(1, ordering: .relaxed) }
        }
    }
}
func main() -> Int {
    let kayit = sync.shared(Kayit(bytes: sync.atomic(0), lines: sync.atomic(0)))
    provide core.Console = sync.Shared<any core.ConsoleWriter & Send & Sync>(kayit) {
        print(67)                          // "67\n"
        print(1.5)                         // "1.5\n"
        io.print_line("\(true)")            // "true\n"
        core.log(.warning, "sarajevo")     // "warning: sarajevo\n"
        core.log(.info, "ignored")
        let worker = core.scoped_spawn({ [] consuming () -> Int in
            print(7)                       // "7\n", inherited by the thread
            return 0
        })
        _ = core.join_scoped(consume worker)
    }
    print(0)
    let lines = kayit.pointee.lines.load(ordering: .relaxed)
    let bytes = kayit.pointee.bytes.load(ordering: .relaxed)
    assert(lines == 5)
    assert(bytes == 3 + 4 + 5 + 18 + 2)
    return 62 + lines
}
)yugo");
}

TEST_CASE("a contextual logger decides before messages are formatted",
          "[effects][context][native]") {
    collection_test::execute(R"yugo(import core
import sync
struct Defter: core.Logger {
    let written: sync.Atomic<Int>
    func enabled(_ level: core.LogLevel) -> Bool { return level >= .info }
    func write(_ level: core.LogLevel, _ text: ReadSpan<u8>) {
        _ = self.written.fetch_add(text.count, ordering: .relaxed)
    }
}
func main() -> Int {
    let defter = sync.shared(Defter(written: sync.atomic(0)))
    provide core.Log = sync.Shared<any core.Logger & Send & Sync>(defter) {
        core.log(.debug, "skipped")
        core.log(.info, "ankara \(60)")
        core.log(.error, "i")
    }
    return defter.pointee.written.load(ordering: .relaxed) + 57
}
)yugo");
}

TEST_CASE("contextual effects need neither uses nor captures (E0701)", "[effects][context]") {
    const std::string source = R"yugo(import core
func skopje() -> Int uses core.Alloc { return 67 }
func tetovo() {
    _ = { [core.Log] () -> Int in return 67 }
}
func main() {}
)yugo";
    CHECK(errors(source) == Codes{{"E0701", "core.Alloc"}, {"E0701", "core.Log"}});
    auto c = check(source);
    for (const auto& d : c->diagnostics.all()) {
        INFO(d.message);
        CHECK(d.message.find("is contextual") != std::string::npos);
    }
    CHECK(fixed(source).find("func skopje() -> Int {") != std::string::npos);
}

TEST_CASE("contextual handlers are host-only", "[effects][context][gpu]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = gpu_test::compile_source(R"yugo(import core
import gpu
@kernel
func trabzon(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<f32>) {
    core.log(.warning, 67)
    y.write(t.global_index, 1.0)
}
func main() {}
)yugo",
                                                options);
    REQUIRE_FALSE(compilation->ok());
    bool host_only = false;
    for (const auto& diagnostic : compilation->diagnostics.all()) {
        host_only |= diagnostic.code == "E0603" &&
                     compilation->sources.text(diagnostic.span) == "core.log(.warning, 67)" &&
                     diagnostic.message.find("contextual handlers") != std::string::npos;
    }
    CHECK(host_only);
}

namespace {
const std::string bitola_ohrid = R"yugo(import core
import sync
import task

static let bitola_yazilan: sync.Atomic<Int> = sync.atomic(0)
static let ohrid_yazilan: sync.Atomic<Int> = sync.atomic(0)
static let bitola_biten: sync.Atomic<Int> = sync.atomic(0)
struct BitolaKayit: core.Logger {
    let n: Int
    func enabled(_ level: core.LogLevel) -> Bool { return true }
    func write(_ level: core.LogLevel, _ text: ReadSpan<u8>) {
        _ = bitola_yazilan.fetch_add(1, ordering: .relaxed)
    }
    deinit { _ = bitola_biten.fetch_add(1, ordering: .relaxed) }
}
struct OhridKayit: core.Logger {
    func enabled(_ level: core.LogLevel) -> Bool { return true }
    func write(_ level: core.LogLevel, _ text: ReadSpan<u8>) {
        _ = ohrid_yazilan.fetch_add(1, ordering: .relaxed)
    }
}
func bitola() -> Int { return bitola_yazilan.load(ordering: .relaxed) }
func ohrid() -> Int { return ohrid_yazilan.load(ordering: .relaxed) }
)yugo";
}

TEST_CASE("a contextual provide stays installed across await and yield in its frame only",
          "[effects][context][native]") {
    collection_test::execute(bitola_ohrid + R"yugo(
async func adim() -> Int {
    core.log(.info, "inside before")
    await task.yield_now()
    core.log(.info, "inside after")
    return 1
}
async func kapsam() -> Int {
    provide core.Log = core.logger(BitolaKayit(n: 1)) {
        core.log(.info, "a")
        await task.yield_now()
        core.log(.info, "b")
        return await adim()
    }
}
async func diger() -> Int {
    core.log(.info, "diger")
    await task.yield_now()
    core.log(.info, "diger 2")
    return 1
}
async func ikisi() -> (Int, Int) {
    return await (kapsam(), diger())
}
func main() -> Int {
    provide core.Log = core.logger(OhridKayit()) {
        let (a, b) = task.block_on(ikisi())
        core.log(.info, "outer")
        if a + b != 2 { return 0 }
        return bitola() * 16 + ohrid()
    }
}
)yugo");
    collection_test::execute(bitola_ohrid + R"yugo(
func uretici() -> yields Int {
    provide core.Log = core.logger(BitolaKayit(n: 2)) {
        core.log(.info, "g1")
        yield 1
        core.log(.info, "g2")
        yield 2
    }
}
func main() -> Int {
    provide core.Log = core.logger(OhridKayit()) {
        var total = 0
        for value in consume uretici() {
            core.log(.info, "c")
            total += value
        }
        return bitola() * 30 + ohrid() * 2 + total
    }
}
)yugo");
    collection_test::execute(bitola_ohrid + R"yugo(
async func uzun() -> Int {
    provide core.Log = core.logger(BitolaKayit(n: 3)) {
        core.log(.info, "start")
        var step = 0
        while step < 10 {
            await task.yield_now()
            step += 1
        }
        core.log(.info, "never")
        return 0
    }
}
async func kisa() -> Int {
    await task.yield_now()
    return 60
}
async func yaris() -> Int {
    select {
    case let first = await uzun():
        return first
    case let second = await kisa():
        return second
    }
}
func main() -> Int {
    provide core.Log = core.logger(OhridKayit()) {
        let won = task.block_on(yaris())
        core.log(.info, "after")
        return won + bitola() + ohrid() * 2 + bitola_biten.load(ordering: .relaxed) * 4
    }
}
)yugo");
}

TEST_CASE("a @contextual struct declares exchange (E0702)", "[effects][context]") {
    auto c = check(R"yugo(@contextual struct Kasa {
    static func swap(_ value: Int) -> Int { return value }
    static func restore(_ previous: Int) {}
}
func main() {}
)yugo");
    REQUIRE(c->diagnostics.all().size() == 1);
    CHECK(c->diagnostics.all().front().code == "E0702");
    CHECK(c->diagnostics.all().front().message ==
          "a @contextual struct declares static func exchange");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("freestanding Linux executables link the per-thread context block",
          "[effects][context][native]") {
    TempDirectory directory;
    auto source = directory.path() / "bitola.yugo";
    std::string error;
    REQUIRE(write_file(source, std::string(R"yugo(import core
func main() -> Int {
    let worker = core.spawn_closure({ [] consuming () -> Int in
        let arena = core.arena(capacity: 256)
        var held = 0
        provide core.Alloc = core.arena_allocator(arena) { held = core.shared(67).pointee }
        return held })
    return core.join(consume worker)
}
)yugo"),
                       error));
    auto executable = directory.path() / "bitola";
    std::ostringstream out, err;
    std::vector<std::string> arguments{"--target", "arm64-linux", "-o", executable.string(),
                                       source.string()};
    if (run_driver(arguments, out, err) != 0) {
        INFO(err.str());
        REQUIRE(err.str().find("E0301") != std::string::npos);
        SKIP("the freestanding Linux runtime or ELF linker is unavailable");
    }
    auto symbols = run_process({YUGO_TEST_OBJDUMP, "-t", executable.string()}, 60);
    REQUIRE(symbols.ok());
    CHECK(symbols.out.find("_yugo_rt_context") != std::string::npos);
}
#endif

TEST_CASE("the effects example runs with its clock and the default entropy", "[effects][native]") {
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" / "effects.yugo";
    std::string error;
    auto source = read_file(path, error);
    REQUIRE(source);
    CompileOptions options;
    options.load_module = collection_test::library;
    auto c = compile_for_host({{path.string(), *source}}, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    mir::VirtualSystem system(mir::VirtualSystemOptions{});
    mir::InterpretOptions run;
    run.steps = 20000000;
    run.system = &system;
    auto interpreted = mir::interpret(c->module, run);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == "false\ntrue\n1\n");
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "ohrid.o", binary = directory.path() / "ohrid";
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, true});
        REQUIRE(emitted.success);
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked =
            run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto result = run_process({binary.string()});
        CHECK(result.exit_code == 67);
        CHECK(result.out == "false\ntrue\n1\n");
    }
#endif
}

TEST_CASE("function values and closures carry their effects in their types", "[effects][native]") {
    test::check_native_parity(R"(effect Clock { func monotonic() -> Int }
effect Counter { mutating func next() -> Int }
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
struct Sayac: Counter {
    var n: Int
    mutating func next() -> Int { self.n += 1; return self.n }
}
func tick_mostar(_ x: Int) -> Int uses Clock { return x + Clock.monotonic() }
func step_tuzla() -> Int uses Counter { return Counter.next() }
// A function pointer that uses an effect: callers supply the handler.
func apply_zenica(_ f: (Int) -> Int uses Clock, _ x: Int) -> Int uses Clock { return f(x) }
func twice_bihac<F: Call<(Int) -> Int uses Clock>>(_ f: borrowing F) -> Int uses Clock {
    return f(1) + f(2)
}
func main() -> Int {
    let pointer: (Int) -> Int uses Clock = tick_mostar
    let closure = { [] (x: Int) -> Int uses Clock in return x * Clock.monotonic() }
    var total = 0
    provide Clock = FixedClock(tick: 10) {
        total += pointer(1)                       // 11
        total += apply_zenica(tick_mostar, 2)     // 12
        total += closure(3)                       // 30
        total += twice_bihac(closure)             // 30
    }
    var sayac = Sayac(n: 0)
    let step = step_tuzla
    provide Counter = &sayac {
        total += step()                           // 1
        total += step()                           // 2
    }
    return total - 19 + sayac.n - 2
}
)",
                              67);
}

TEST_CASE("dynamic handlers reach function values unchanged", "[effects][native]") {
    test::check_native_parity(R"(effect Clock { func monotonic() -> Int }
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
func tick_mostar(_ x: Int) -> Int uses Clock { return x + Clock.monotonic() }
// Instantiated with H = any Clock: the erasure for the pointer call is the identity.
func relay_doboj(_ f: (Int) -> Int uses Clock) -> Int uses Clock { return f(7) }
func main() -> Int {
    let fixed = FixedClock(tick: 60)
    let erased = Ref<any Clock>(borrow fixed)
    provide Clock = erased {
        return relay_doboj(tick_mostar)
    }
}
)",
                              67);
}

TEST_CASE("effects in function types are checked: E0705 and E0700", "[effects]") {
    CHECK(errors(R"(effect Clock { func monotonic() -> Int }
func tick_mostar(_ x: Int) -> Int uses Clock { return x + Clock.monotonic() }
func plain(_ x: Int) -> Int { return x }
func caller(_ f: (Int) -> Int uses Clock) -> Int { return f(1) }
func main() {
    let lost: (Int) -> Int = tick_mostar
    let added: (Int) -> Int uses Clock = plain
}
)") == Codes{{"E0700", "f(1)"}, {"E0705", "tick_mostar"}, {"E0705", "plain"}});
    auto c = check(R"(effect Clock { func monotonic() -> Int }
func tick_mostar(_ x: Int) -> Int uses Clock { return x }
func main() { let lost: (Int) -> Int = tick_mostar }
)");
    bool named = false;
    for (const auto& d : c->diagnostics.all()) {
        named |= d.code == "E0705" &&
                 d.message.find("found '(i64) -> i64 uses Main.Clock'") != std::string::npos;
    }
    CHECK(named);
}

TEST_CASE("requirements that use effects dispatch through any P", "[effects][native]") {
    test::check_native_parity(R"(effect Clock { func monotonic() -> Int }
effect Counter { mutating func next() -> Int }
struct FixedClock: Clock {
    let tick: Int
    func monotonic() -> Int { return self.tick }
}
struct Sayac: Counter {
    var n: Int
    mutating func next() -> Int { self.n += 1; return self.n }
}
protocol Job {
    func run() -> Int uses Clock
    func bump() -> Int uses Counter
}
struct Sarajevo: Job {
    func run() -> Int uses Clock { return Clock.monotonic() + 7 }
    func bump() -> Int uses Counter { return Counter.next() * 10 }
}
func main() -> Int {
    let job = Sarajevo()
    let erased = Ref<any Job>(borrow job)
    var sayac = Sayac(n: 0)
    var total = 0
    provide Clock = FixedClock(tick: 60), Counter = &sayac {
        total += erased.pointee.run()             // 67
        total += erased.pointee.bump()            // 10
    }
    let clock = FixedClock(tick: 50)
    let dynamic = Ref<any Clock>(borrow clock)
    provide Clock = dynamic {
        total += erased.pointee.run()             // 57
    }
    return total - 67
}
)",
                              67);
}

namespace {
const std::string saat_sayac = R"(effect Saat { func tik() -> Int }
effect Sayac { mutating func next() -> Int }
struct SabitSaat: Saat {
    let n: Int
    func tik() -> Int { return self.n }
}
struct Sepet: Sayac {
    var n: Int
    mutating func next() -> Int {
        self.n += 1
        return self.n
    }
}
)";
// Closure names carry syntax node ids, which move when unrelated source changes.
std::string without_closure_ids(std::string text) {
    std::string result;
    for (size_t i = 0; i < text.size(); ++i) {
        result += text[i];
        if (text.compare(i, 7, "closure") == 0) {
            result += "losure#";
            i += 7;
            while (i < text.size() && std::isdigit(static_cast<unsigned char>(text[i]))) {
                ++i;
            }
            --i;
        }
    }
    return result;
}
}

TEST_CASE("effect variables forward a callback's effects through generic calls",
          "[effects][native]") {
    test::check_native_parity(saat_sayac + R"(
func uygula<effect E, F: Call<(Int) -> Int uses E>>(_ f: borrowing F, _ x: Int) -> Int uses E {
    return f(x)
}
func main() -> Int {
    let pure = { [] (x: Int) -> Int in return x * 2 }
    let doubled = uygula(pure, 30)
    provide Saat = SabitSaat(n: 7) {
        let timed = { [] (x: Int) -> Int uses Saat in return x + Saat.tik() }
        return uygula(timed, doubled)
    }
}
)",
                              67);
    test::check_native_parity(saat_sayac + R"(
func ic<effect E, F: Call<(Int) -> Int uses E>>(_ f: borrowing F, _ x: Int) -> Int uses E {
    return f(x) + 1
}
func dis<effect E, F: Call<(Int) -> Int uses E>>(_ f: borrowing F, _ x: Int) -> Int uses E {
    return ic(f, x) + ic<F>(f, x) + 1
}
func main() -> Int {
    provide Saat = SabitSaat(n: 3) {
        let timed = { [] (x: Int) -> Int uses Saat in return x + Saat.tik() }
        return dis(timed, 29)
    }
}
)",
                              67);
    test::check_native_parity(saat_sayac + R"(
func her<effect E, F: CallMut<(Int) -> Int uses E>>(_ f: inout F, _ x: Int) -> Int uses Saat, E {
    return f(x) + Saat.tik()
}
func main() -> Int {
    var sepet = Sepet(n: 0)
    provide Saat = SabitSaat(n: 3), Sayac = &sepet {
        var g = { [] (x: Int) -> Int uses Saat, Sayac in return x + Saat.tik() + Sayac.next() }
        return her(&g, 60)
    }
}
)",
                              67);
}

TEST_CASE("core.sort passes on a comparator's marker effect where the caller has it",
          "[effects][native]") {
    collection_test::execute(R"(import bare
import core

func ohrid_cekaj() uses bare.Sleep {}
func ohrid(_ xs: WriteSpan<Int>) uses bare.Sleep {
    var by = { [] (a: borrowing Int, b: borrowing Int) -> Bool uses bare.Sleep in
        ohrid_cekaj()
        return a < b
    }
    core.sort(consume xs, &by)
}
func main() -> Int {
    var values = [40, 7, 20]
    unsafe {
        provide bare.Sleep = bare.sleep_allowed() {
            ohrid(core.write_span(&values))
        }
    }
    if values[0] != 7 { return 0 }
    return values[0] + values[1] + values[2]
}
)");
    CHECK(errors(R"(import bare
import core

func kotor_cekaj() uses bare.Sleep {}
static let kotor_lock: bare.SpinLock<Int> = bare.spin_lock(0)
func kotor() uses bare.Sleep {
    kotor_lock.with({ [] (count: inout Int) -> () in
        var values = [3, 1, 2]
        var by = { [] (a: borrowing Int, b: borrowing Int) -> Bool uses bare.Sleep in
            kotor_cekaj()
            return a < b
        }
        core.sort(core.write_span(&values), &by)
    })
}
func main() {}
)") == Codes{{"E0850", "core.sort(core.write_span(&values), &by)"}});
}

TEST_CASE("a callback without effects instantiates as it did before effect variables",
          "[effects]") {
    auto lower = [](const std::string& source) {
        auto c = check(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        return without_closure_ids(mir::dump(c->module));
    };
    auto forwarding = lower(
        R"(func uygula<effect E, F: Call<(Int) -> Int uses E>>(_ f: borrowing F, _ x: Int) -> Int uses E {
    return f(x) + 7
}
func main() -> Int {
    let pure = { [] (x: Int) -> Int in return x * 2 }
    return uygula(pure, 30)
}
)");
    auto plain = lower(R"(func uygula<F: Call<(Int) -> Int>>(_ f: borrowing F, _ x: Int) -> Int {
    return f(x) + 7
}
func main() -> Int {
    let pure = { [] (x: Int) -> Int in return x * 2 }
    return uygula(pure, 30)
}
)");
    CHECK(forwarding == plain);
}

TEST_CASE("effect variables are only forwarded (E0712, E0713, E0700)", "[effects]") {
    auto with = [](const std::string& body) { return saat_sayac + body + "\nfunc main() {}\n"; };
    const std::string forward = "func f<effect E, F: Call<() -> Int uses E>>(_ g: borrowing F) ";
    CHECK(errors(with(forward + "-> Int uses E { return E.tik() }")) == Codes{{"E0712", "E"}});
    CHECK(errors(with(forward + "-> Int uses E { let h = { [E] () -> () in }\n return g() }")) ==
          Codes{{"E0712", "E"}});
    CHECK(
        errors(with(forward + "-> Int uses E { provide E = SabitSaat(n: 1) { }\n return g() }")) ==
        Codes{{"E0712", "E"}});
    CHECK(errors(
              with(forward + "-> Int uses E { let h = { [] () -> () uses E in }\n return g() }")) ==
          Codes{{"E0712", "E"}});
    CHECK(errors(with("func f<effect E>(_ g: () -> () uses E) uses E {\n"
                      "    let h = { [g] () -> () in g() }\n    h()\n}")) ==
          Codes{{"E0712", "g()"}});
    CHECK(errors(with("func f<effect E>() uses E {}")) == Codes{{"E0713", "E"}});
    CHECK(errors(with("struct Kap<effect E> { let n: Int }")) == Codes{{"E0713", "E"}});
    CHECK(errors(with("func f<effect E: Send, F: Call<() -> Int uses E>>(_ g: borrowing F) -> Int "
                      "uses E { return g() }")) == Codes{{"E0713", "Send"}});
    CHECK(errors(with("func f<effect E, F: Call<() -> Int uses E>>(_ g: borrowing F) -> Int uses E "
                      "{ return g() }\nfunc h() { let v = f }")) == Codes{{"E0713", "f"}});
    CHECK(
        errors(
            saat_sayac +
            R"(func f<effect E, F: Call<() -> Int uses E>>(_ g: borrowing F) -> Int uses Sayac, E {
    return g() + Sayac.next()
}
func main() -> Int {
    var sepet = Sepet(n: 0)
    provide Sayac = &sepet {
        let g = { [] () -> Int uses Sayac in return Sayac.next() }
        return f(g)
    }
}
)") == Codes{{"E0713", "f(g)"}});
    auto undeclared =
        with("func f<effect E, F: Call<() -> Int uses E>>(_ g: borrowing F) -> Int {\n"
             "    return g()\n}");
    CHECK(errors(undeclared) == Codes{{"E0700", "g()"}});
    auto repaired = fixed(undeclared);
    CHECK(repaired.find("-> Int uses E {") != std::string::npos);
    CHECK(errors(repaired).empty());
    auto c = check(undeclared);
    CHECK(c->diagnostics.render_json(c->sources).find("\"code\":\"E0700\"") != std::string::npos);
}

namespace {
const std::string izmir_saat = R"yugo(import core
import sync
import task

effect Saat: Sync {
    func tik() -> Int
    func share() -> sync.Shared<any Saat & Send & Sync>
}
struct SabitSaat: Saat {
    let n: Int
    func tik() -> Int { return self.n }
    func share() -> sync.Shared<any Saat & Send & Sync> {
        return sync.Shared<any Saat & Send & Sync>(sync.shared(SabitSaat(n: self.n)))
    }
}
)yugo";
}

TEST_CASE("an async function that uses owned E holds a shared handle and can be spawned",
          "[effects][native]") {
    collection_test::execute(izmir_saat + R"yugo(
func yardimci() -> Int uses Saat { return Saat.tik() }
async func izmir(_ x: Int) -> Int uses owned Saat {
    await task.yield_now()
    return x + Saat.tik() + yardimci()
}
func main() -> Int {
    let saat = sync.Shared<any Saat & Send & Sync>(sync.shared(SabitSaat(n: 3)))
    provide Saat = saat {
        let pool = task.executor(threads: 2)
        let job = pool.spawn(izmir(61))
        switch task.block_on(consume job) {
        case .some(let value): return value
        case .none: return 0
        }
    }
}
)yugo");
    collection_test::execute(izmir_saat + R"yugo(
func carp(_ x: Int) -> Int uses Saat { return x * Saat.tik() }
async func izmir() -> Int uses owned Saat {
    let f: (Int) -> Int uses Saat = carp
    await task.yield_now()
    return f(20) + 7
}
func main() -> Int {
    let saat = sync.Shared<any Saat & Send & Sync>(sync.shared(SabitSaat(n: 3)))
    provide Saat = saat {
        let f: (Int) -> Int uses Saat = carp
        if f(1) != 3 { return 0 }
        return task.block_on(izmir())
    }
}
)yugo");
}

TEST_CASE("owned handlers need a spawnable frame and a shared handle (E0708, E0709)", "[effects]") {
    CHECK(errors(izmir_saat + R"yugo(
async func izmir() -> Int uses owned Saat { return Saat.tik() }
func main() -> Int {
    provide Saat = SabitSaat(n: 3) {
        return task.block_on(izmir())
    }
}
)yugo") == Codes{{"E0708", "izmir()"}});
    auto synchronous = izmir_saat + "func izmir() -> Int uses owned Saat { return Saat.tik() }\n"
                                    "func main() {}\n";
    CHECK(errors(synchronous) == Codes{{"E0709", "owned"}});
    CHECK(fixed(synchronous).find("uses Saat {") != std::string::npos);
    CHECK(errors(izmir_saat + "effect Sayac { mutating func next() -> Int }\n"
                              "async func izmir() -> Int uses owned Sayac { return 1 }\n"
                              "func main() {}\n") == Codes{{"E0708", "owned Sayac"}});
    CHECK(errors("import bare\nimport task\n"
                 "async func izmir() -> Int uses owned bare.Sleep { return 1 }\n"
                 "func main() {}\n") == Codes{{"E0708", "owned bare.Sleep"}});
}

namespace {
const std::string read_write_files = R"(effect Read { func read() -> Int }
effect Write { mutating func write(_ n: Int) }
effect Files: Read, Write { func path() -> Int }
struct Disk: Files {
    var stored: Int
    func read() -> Int { return self.stored }
    mutating func write(_ n: Int) { self.stored = n }
    func path() -> Int { return 7 }
}
func mostar() -> Int uses Read { return Read.read() }
func yaz(_ n: Int) uses Write { Write.write(n) }
)";
}

TEST_CASE("a handler of an effect serves the effects it inherits", "[effects][native]") {
    test::check_native_parity(read_write_files + R"(
func ikisi() -> Int uses Files {
    yaz(50)
    return mostar() + Files.path() + Files.read() - 50
}
func main() -> Int {
    var disk = Disk(stored: 0)
    provide Files = &disk {
        return ikisi() + 10
    }
}
)",
                              67);
    collection_test::execute(R"(import core
effect Read { func read() -> Int }
effect Files: Read { func path() -> Int }
struct Disk: Files {
    let stored: Int
    func read() -> Int { return self.stored }
    func path() -> Int { return 7 }
}
func mostar() -> Int uses Read { return Read.read() }
func main() -> Int {
    let erased = Unique<any Files>(core.unique(Disk(stored: 30)))
    provide Files = borrow erased.pointee {
        let f: () -> Int uses Read = mostar
        return mostar() + f() + Files.path()
    }
}
)");
}

TEST_CASE("effect inheritance diagnostics (E0701, E0702, E0706, E0714)", "[effects]") {
    auto implied = read_write_files + "func f() -> Int uses Files, Read { return Read.read() }\n"
                                      "func main() {}\n";
    CHECK(errors(implied) == Codes{{"E0701", "Read"}});
    CHECK(fixed(implied).find("uses Files {") != std::string::npos);
    CHECK(errors(read_write_files + "func f(_ g: () -> Int uses (Files, Read)) {}\n"
                                    "func main() {}\n") == Codes{{"E0701", "Read"}});
    CHECK(errors("protocol Plain { func p() }\neffect Bad: Plain { func x() }\nfunc main() {}\n") ==
          Codes{{"E0714", "Plain"}});
    CHECK(errors("import bare\neffect Uyku: bare.Sleep { func x() }\nfunc main() {}\n") ==
          Codes{{"E0714", "bare.Sleep"}});
    CHECK(errors(read_write_files + "protocol Child: Files {}\nfunc main() {}\n") ==
          Codes{{"E0702", "protocol Child: Files {}"}});
    CHECK(errors(read_write_files + "func main() -> Int {\n    let disk = Disk(stored: 67)\n"
                                    "    provide Files = borrow disk { return 67 }\n}\n") ==
          Codes{{"E0706", "borrow disk"}});
}

namespace {
const std::string okuyucu = R"(import core
effect Files { func size() -> Int }
effect Network { func ping() -> Int }
struct Disk: Files { func size() -> Int { return 30 } }
struct Wire: Network { func ping() -> Int { return 20 } }
protocol Reader {
    effect E
    func read() -> Int uses E
}
struct FileReader: Reader {
    effect E = Files
    func read() -> Int uses Files { return Files.size() }
}
)";
}

TEST_CASE("associated effects follow each conformance through generic and dynamic calls",
          "[effects][native]") {
    collection_test::execute(okuyucu + R"(
struct SocketReader: Reader {
    effect E = Network
    func read() -> Int uses Network { return Network.ping() }
}
struct MemoryReader: Reader {
    effect E = ()
    func read() -> Int { return 10 }
}
func drain<R: Reader>(_ reader: borrowing R) -> Int uses R.E {
    return reader.read()
}
func twice<R: Reader>(_ reader: borrowing R) -> Int uses R.E {
    return drain(reader) + drain(reader)
}
func main() -> Int {
    provide Files = Disk(), Network = Wire() {
        let files = drain(FileReader())
        let socket = drain(SocketReader())
        let memory = twice(MemoryReader())
        let erased = Unique<any Reader<E = Files>>(core.unique(FileReader()))
        let dynamic = erased.pointee.read()
        return files + socket + memory + dynamic - 33
    }
}
)");
}

TEST_CASE("associated effect diagnostics (E0101, E0253, E0700, E0704, E0712, E0713, E0715)",
          "[effects]") {
    CHECK(errors(okuyucu + "struct Bad: Reader { func read() -> Int { return 1 } }\n"
                           "func main() {}\n") ==
          Codes{{"E0253", "struct Bad: Reader { func read() -> Int { return 1 } }"}});
    CHECK(errors(okuyucu + "struct Bad: Reader {\n    typealias E = Int\n"
                           "    func read() -> Int { return 1 }\n}\nfunc main() {}\n") ==
          Codes{{"E0253", "typealias E = Int"}});
    CHECK(errors(okuyucu + "struct Bad: Reader {\n    effect E = Files\n"
                           "    func read() -> Int uses Network { return Network.ping() }\n}\n"
                           "func main() {}\n")
              .front()
              .first == "E0704");
    CHECK(errors(okuyucu + "func f(_ r: borrowing any Reader) {}\nfunc main() {}\n") ==
          Codes{{"E0715", "any Reader"}});
    CHECK(errors("effect Files { func size() -> Int }\nprotocol Reader {\n    effect E\n"
                 "    func read() -> Int uses Files, E\n}\nfunc main() {}\n") ==
          Codes{{"E0713", "E"}});
    auto undeclared = okuyucu + "func drain<R: Reader>(_ r: borrowing R) -> Int {\n"
                                "    return r.read()\n}\nfunc main() {}\n";
    CHECK(errors(undeclared) == Codes{{"E0700", "r.read()"}});
    CHECK(fixed(undeclared).find("-> Int uses R.E {") != std::string::npos);
    CHECK(errors(okuyucu + "func f<R: Reader>(_ r: borrowing R) uses R.E {\n"
                           "    let x: Optional<R.E> = .none\n}\nfunc main() {}\n")
              .front() == std::pair<std::string, std::string>{"E0712", "R.E"});
    CHECK(errors("protocol Reader {\n    effect E: Sync\n    func read() -> Int uses E\n}\n"
                 "func main() {}\n")
              .front() == std::pair<std::string, std::string>{"E0101", "E"});
}

namespace {
const std::string carsija = R"(import core
import task
effect Saat { func monotonic() -> Int }
effect Sayac { mutating func next() -> Int }
effect Okuma { func read() -> Int }
effect Dosyalar: Okuma { func size() -> Int }
func simdi() -> Int uses Saat { return Saat.monotonic() }
func iki_kez() -> Int uses Sayac { return Sayac.next() + Sayac.next() }
func oku() -> Int uses Okuma { return Okuma.read() }
)";
}

TEST_CASE("inline handlers install, mutate, erase and inherit like declared handlers",
          "[effects][native]") {
    collection_test::execute(carsija + R"(
func olcek<T: Copyable>(_ deger: T, _ agirlik: Int) -> Int {
    let skopje = handler Saat [deger, agirlik] {
        func monotonic() -> Int {
            let _gorulen = deger
            return agirlik
        }
    }
    provide Saat = skopje {
        return simdi()
    }
}
struct Pazar {
    let taban: Int
    func fiyat() -> Int {
        let taban = self.taban
        let tezga = handler Saat [taban] {
            func monotonic() -> Int { return taban }
        }
        provide Saat = tezga {
            return simdi()
        }
    }
}
async func bekle(_ adim: Int) -> Int {
    let saat = handler Saat [adim] {
        func monotonic() -> Int { return adim }
    }
    provide Saat = saat {
        await task.yield_now()
        return simdi()
    }
}
func main() -> Int {
    var sayac = handler Sayac [var n = 0] {
        mutating func next() -> Int {
            n += 1
            return n
        }
    }
    var sayilan = 0
    provide Sayac = &sayac {
        sayilan = iki_kez() + iki_kez()
    }
    let sabit = 5
    let silinmis = Unique<any Saat>(core.unique(handler Saat [sabit] {
        func monotonic() -> Int { return sabit }
    }))
    var dinamik = 0
    provide Saat = consume silinmis {
        dinamik = simdi()
    }
    let tablo = [1, 2, 3]
    let arama = handler Saat [consume tablo] {
        func monotonic() -> Int { return tablo[2] }
    }
    var tasinan = 0
    provide Saat = arama {
        tasinan = simdi()
    }
    let disk = handler Dosyalar [] {
        func read() -> Int { return 4 }
        func size() -> Int { return 0 }
    }
    var miras = 0
    provide Dosyalar = disk {
        miras = oku()
    }
    let kapanis = { [] () -> Int in
        let h = handler Saat [] {
            func monotonic() -> Int { return 1 }
        }
        provide Saat = h { return simdi() }
    }
    let toplam = sayilan + dinamik + tasinan + miras + kapanis()
    // 10 + 5 + 3 + 4 + 1, then 8 + 9 + 10 + 7
    return toplam + olcek(1.5, 8) + olcek(2, 9) + Pazar(taban: 10).fiyat() + task.block_on(bekle(7)) +
           10
}
)");
}

TEST_CASE("inline handler diagnostics (E0251, E0261, E0351, E0701, E0702, E0706, W0002)",
          "[effects]") {
    auto in_main = [](const std::string& body) {
        return carsija + "func main() -> Int {\n" + body + "\n}\n";
    };
    CHECK(
        errors(in_main("    let h = handler Saat [] { }\n    provide Saat = h { return simdi() }"))
            .front()
            .first == "E0251");
    CHECK(errors(in_main("    let h = handler Saat [] {\n"
                         "        func monotonic(_ x: Int) -> Int { return x }\n    }\n"
                         "    provide Saat = h { return simdi() }"))
              .front()
              .first == "E0251");
    CHECK(errors(carsija + "protocol Sekil { func alan() -> Int }\n"
                           "func main() { let h = handler Sekil [] { func alan() -> Int { return 1 "
                           "} } }\n") == Codes{{"E0701", "Sekil"}});
    CHECK(errors(in_main("    let h = handler Saat [] {\n        let x: Int\n"
                         "        func monotonic() -> Int { return 1 }\n    }\n    return 67")) ==
          Codes{{"E0706", "let x"}});
    CHECK(errors(in_main("    let h = handler Saat [Saat] {\n"
                         "        func monotonic() -> Int { return 1 }\n    }\n    return 67")) ==
          Codes{{"E0706", "Saat"}});
    CHECK(errors(in_main("    let n = 67\n    let h = handler Saat [borrow n] {\n"
                         "        func monotonic() -> Int { return n }\n    }\n    return 67"))
              .front() == std::pair<std::string, std::string>{"E0706", "borrow n"});
    auto direct = in_main("    provide Saat = handler Saat [] {\n"
                          "        func monotonic() -> Int { return 67 }\n    } {\n"
                          "        return simdi()\n    }");
    REQUIRE(errors(direct).size() == 1);
    CHECK(errors(direct).front().first == "E0706");
    auto suggested = check(direct);
    std::vector<FixIt> edits;
    for (const auto& d : suggested->diagnostics.all()) {
        edits.insert(edits.end(), d.fixes.begin(), d.fixes.end());
    }
    REQUIRE(edits.size() == 2);
    CHECK(!edits[0].machine_applicable);
    std::sort(edits.begin(), edits.end(),
              [](const FixIt& a, const FixIt& b) { return a.span.begin > b.span.begin; });
    auto moved = direct;
    for (const auto& edit : edits) {
        moved.replace(edit.span.begin, edit.span.end - edit.span.begin, edit.replacement);
    }
    CHECK(moved.find("    let saat_handler = handler Saat [] {\n"
                     "        func monotonic() -> Int { return 67 }\n    }\n"
                     "    provide Saat = saat_handler {\n") != std::string::npos);
    CHECK(errors(moved).empty());
    auto uncaptured = in_main("    let taban = 67\n    let h = handler Saat [] {\n"
                              "        func monotonic() -> Int { return taban }\n    }\n"
                              "    provide Saat = h { return simdi() }");
    CHECK(errors(uncaptured) == Codes{{"E0261", "taban"}});
    CHECK(fixed(uncaptured).find("handler Saat [taban] {") != std::string::npos);
    CHECK(errors(in_main("    let h = handler Saat [var n = 0] {\n"
                         "        func monotonic() -> Int {\n            n += 1\n"
                         "            return n\n        }\n    }\n"
                         "    provide Saat = h { return simdi() }"))
              .front()
              .first == "E0206");
    CHECK(
        errors("import bare\nfunc main() { let h = handler bare.Sleep [] { } }\n").front().first ==
        "E0702");
    CHECK(errors(carsija + "const func f() -> Int {\n"
                           "    let h = handler Saat [] { func monotonic() -> Int { return 1 } }\n"
                           "    return 1\n}\nfunc main() {}\n")
              .front()
              .first == "E0351");
    auto unused = check(in_main("    let a = 60\n    let b = 7\n    let c = 1\n"
                                "    let h = handler Dosyalar [a, b, c] {\n"
                                "        func read() -> Int { return a }\n"
                                "        func size() -> Int { return b }\n    }\n"
                                "    provide Dosyalar = h { return oku() + Dosyalar.size() }"));
    std::vector<std::string> warnings;
    for (const auto& d : unused->diagnostics.all()) {
        if (d.code == "W0002") {
            warnings.push_back(std::string(unused->sources.text(d.span)));
        }
    }
    CHECK(warnings == std::vector<std::string>{"c"});
    CHECK(errors("func main() -> Int {\n    let handler = [60, 7]\n"
                 "    return handler[0] + handler[1]\n}\n")
              .empty());
}

TEST_CASE("the formatter keeps an inline handler's capture list apart from its effect",
          "[effects][fmt]") {
    const std::string source = "effect Saat { func monotonic() -> Int }\n"
                               "func main() {\n    let h = handler Saat[ a,var b ] {\n    }\n"
                               "    let handler = [1]\n    let x = handler[0]\n}\n";
    auto once = format::format_source("handlers.yugo", source);
    REQUIRE(once->ok());
    CHECK(once->text == "effect Saat {\n    func monotonic() -> Int\n}\n"
                        "func main() {\n    let h = handler Saat [a, var b] {\n    }\n"
                        "    let handler = [1]\n    let x = handler[0]\n}\n");
    CHECK(format::format_source("handlers.yugo", once->text)->text == once->text);
}

TEST_CASE("suspending operations are forwarded by await and answered by the innermost provide",
          "[effects][native]") {
    collection_test::execute(R"(import core
import task
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
effect Girdi {
    mutating suspend func more() -> Int
}
func toplam() -> Int uses Girdi {
    var total = 0
    while true {
        let n = await Girdi.more()
        if n == 0 {
            return total
        }
        total += n
    }
}
func iki_kez() -> Int uses Girdi {
    let a = await toplam()
    let b = await toplam()
    return a + b
}
struct Liste: Girdi {
    var values: [Int; 6]
    var next: Int
    mutating func more() -> Int {
        let v = self.values[self.next]
        self.next += 1
        return v
    }
}
effect Sohbet {
    mutating suspend func say(_ x: Int)
    suspend func ask(_ question: Int, times: Int) -> Int
    suspend func gate(_ k: Kapija) -> Int
}
effect Saat { func now() -> Int }
struct Sabit: Saat { func now() -> Int { return 1 } }
func konus(_ start: Int) -> Int uses Sohbet, Saat {
    await Sohbet.say(start)
    let answer = await Sohbet.ask(start, times: 2)
    let g = await Sohbet.gate(Kapija(broj: 99))
    return answer + g + Saat.now()
}
struct Yerel: Sohbet {
    var said: Int
    mutating func say(_ x: Int) { self.said += x }
    func ask(_ question: Int, times: Int) -> Int { return question * times }
    func gate(_ k: Kapija) -> Int { return 0 }
}
struct Dis: Sohbet {
    var said: Int
    mutating func say(_ x: Int) { self.said += x }
    func ask(_ question: Int, times: Int) -> Int { return question * times * 10 }
    func gate(_ k: Kapija) -> Int { return k.broj - 98 }
}
func dis() -> Int uses Sohbet, Saat {
    let a = await konus(5)
    var yerel = Yerel(said: 0)
    var b = 0
    provide Sohbet = &yerel {
        b = await konus(1)
    }
    return a + b + yerel.said
}
async func asenkron() -> Int {
    var h = Yerel(said: 0)
    provide Sohbet = &h, Saat = Sabit() {
        await task.yield_now()
        return await konus(2)
    }
}
func uret() -> yields Int {
    var h = Yerel(said: 0)
    provide Sohbet = &h, Saat = Sabit() {
        yield await konus(3)
    }
}
func main() -> Int {
    var liste = Liste(values: [10, 20, 0, 30, 7, 0], next: 0)
    var total = 0
    provide Girdi = &liste {
        total = await iki_kez() - 67
    }
    var dis_handler = Dis(said: 0)
    provide Sohbet = &dis_handler, Saat = Sabit() {
        total += await dis()
        total += await Sohbet.ask(1, times: 1)
    }
    total += dis_handler.said
    total += task.block_on(asenkron())
    for v in consume uret() {
        total += v
    }
    return total - 66
}
)");
}

TEST_CASE("dynamic handlers answer suspending operations", "[effects][native]") {
    collection_test::execute(R"(import core
effect Sor { suspend func ask(_ q: Int) -> Int }
struct Carpan: Sor {
    let k: Int
    func ask(_ q: Int) -> Int { return q * self.k }
}
effect Girdi { mutating suspend func more() -> Int }
struct Sayac: Girdi {
    var n: Int
    mutating func more() -> Int { self.n += 1; return self.n }
}
func sor() -> Int uses Sor { return await Sor.ask(2) }
func uret() -> yields Int uses Girdi { yield await Girdi.more() }
func main() -> Int {
    var total = 0
    let u = Unique<any Sor>(core.unique(Carpan(k: 30)))
    provide Sor = borrow u.pointee {
        total += await sor()
    }
    let sh = Shared<any Sor & Send & Sync>(core.shared(Carpan(k: 2)))
    provide Sor = sh {
        total += await sor()
    }
    var g = Unique<any Girdi>(core.unique(Sayac(n: 2)))
    provide Girdi = &g.pointee {
        for x in uret() { total += x }
    }
    return total
}
)");
}

TEST_CASE("suspending operation diagnostics (E0284, E0700, E0716, E0717, W0001)", "[effects]") {
    const std::string girdi = "import core\neffect Girdi { mutating suspend func more() -> Int }\n"
                              "func oku() -> Int uses Girdi { return await Girdi.more() }\n";
    auto missing = girdi + "func f() -> Int uses Girdi { return Girdi.more() }\nfunc main() {}\n";
    CHECK(errors(missing) == Codes{{"E0716", "Girdi.more()"}});
    CHECK(fixed(missing).find("return await Girdi.more()") != std::string::npos);
    CHECK(errors(girdi + "suspend func g() {}\nfunc main() {}\n") ==
          Codes{{"E0717", "func g() {}"}});
    CHECK(errors(girdi + "effect Karisik {\n    suspend func a() -> Int\n    func b() -> Int\n}\n"
                         "func main() {}\n")
              .front()
              .first == "E0717");
    CHECK(errors(girdi + "effect Alt: Girdi { }\nfunc main() {}\n").front().first == "E0717");
    CHECK(errors(girdi + "effect Ikinci { suspend func b() -> Int }\n"
                         "func f() -> Int uses Girdi, Ikinci { return 1 }\nfunc main() {}\n") ==
          Codes{{"E0717", "Ikinci"}});
    CHECK(
        errors(girdi + "async func f() -> Int uses Girdi { return 1 }\nfunc main() {}\n").empty());
    CHECK(
        errors(girdi + "func f() -> yields Int uses Girdi { yield 1 }\nfunc main() {}\n").empty());
    CHECK(errors(girdi + "func main() { let c = { [] () -> Int uses Girdi in return 1 } }\n") ==
          Codes{{"E0717", "Girdi"}});
    CHECK(errors(girdi + "func f() -> Int uses Girdi {\n"
                         "    let c = { [Girdi] () -> Int in return await Girdi.more() }\n"
                         "    return c()\n}\nfunc main() {}\n") == Codes{{"E0717", "Girdi"}});
    CHECK(errors(girdi + "effect Kotu { suspend func a(_ x: borrowing Int) -> Int }\n"
                         "func main() {}\n")
              .front()
              .first == "E0717");
    CHECK(errors(girdi + "func main() { let f = oku }\n") == Codes{{"E0717", "oku"}});
    CHECK(errors(girdi + "func main() -> Int { return await oku() }\n") ==
          Codes{{"E0700", "oku()"}});
    CHECK(errors(girdi + "func f() -> Int uses Girdi {\n"
                         "    defer { let _ = await Girdi.more() }\n    return 1\n}\n"
                         "func main() {}\n")
              .front()
              .first == "E0284");
    CHECK(errors(girdi + "func r(_ n: Int) -> Int uses Girdi {\n"
                         "    if n > 0 { let _ = await r(n - 1) }\n    return n\n}\n"
                         "func main() {}\n")
              .front()
              .first == "E0265");
    auto unused = check(girdi + "struct L: Girdi { mutating func more() -> Int { return 1 } }\n"
                                "func main() {\n    var l = L()\n"
                                "    provide Girdi = &l { oku() }\n}\n");
    bool warned = false;
    for (const auto& d : unused->diagnostics.all()) {
        warned |= d.code == "W0001" && d.message.find("suspending effect") != std::string::npos;
    }
    CHECK(warned);
}

TEST_CASE("generic effects bind their parameters in uses, handlers and suspending requests",
          "[effects][native]") {
    collection_test::execute(R"(import core
effect Durum<S> {
    func get() -> S
    mutating func set(_ s: S)
}
effect Sor<Q, A> {
    suspend func ask(_ q: Q) -> A
}
effect Uret<T> {
    mutating suspend func emit(_ x: T)
}
struct Sayac: Durum {
    typealias S = Int
    var n: Int
    func get() -> Int { return self.n }
    mutating func set(_ s: Int) { self.n = s }
}
func artir() uses Durum<Int> {
    let current = Durum.get()
    Durum.set(current + 10)
}
func iki_kez() -> Int uses Durum<Int> {
    artir()
    artir()
    return Durum.get()
}
func soru() -> Bool uses Sor<Int, Bool> {
    return await Sor.ask(67)
}
func aracilik() -> Bool uses Sor<Int, Bool> {
    return await soru()
}
func say() -> Int uses Uret<Int> {
    await Uret.emit(1)
    await Uret.emit(2)
    return 3
}
struct Topla: Uret {
    typealias T = Int
    var sum: Int
    mutating func emit(_ x: Int) { self.sum += x }
}
func main() -> Int {
    var sayac = Sayac(n: 0)
    var total = 0
    provide Durum = &sayac {
        total = iki_kez()
    }
    var yerinde = handler Durum<Int> [var n = 30] {
        func get() -> Int { return n }
        mutating func set(_ s: Int) { n = s }
    }
    provide Durum = &yerinde {
        artir()
        total += Durum.get()
    }
    let silinmis = Unique<any Durum<S = Int>>(core.unique(Sayac(n: 1)))
    var dinamik = consume silinmis
    provide Durum = &dinamik.pointee {
        total += iki_kez()
    }
    let cevap = handler Sor<Int, Bool> [] {
        func ask(_ q: Int) -> Bool { return q == 67 }
    }
    provide Sor = cevap {
        if await aracilik() {
            total += 2
        }
    }
    var topla = Topla(sum: 0)
    provide Uret = &topla {
        total += await say()
    }
    return total + topla.sum - 22
}
)");
}

TEST_CASE("a generic effect bound to the function's own type parameter", "[effects][native]") {
    collection_test::execute(R"(effect Durum<S> { func get() -> S }
struct Sabit: Durum {
    typealias S = Int
    func get() -> Int { return 60 }
}
func oku<T>() -> T uses Durum<T> { return Durum.get() }
func yaz<T>(_ fallback: T) -> T uses Durum<T> {
    let current: T = Durum.get()
    return consume current
}
func main() -> Int {
    provide Durum = Sabit() {
        return oku<Int>() + yaz(7) - 60 + 7
    }
}
)");
}

TEST_CASE("duplicate Yield and suspending effects are E0701", "[effects]") {
    CHECK(errors("import core\nfunc f() -> Int uses Yield<Int>, Yield<Bool> {\n"
                 "    yield 1\n    return 2\n}\nfunc main() {}\n") ==
          Codes{{"E0701", "Yield<Bool>"}});
    CHECK(errors("import core\neffect Sor { suspend func ask() -> Int }\n"
                 "func g() -> Int uses Sor, Sor { return await Sor.ask() }\nfunc main() {}\n") ==
          Codes{{"E0701", "Sor"}});
}

TEST_CASE("generic effect diagnostics (E0251, E0253, E0254, E0717)", "[effects]") {
    const std::string turler = "import core\neffect Durum<S> { func get() -> S }\n"
                               "effect Sor<Q, A> { suspend func ask(_ q: Q) -> A }\n"
                               "effect Saat { func now() -> Int }\n"
                               "func s() -> Int uses Sor<Int, Int> { return await Sor.ask(1) }\n";
    CHECK(errors(turler + "func f() -> Int uses Durum { return 1 }\nfunc main() {}\n") ==
          Codes{{"E0253", "Durum"}});
    CHECK(errors(turler + "func f() -> Int uses Saat<Int> { return 1 }\nfunc main() {}\n") ==
          Codes{{"E0253", "Saat<Int>"}});
    CHECK(errors(turler + "func f() -> Int uses Sor<Int> { return 1 }\nfunc main() {}\n") ==
          Codes{{"E0253", "Sor<Int>"}});
    CHECK(errors(turler + "struct B: Sor {\n    typealias Q = Int\n    typealias A = Bool\n"
                          "    func ask(_ q: Int) -> Bool { return true }\n}\n"
                          "func main() -> Int { provide Sor = B() { return await s() } }\n") ==
          Codes{{"E0717", "s()"}});
    CHECK(errors(turler + "func f() -> Int uses Sor<Bool, Int> { return await s() }\n"
                          "func main() {}\n") == Codes{{"E0717", "s()"}});
    CHECK(errors(turler + "func g() -> Int uses Durum<Int> { return Durum.get() }\n"
                          "struct T: Durum {\n    typealias S = Bool\n"
                          "    func get() -> Bool { return true }\n}\n"
                          "func main() -> Int { provide Durum = T() { return g() } }\n")
              .front()
              .first == "E0254");
    CHECK(errors(turler + "func h(_ f: () -> Int uses Durum<Int>) {}\nfunc main() {}\n") ==
          Codes{{"E0251", "Durum<Int>"}});
    CHECK(errors(turler + "struct T: Durum {\n    typealias S = Int\n"
                          "    func get() -> Int { return 1 }\n}\n"
                          "func main() -> Int { provide Durum<Int> = T() { return 1 } }\n") ==
          Codes{{"E0253", "Durum<Int>"}});
    CHECK(errors(turler + "effect Kotu<S: Copyable> { func get() -> S }\nfunc main() {}\n") ==
          Codes{{"E0253", "S"}});
    CHECK(errors(turler + "func t<T>() -> Int uses Sor<T, Int> { return 1 }\nfunc main() {}\n") ==
          Codes{{"E0717", "T"}});
}

TEST_CASE("an async handler answers suspending operations by awaiting, and cancels cleanly",
          "[effects][native]") {
    collection_test::execute(R"(import core
import task
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
effect Girdi {
    mutating suspend func more() -> Int
}
func toplam() -> Int uses Girdi {
    var total = 0
    while true {
        let n = await Girdi.more()
        if n == 0 {
            return total
        }
        total += n
    }
}
struct YavasListe: Girdi {
    var values: [Int; 5]
    var next: Int
    mutating async func more() -> Int {
        await task.yield_now()
        let v = self.values[self.next]
        self.next += 1
        return v
    }
}
async func oku() -> Int {
    var kaynak = YavasListe(values: [30, 30, 7, 0, 0], next: 0)
    var total = 0
    provide Girdi = &kaynak {
        total = await toplam()
        total += await Girdi.more()
    }
    return total
}
func bekleyen() -> Int uses Girdi {
    let kapija = Kapija(broj: 99)
    let a = await Girdi.more()
    let b = await Girdi.more()
    return a + b + kapija.broj
}
struct Yavas: Girdi {
    mutating async func more() -> Int {
        await task.yield_now()
        await task.yield_now()
        return 1
    }
}
async func uzun() -> Int {
    var kaynak = Yavas()
    provide Girdi = &kaynak {
        return await bekleyen()
    }
}
async func kisa() -> Int {
    await task.yield_now()
    return 7
}
async func yaris() -> Int {
    select {
    case let a = await uzun():
        return a
    case let b = await kisa():
        return b
    }
}
func main() -> Int {
    let read = task.block_on(oku())
    let raced = task.block_on(yaris())
    print(-1)
    return read + raced - 7
}
)");
}

TEST_CASE("async handler answer diagnostics (E0717)", "[effects]") {
    const std::string girdi =
        "import core\nimport task\neffect Girdi { mutating suspend func more() -> Int }\n"
        "func oku() -> Int uses Girdi { return await Girdi.more() }\n"
        "struct Yavas: Girdi { mutating async func more() -> Int { return 1 } }\n";
    CHECK(errors(girdi + "func main() -> Int {\n    var y = Yavas()\n"
                         "    provide Girdi = &y { return await oku() }\n}\n") ==
          Codes{{"E0717", "oku()"}});
    CHECK(errors(girdi + "func main() -> Int {\n"
                         "    let e = Unique<any Girdi>(core.unique(Yavas()))\n    return 0\n}\n")
              .front()
              .first == "E0717");
    CHECK(errors(girdi + "func g() -> yields Int {\n    var y = Yavas()\n"
                         "    provide Girdi = &y { yield await oku() }\n}\nfunc main() {}\n") ==
          Codes{{"E0717", "oku()"}});
}

TEST_CASE("async functions that use suspending effects wait, request and cancel",
          "[effects][native]") {
    collection_test::execute(R"(import core
import task
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
effect Girdi {
    mutating suspend func more() -> Int
}
func bir() -> Int uses Girdi {
    return await Girdi.more()
}
async func topla() -> Int uses Girdi {
    var total = 0
    while true {
        await task.yield_now()
        let n = await Girdi.more()
        if n == 0 {
            return total
        }
        total += n
    }
}
async func iki_kez() -> Int uses Girdi {
    let a = await topla()
    await task.yield_now()
    let b = await topla()
    return a + b
}
struct Liste: Girdi {
    var values: [Int; 6]
    var next: Int
    mutating func more() -> Int {
        let v = self.values[self.next]
        self.next += 1
        return v
    }
}
async func karisik() -> Int uses Girdi {
    let kapija = Kapija(broj: 5)
    await task.yield_now()
    let a = await bir()
    await task.yield_now()
    let b = await Girdi.more()
    return a + b + kapija.broj
}
struct Yavas: Girdi {
    var next: Int
    mutating async func more() -> Int {
        await task.yield_now()
        self.next += 10
        return self.next
    }
}
async func listeden() -> Int {
    var liste = Liste(values: [10, 20, 0, 30, 7, 0], next: 0)
    provide Girdi = &liste {
        return await iki_kez()
    }
}
async func yavastan() -> Int {
    var kaynak = Yavas(next: 0)
    provide Girdi = &kaynak {
        return await karisik()
    }
}
async func kisa() -> Int {
    await task.yield_now()
    return 25
}
async func yaris() -> Int {
    select {
    case let a = await yavastan():
        return a
    case let b = await kisa():
        return b
    }
}
func main() -> Int {
    let listed = task.block_on(listeden())
    let slow = task.block_on(yavastan())
    let raced = task.block_on(yaris())
    print(-1)
    return listed + slow + raced - 60
}
)");
}

TEST_CASE("mixed frame diagnostics (E0250, E0700, E0717)", "[effects]") {
    const std::string girdi =
        "import core\nimport task\neffect Girdi { mutating suspend func more() -> Int }\n"
        "async func k() -> Int uses Girdi { return await Girdi.more() }\n"
        "struct L: Girdi { mutating func more() -> Int { return 1 } }\n";
    CHECK(errors(girdi + "func main() -> Int {\n    var l = L()\n"
                         "    provide Girdi = &l { return await k() }\n}\n") ==
          Codes{{"E0717", "k()"}});
    CHECK(errors(girdi + "func main() -> Int { return task.block_on(k()) }\n").front().first ==
          "E0250");
    CHECK(errors(girdi + "async func f() -> Int {\n    var l = L()\n"
                         "    provide Girdi = &l {\n        let (a, b) = await (k(), k())\n"
                         "        return a + b\n    }\n}\nfunc main() {}\n")
              .front()
              .first == "E0717");
    CHECK(errors(girdi + "async func f() -> Int { return await k() }\nfunc main() {}\n") ==
          Codes{{"E0700", "k()"}});
    const std::string saat = "effect Saat { func now() -> Int }\n";
    CHECK(
        errors(girdi + saat +
               "async func f() -> Int uses Girdi, Saat { return await Girdi.more() + Saat.now() }\n"
               "func main() {}\n")
            .empty());
    CHECK(
        errors(girdi + saat +
               "func g() -> yields Int uses Girdi, Saat { yield await Girdi.more() + Saat.now() }\n"
               "func main() {}\n")
            .empty());
}

TEST_CASE("generators that use suspending effects are driven by for loops", "[effects][native]") {
    collection_test::execute(R"(import core
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
effect Girdi {
    mutating suspend func more() -> Int
}
func sayilar(_ n: Int) -> yields Int uses Girdi {
    let kapija = Kapija(broj: 3)
    var i = 0
    while i < n {
        let x = await Girdi.more()
        yield x + kapija.broj - 3
        i += 1
    }
}
func toplam() -> Int uses Girdi {
    var total = 0
    for x in sayilar(2) {
        total += x
    }
    return total
}
struct Liste: Girdi {
    var values: [Int; 6]
    var next: Int
    mutating func more() -> Int {
        let v = self.values[self.next]
        self.next += 1
        return v
    }
}
func main() -> Int {
    var liste = Liste(values: [10, 20, 7, 30, 0, 0], next: 0)
    var total = 0
    provide Girdi = &liste {
        for x in sayilar(3) {
            total += x
        }
        total += await toplam()
        for x in sayilar(5) {
            if x == 0 { break }
        }
    }
    print(total)
    return total
}
)");
    collection_test::execute(R"(import core
import task
effect Girdi {
    mutating suspend func more() -> Int
}
effect Durum<S> {
    mutating suspend func get() -> S
}
func tekrar<T: Copyable>(_ value: T, _ n: Int) -> yields T uses Girdi {
    var i = 0
    while i < n {
        if await Girdi.more() == 0 {
            return
        }
        yield value
        i += 1
    }
}
func ikili() -> yields Int uses Girdi {
    for x in tekrar(5, 2) {
        yield x
        yield await Girdi.more()
    }
}
func durumlar() -> yields Int uses Durum<Int> {
    yield await Durum.get()
    yield await Durum.get()
}
struct Sayac: Durum {
    typealias S = Int
    var n: Int
    mutating func get() -> Int {
        self.n += 1
        return self.n
    }
}
func karma() -> yields Int uses Girdi {
    var sayac = Sayac(n: 0)
    provide Durum = &sayac {
        for d in durumlar() {
            yield d + await Girdi.more()
        }
    }
}
async func asenkron() -> Int uses Girdi {
    var t = 0
    for x in ikili() {
        await task.yield_now()
        t += x
    }
    return t
}
struct Liste: Girdi {
    var values: [Int; 12]
    var next: Int
    mutating func more() -> Int {
        let v = self.values[self.next]
        self.next += 1
        return v
    }
}
struct Yavas: Girdi {
    var next: Int
    mutating async func more() -> Int {
        await task.yield_now()
        self.next += 1
        return self.next
    }
}
async func yavas() -> Int {
    var kaynak = Yavas(next: 0)
    var t = 0
    provide Girdi = &kaynak {
        for x in tekrar(10, 3) {
            t += x
        }
    }
    return t + kaynak.next
}
async func surucu() -> Int {
    var liste = Liste(values: [1, 3, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0], next: 0)
    provide Girdi = &liste {
        return await asenkron()
    }
}
func sade() -> yields Int {
    var liste = Liste(values: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], next: 0)
    provide Girdi = &liste {
        for x in karma() {
            yield x
        }
    }
}
func main() -> Int {
    var liste = Liste(values: [1, 7, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0], next: 0)
    var total = 0
    provide Girdi = &liste {
        for x in ikili() {
            total += x
        }
    }
    var sayac = Sayac(n: 0)
    provide Durum = &sayac {
        dis: for d in durumlar() {
            for e in durumlar() {
                total += d * 10 + e
                continue dis
            }
        }
    }
    for s in consume sade() {
        total += s
    }
    let slow = task.block_on(yavas())
    let driven = task.block_on(surucu())
    return total + slow + driven - 60
}
)");
    collection_test::execute(bitola_ohrid + R"yugo(
effect Girdi { mutating suspend func more() -> Int }
struct Liste: Girdi {
    var n: Int
    mutating func more() -> Int {
        core.log(.info, "more")
        self.n += 1
        return self.n
    }
}
func sayilar() -> yields Int uses Girdi {
    yield await Girdi.more()
    yield await Girdi.more()
}
func ileten() -> Int uses Girdi {
    provide core.Log = core.logger(BitolaKayit(n: 4)) {
        var t = 0
        for x in sayilar() {
            core.log(.info, "x")
            t += x
        }
        return t
    }
}
func main() -> Int {
    provide core.Log = core.logger(OhridKayit()) {
        var liste = Liste(n: 0)
        provide Girdi = &liste {
            let t = await ileten()
            return bitola() * 30 + ohrid() * 2 + t
        }
    }
}
)yugo");
}

TEST_CASE("generator mixed frame diagnostics (E0230, E0258, E0284, E0700, E0717)", "[effects]") {
    const std::string girdi =
        "import core\nimport task\neffect Girdi { mutating suspend func more() -> Int }\n"
        "func sarajevo() -> yields Int uses Girdi { yield await Girdi.more() }\n"
        "struct L: Girdi { mutating func more() -> Int { return 67 } }\n";
    CHECK(errors(girdi +
                 "async func f() -> Int {\n    var l = L()\n"
                 "    provide Girdi = &l { return await sarajevo() }\n}\nfunc main() {}\n") ==
          Codes{{"E0230", "sarajevo()"}});
    CHECK(errors(girdi + "func main() -> Int {\n    var l = L()\n    provide Girdi = &l {\n"
                         "        let s = sarajevo()\n        var t = 0\n"
                         "        for x in s { t += x }\n        return t\n    }\n}\n") ==
          Codes{{"E0258", "s"}});
    CHECK(errors(girdi + "func main() -> Int {\n    var l = L()\n    provide Girdi = &l {\n"
                         "        var s = sarajevo()\n        for x in borrow s { print(x) }\n"
                         "        return 0\n    }\n}\n") == Codes{{"E0258", "borrow s"}});
    CHECK(errors(girdi + "func main() -> Int {\n    var t = 0\n"
                         "    for x in sarajevo() { t += x }\n    return t\n}\n") ==
          Codes{{"E0700", "sarajevo()"}});
    CHECK(errors(girdi + "func main() -> Int {\n    var l = L()\n    provide Girdi = &l {\n"
                         "        var s = sarajevo()\n        return s.next() ?? 0\n    }\n}\n")
              .front() == std::pair<std::string, std::string>{"E0717", "s.next"});
    CHECK(errors(girdi + "func f() -> Int uses Girdi {\n"
                         "    defer { for x in sarajevo() { print(x) } }\n    return 1\n}\n"
                         "func main() {}\n") == Codes{{"E0284", "sarajevo()"}});
    CHECK(errors(girdi + "func main() -> Int {\n    var l = L()\n    provide Girdi = &l {\n"
                         "        let s = sarajevo()\n        var t = 0\n"
                         "        for x in consume s { t += x }\n        return t\n    }\n}\n")
              .empty());
}

TEST_CASE("async generators that use suspending effects are driven by for await",
          "[effects][native]") {
    collection_test::execute(R"(import core
import task
effect Girdi {
    mutating suspend func more() -> Int
}
// Awaits a future, then asks for each element.
async func girdiden(_ n: Int) -> yields Int uses Girdi {
    var i = 0
    while i < n {
        await task.yield_now()
        yield await Girdi.more()
        i += 1
    }
}
// Uses Girdi itself: its loop passes the generator's requests up.
async func ileten() -> Int uses Girdi {
    var t = 0
    for await x in girdiden(2) {
        t += x
    }
    return t
}
struct Liste: Girdi {
    var values: [Int; 4]
    var next: Int
    mutating func more() -> Int {
        let v = self.values[self.next]
        self.next += 1
        return v
    }
}
async func ana() -> Int {
    var total = 0
    var liste = Liste(values: [1, 2, 30, 40], next: 0)
    provide Girdi = &liste {
        for await x in girdiden(2) {
            total += x
        }
        total += await ileten()
    }
    return total
}
func main() -> Int {
    return task.block_on(ana()) - 6
}
)");
    collection_test::execute(bitola_ohrid + R"yugo(
effect Girdi { mutating suspend func more() -> Int }
effect Saat { func now() -> Int }
struct Sabit: Saat { func now() -> Int { return 7 } }
struct Yavas: Girdi {
    var next: Int
    mutating async func more() -> Int {
        await task.yield_now()
        core.log(.info, "more")
        self.next += 1
        return self.next
    }
}
async func uretici() -> yields Int uses Girdi, Saat {
    provide core.Log = core.logger(BitolaKayit(n: 5)) {
        core.log(.info, "g1")
        await task.yield_now()
        core.log(.info, "g2")
        yield await Girdi.more() + Saat.now()
        core.log(.info, "g3")
        yield await Girdi.more()
    }
}
async func tuketici() -> Int {
    var kaynak = Yavas(next: 0)
    var t = 0
    provide Saat = Sabit() {
        provide Girdi = &kaynak {
            for await x in uretici() {
                core.log(.info, "c")
                t += x
            }
        }
    }
    return t
}
func main() -> Int {
    provide core.Log = core.logger(OhridKayit()) {
        let t = task.block_on(tuketici())
        return bitola() * 10 + ohrid() * 3 + t + 15
    }
}
)yugo");
}

TEST_CASE("Yield<T> helpers that use suspending effects yield and request through their caller",
          "[effects][generators][native]") {
    collection_test::execute(R"(import core
import task
struct Kapija {
    let broj: Int
    deinit { print(self.broj) }
}
effect Girdi {
    mutating suspend func more() -> Int
}
// Yields what it reads until 0, then returns how many it read.
func okuyucu() -> Int uses Yield<Int>, Girdi {
    let _kapija = Kapija(broj: 3)
    var n = 0
    while true {
        let x = await Girdi.more()
        if x == 0 {
            return n
        }
        yield x
        n += 1
    }
}
func ic() -> Int uses Yield<Int>, Girdi {
    let a = await okuyucu()
    yield a * 100
    return a
}
// A generator that uses Girdi delegates; its requests pass up to the loop.
func sayilar() -> yields Int uses Girdi {
    let k = await ic()
    yield k
}
// A plain generator answers with its own provide.
func kendi() -> yields Int {
    var liste = Liste(values: [5, 6, 0, 0, 0, 0, 0, 0], next: 0)
    provide Girdi = &liste {
        let k = await okuyucu()
        yield k
    }
}
async func asenkron() -> yields Int uses Girdi {
    await task.yield_now()
    let k = await okuyucu()
    yield k
}
struct Liste: Girdi {
    var values: [Int; 8]
    var next: Int
    mutating func more() -> Int {
        let v = self.values[self.next]
        self.next += 1
        return v
    }
}
async func surucu() -> Int {
    var liste = Liste(values: [7, 8, 0, 0, 0, 0, 0, 0], next: 0)
    var t = 0
    provide Girdi = &liste {
        for await x in asenkron() {
            t += x
        }
    }
    return t
}
func main() -> Int {
    var liste = Liste(values: [1, 2, 0, 0, 0, 0, 0, 0], next: 0)
    var total = 0
    provide Girdi = &liste {
        for x in sayilar() {
            total += x
        }
    }
    for y in consume kendi() {
        total += y
    }
    total += task.block_on(surucu())
    return total - 168
}
)");
}

TEST_CASE(
    "Yield<T> helpers with suspending effects keep their placement rules (E0230, E0700, E0717)",
    "[effects]") {
    const std::string girdi =
        "import core\neffect Girdi { mutating suspend func more() -> Int }\n"
        "func h() -> Int uses Yield<Int>, Girdi { yield await Girdi.more(); return 1 }\n"
        "struct L: Girdi { mutating func more() -> Int { return 67 } }\n";
    CHECK(errors(girdi + "func main() -> Int {\n    var l = L()\n"
                         "    provide Girdi = &l { return await h() }\n}\n") ==
          Codes{{"E0230", "h()"}});
    CHECK(errors(girdi + "func g() -> yields Bool {\n    var l = L()\n"
                         "    provide Girdi = &l { let _ = await h(); yield true }\n}\n"
                         "func main() {}\n") == Codes{{"E0230", "h()"}});
    CHECK(errors(girdi + "func g() -> yields Int {\n    let k = await h()\n    yield k\n}\n"
                         "func main() {}\n") == Codes{{"E0700", "h()"}});
    CHECK(errors(girdi + "func g() -> yields Int uses Girdi {\n"
                         "    let (a, b) = await (h(), h())\n    yield a + b\n}\nfunc main() {}\n")
              .front() == std::pair<std::string, std::string>{"E0717", "h()"});
    CHECK(errors(girdi + "func g() -> yields Int uses Girdi {\n    let k = await h()\n"
                         "    yield k\n}\nfunc main() {}\n")
              .empty());
}
