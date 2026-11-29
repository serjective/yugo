#include "concurrency_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using namespace yugo::concurrency_test;

TEST_CASE("'?' wraps failures through declared from cases with normal cleanup",
          "[propagation][variants]") {
    execute(R"(
struct Kapija { let id: Int; deinit { print(self.id) } }
struct IzmirError { let code: Int; let note: Kapija }
enum ParseError { case empty; case bad(Int) }
enum ConfigError {
    case io(IzmirError) from
    case parse(ParseError) from
    case missing
}
func read(_ ok: Bool) -> Result<Int, IzmirError> {
    if ok { return .ok(60) }
    return .err(IzmirError(code: 5, note: Kapija(id: 3)))
}
func parse(_ n: Int) -> Result<Int, ParseError> {
    if n > 100 { return .err(.bad(n)) }
    return .ok(n + 7)
}
func load(_ ok: Bool, _ extra: Int) -> Result<Int, ConfigError> {
    let guard_value = Kapija(id: 1)
    let base = read(ok)?
    let value = parse(base + extra)?
    return .ok(value)
}
func main() -> Int {
    var total = 0
    switch load(false, 0) {
    case .err(let failure):
        switch consume failure {
        case .io(let io): total += io.code
        default: return 1
        }
    case .ok(_): return 2
    }
    switch load(true, 67) {
    case .err(let failure):
        switch consume failure {
        case .parse(let parsed):
            switch parsed { case .bad(let n): total += n - 127; default: return 3 }
        default: return 4
        }
    case .ok(_): return 5
    }
    switch load(true, 0) {
    case .ok(let value): return total + value - 5
    case .err(_): return 6
    }
}
)",
            {67, "1\n3\n1\n1\n"});
}

TEST_CASE("'?' conversion works in async and generic functions", "[propagation][async]") {
    execute(R"(
import core
import task
struct IzmirError { let code: Int }
enum ConfigError { case io(IzmirError) from; case missing }
func read(_ ok: Bool) -> Result<Int, IzmirError> {
    if ok { return .ok(60) }
    return .err(IzmirError(code: 7))
}
async func fetch(_ ok: Bool) -> Result<Int, ConfigError> {
    await task.yield_now()
    let value = read(ok)?
    return .ok(value + 7)
}
func wrap<T: Copyable>(_ value: T, _ ok: Bool) -> Result<T, ConfigError> {
    let _ = read(ok)?
    return .ok(value)
}
func main() -> Int {
    var total = 0
    switch task.block_on(fetch(true)) { case .ok(let v): total += v; default: return 1 }
    switch task.block_on(fetch(false)) {
    case .err(let failure):
        switch failure { case .io(let io): total -= io.code; default: return 2 }
    default: return 3
    }
    switch wrap(7, true) { case .ok(let v): total += v; default: return 4 }
    switch wrap(true, false) { case .err(_): total += 0; default: return 5 }
    return total
}
)");
}

TEST_CASE("from cases are validated where they are declared", "[propagation][diagnostics]") {
    auto c = compile(R"(
struct IzmirError { let code: Int }
enum Wrapper<T> {
    case plain(T) from
    case pair(Int, Int) from
    case nothing from
    case first(IzmirError) from
    case second(IzmirError) from
    case other(T)
}
func main() -> Int { return 67 }
)");
    REQUIRE_FALSE(c->ok());
    std::vector<std::string> spans;
    for (const auto& diagnostic : c->diagnostics.all()) {
        CHECK(diagnostic.code == "E0226");
        spans.emplace_back(c->sources.text(diagnostic.span));
    }
    CHECK(spans == std::vector<std::string>{"plain(T) from", "pair(Int, Int) from", "nothing from",
                                            "second(IzmirError) from"});
    const auto& duplicate = c->diagnostics.all()[3];
    REQUIRE(duplicate.labels.size() == 1);
    CHECK(c->sources.text(duplicate.labels[0].span) == "first(IzmirError) from");
}

TEST_CASE("'?' without a from case explains the conversion rule", "[propagation][diagnostics]") {
    auto c = compile(R"(
struct IzmirError { let code: Int }
enum ConfigError { case io(IzmirError); case missing }
func read() -> Result<Int, IzmirError> { return .ok(67) }
func load() -> Result<Int, ConfigError> { let value = read()?; return .ok(value) }
func plain() -> Result<Int, Int> { let value = read()?; return .ok(value) }
func main() -> Int { return 67 }
)");
    REQUIRE_FALSE(c->ok());
    const auto& all = c->diagnostics.all();
    REQUIRE(all.size() == 2);
    CHECK(all[0].code == "E0222");
    CHECK(c->sources.text(all[0].span) == "read()?");
    REQUIRE(all[0].labels.size() == 1);
    CHECK(c->sources.text(all[0].labels[0].span) == "io(IzmirError)");
    REQUIRE(all[0].fixes.size() == 1);
    CHECK(all[0].fixes[0].replacement == " from");
    CHECK_FALSE(all[0].fixes[0].machine_applicable);
    CHECK(c->diagnostics.render_json(c->sources).find("\"applicability\":\"suggested\"") !=
          std::string::npos);
    CHECK(all[1].code == "E0222");
    CHECK(all[1].fixes.empty());
    CHECK(
        first_error("func f(_ x: Result<Int, i32>) -> Result<Int, Int> { return .ok(x?) }").code ==
        "E0222");
    CHECK(first_error("func f(_ x: Int?) -> Result<Int, Int> { return .ok(x?) }").code == "E0222");
}
