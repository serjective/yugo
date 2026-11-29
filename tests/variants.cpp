#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
TEST_CASE("tuples and exhaustive enum matching preserve values", "[variants]") {
    auto c = compile_for_host({{"variants.yugo", R"(
enum Number { case absent; case small(i8); case pair(Int, Int) }
func total(_ number: Number) -> Int {
    switch number {
    case .absent: return 0
    case .small(let value): return Int(value)
    case .pair(let first, let second): return first + second
    }
}
func main() -> Int {
    var tuple = (60, true)
    tuple.0 += 1
    let number = Number.pair(tuple.0, 6)
    let zero = Number.absent
    assert(total(zero) == 0)
    return total(number)
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}
TEST_CASE("Optional and Result propagation preserve cleanup and failure payloads",
          "[variants][ownership]") {
    auto c = compile_for_host({{"result.yugo", R"(
struct Resource { let id: Int; deinit { print(self.id) } }
enum Failure { case missing; case invalid(Int) }
func input(_ fail: Bool) -> Result<Int, Failure> {
    if fail { return .err(.invalid(67)) }
    return .ok(60)
}
func compute(_ fail: Bool) -> Result<Int, Failure> {
    let resource = Resource(id: 1)
    let value = input(fail)?
    return .ok(value + 7)
}
func maybe(_ present: Bool) -> Int? {
    if present { return .some(67) }
    return nil
}
func forward(_ present: Bool) -> Int? {
    let resource = Resource(id: 2)
    let value = maybe(present)?
    return .some(value)
}
func main() {
    switch compute(true) {
    case .ok(let value): print(value)
    case .err(let error):
        switch error {
        case .missing: print(0)
        case .invalid(let code): print(code)
        }
    }
    switch compute(false) {
    case .ok(let value): print(value)
    case .err(let error): print(-1)
    }
    switch forward(false) {
    case .none: print(3)
    case .some(let value): print(value)
    }
    switch forward(true) {
    case .none: print(4)
    case .some(let value): print(value)
    }
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == "1\n67\n1\n67\n2\n3\n2\n67\n");
}
TEST_CASE("enum payload ownership transfers and default returns clean up",
          "[variants][ownership]") {
    auto c = compile_for_host({{"variant_resources.yugo", R"(
struct Resource { let id: Int; deinit { print(self.id) } }
enum Owned { case none; case one(Resource); case two(Resource, Resource) }
func discard(_ value: Owned) {
    switch consume value { default: return }
}
func match(_ value: Owned) {
    switch consume value {
    case .none: return
    case .one(let resource): print(resource.id + 100)
    case .two(let a, let b): print(a.id + b.id)
    }
}
func main() {
    discard(Owned.one(Resource(id: 1)))
    match(Owned.two(Resource(id: 2), Resource(id: 3)))
    let tuple = (Resource(id: 4), Resource(id: 5))
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == "1\n5\n3\n2\n5\n4\n");
}
TEST_CASE("matching diagnoses missing duplicate and invalid payload cases",
          "[variants][diagnostics]") {
    for (auto source :
         {"enum E { case a; case b(Int) }\nfunc f(_ x: E) { switch x { case .a: return } }",
          "enum E { case a }\nfunc f(_ x: E) { switch x { case .a: return; case .a: return } }",
          "enum E { case a(Int) }\nfunc f(_ x: E) { switch x { case .a: return } }",
          "func f(_ x: Int?) -> Int { return x? }",
          "func f(_ x: Result<Int, i32>) -> Result<Int, Int> { return .ok(x?) }"}) {
        auto c = compile_for_host({{"invalid_match.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK((c->diagnostics.all()[0].code == "E0222" || c->diagnostics.all()[0].code == "E0223"));
    }
}
