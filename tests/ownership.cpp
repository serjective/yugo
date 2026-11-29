#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
TEST_CASE("scope cleanup follows moves replacement loops and early return", "[ownership]") {
    const std::string source = R"(
struct Resource { let id: Int; deinit { print(self.id) } }
func take(_ value: Resource) { print(value.id + 100) }
func nested() -> Resource {
    let before = Resource(id: 7)
    let result = Resource(id: 8)
    return consume result
}
func main() {
    let first = Resource(id: 1)
    var second = Resource(id: 2)
    second = Resource(id: 3)
    take(consume first)
    for i in 4...6 {
        let iteration = Resource(id: i)
        if i == 5 { continue }
        if i == 6 { break }
    }
    drop(second)
    let last = nested()
}
)";
    for (bool borrow_check : {true, false}) {
        CompileOptions options;
        options.borrow_check = borrow_check;
        auto c = compile_for_host({{"resources.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.output == "2\n101\n1\n4\n5\n6\n3\n7\n8\n");
    }
}
TEST_CASE("noncopyability and use after move are mandatory", "[ownership][diagnostics]") {
    for (bool borrow_check : {true, false}) {
        CompileOptions options;
        options.borrow_check = borrow_check;
        const std::string prefix = "noncopyable struct Item { let value: Int }\n";
        for (auto body : {"let x = Item(value: 67); let y = x",
                          "let x = Item(value: 67); let y = consume x; print(x.value)",
                          "let x = Item(value: 67); if true { drop(x) }; print(x.value)",
                          "let x = Item(value: 67); drop(x); drop(x)"}) {
            auto c = compile_for_host({{"moves.yugo", prefix + "func main() { " + body + " }"}},
                                      options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            CHECK((c->diagnostics.all()[0].code == "E0220" ||
                   c->diagnostics.all()[0].code == "E0221"));
        }
    }
}
TEST_CASE("aggregate cleanup is reversed and borrowing never consumes", "[ownership]") {
    auto c = compile_for_host({{"cleanup.yugo", R"(
struct Resource { let id: Int; deinit { print(self.id) } }
struct Pair {
    let a: Resource
    let b: Resource
    deinit { print(67) }
}
func inspect(_ value: borrowing Pair) { print(value.a.id + value.b.id) }
func main() {
    let pair = Pair(a: Resource(id: 1), b: Resource(id: 2))
    inspect(pair)
    let array = [Resource(id: 3), Resource(id: 4)]
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == "3\n4\n3\n67\n2\n1\n");
}
TEST_CASE("moves cannot partially initialize borrowed or nested storage", "[ownership]") {
    for (auto source :
         {"noncopyable struct Item { let value: Int }\nfunc take(_ x: borrowing Item) { let y = "
          "consume x }",
          "noncopyable struct Item { let value: Int }\nstruct Box { let item: Item }\nfunc main() "
          "{ let b = Box(item: Item(value: 67)); let x = consume b.item }"}) {
        auto c = compile_for_host({{"partial.yugo", source}});
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0220");
    }
}
TEST_CASE("availability of long functions with short-circuit conditions stays linear",
          "[ownership]") {
    std::string source = "func main() {\n    var belgrade = 0\n";
    for (int k = 0; k < 1500; ++k) {
        source += "    if belgrade > " + std::to_string(k) +
                  " && (belgrade < 10 || belgrade == 67) { belgrade += 1 }\n";
    }
    source += "    print(belgrade)\n}\n";
    auto c = compile_for_host({{"long.yugo", source}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    CHECK(result.output == "0\n");
}
