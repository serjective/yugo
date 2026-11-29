#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
TEST_CASE("repeated aggregate children are traversed as a bounded graph",
          "[generics][robustness]") {
    std::string source = "struct Layer0 { let value: Int }\n";
    for (unsigned i = 1; i < 66; ++i) {
        auto previous = "Layer" + std::to_string(i - 1);
        source += "struct Layer" + std::to_string(i) + " { let a: " + previous +
                  "; let b: " + previous + " }\n";
    }
    auto c = compile_for_host({{"graph.yugo", source}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0205");
}
TEST_CASE("nested applications of the same nominal definition can have finite storage",
          "[generics]") {
    auto c = compile_for_host({{"nested.yugo", R"(
struct Box<T> { let value: T }
struct Outer { let value: Box<Box<Int>> }
func main() -> Int {
    let value = Outer(value: Box<Box<Int>>(value: Box<Int>(value: 67)))
    return value.value.value.value
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("type description growth and generic name ambiguity have diagnostics",
          "[generics][diagnostics]") {
    for (auto source : {"func grow<T>() { grow<(T, T)>() }\nfunc main() { grow<Int>() }",
                        "protocol P {}\nstruct P {}", "func f<const N: Int>(_ N: Int) {}",
                        "func f<Shared>() {}", "func f<Allocator>() {}", "func f<ReadSpan>() {}",
                        "noncopyable enum Token { case empty }\nfunc invalid(_ value: Token) -> "
                        "Token { return value }"}) {
        auto c = compile_for_host({{"bounded.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK_FALSE(c->diagnostics.all()[0].code == "E0901");
    }
}
