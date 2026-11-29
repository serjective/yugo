#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
TEST_CASE("function values have exact signatures and preserve generic instances", "[functions]") {
    auto c = compile_for_host({{"function.yugo", R"(
func add(_ first: Int, amount: Int) -> Int { return first + amount }
func identity<T>(_ value: T) -> T { return consume value }
func apply<T>(_ operation: (T) -> T, _ value: T) -> T { return operation(consume value) }
func choose() -> (Int, Int) -> Int { return add }
struct Operations {
    let combine: (Int, Int) -> Int
    static func count(_ value: Int) -> Int { return value }
}
func main() -> Int {
    let operation: (Int, Int) -> Int = add
    let callbacks = Operations(combine: operation)
    let staticMethod = Operations.count
    assert(staticMethod(67) == 67)
    assert(choose()(60, 7) == 67)
    return apply<Int>(identity<Int>, callbacks.combine(60, 7))
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    auto dump = mir::dump(c->module);
    CHECK(dump.find("function-address") != std::string::npos);
    CHECK(dump.find("indirect-call") != std::string::npos);
}
TEST_CASE("indirect calls transfer owned resources exactly once", "[functions][ownership]") {
    auto c = compile_for_host({{"function.yugo", R"(
struct Resource { let value: Int; deinit { print(self.value) } }
func consumeResource(_ value: Resource) -> Int { return value.value }
func perform<T>(_ action: (T) -> Int, _ value: T) -> Int { return action(consume value) }
func main() -> Int {
    let resource = Resource(value: 67)
    return perform<Resource>(consumeResource, consume resource)
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK(result.result == 67);
    CHECK(result.output == "67\n");
}
TEST_CASE("function pointer calls and mismatched signatures are diagnosed",
          "[functions][diagnostics]") {
    for (auto source :
         {"func f(_ x: Int) -> Int { return x }\nfunc main() { let p: (Bool) -> Int = f }",
          "unsafe func f() {}\nfunc main() { let p = f; p() }",
          "func use(_ callback: (Int) -> Int) { callback(value: 67) }",
          "func use(_ callback: (Int) -> Int) { callback() }"}) {
        auto c = compile_for_host({{"function.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
    auto c = compile_for_host(
        {{"unsafe.yugo", "unsafe func f() -> Int { return 67 }\nfunc main() -> Int { "
                         "let p: unsafe () -> Int = f; unsafe { return p() } }"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("MIR function-address signature mismatches are rejected", "[functions][mir]") {
    auto c = compile_for_host(
        {{"function.yugo", "func answer() -> Int { return 67 }\nfunc main() -> Int { "
                           "let p = answer; return p() }"}});
    REQUIRE(c->ok());
    auto main = c->module.main;
    bool changed = false;
    for (auto& block : c->module.functions[main.value].blocks) {
        for (auto& instruction : block.instructions) {
            if (instruction.op == mir::Op::FunctionAddress) {
                c->module.functions[instruction.callee.value].unsafe = true;
                changed = true;
            }
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    CHECK(diagnostics.all()[0].code == "E0901");
}
