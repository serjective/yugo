#include "yugo/frontend.h"
#include "hosted_compile.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static std::unique_ptr<Compilation> checked(std::string source, CompileOptions options = {}) {
    auto result = compile_for_host({{"test.yugo", std::move(source)}}, options);
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    return result;
}
TEST_CASE("scalar control flow has independent executable MIR", "[frontend][mir]") {
    auto c = checked(R"(
func factorial(_ n: Int) -> Int {
    var result = 1
    for i in 1...n { result *= i }
    return result
}
func main() -> Int {
    var n = 0
    while n < 3 { n += 1 }
    if n == 3 && factorial(5) == 120 { return 67 }
    return 1
}
)");
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(mir::dump(c->module).find("borrow-check=on") != std::string::npos);
}
TEST_CASE("aggregate values copy and inout aliases explicitly", "[frontend][mir]") {
    auto c = checked(R"(
struct Pair { var first: Int; let second: Int
    mutating func increment() { self.first += 1 }
}
func change(_ value: inout Int) { value += 2 }
func main() -> Int {
    var a = Pair(first: 60, second: 4)
    let b = a
    a.increment()
    change(&a.first)
    var values = [1, 2, 3]
    values[1] = a.first
    assert(b.first == 60)
    return values[1] + a.second
}
)");
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}
TEST_CASE("diagnostics preserve source and related declaration", "[diagnostics]") {
    auto c =
        compile_for_host({{"immutable.yugo", "func main() { let count = 67\n count = 68\n }\n"}});
    REQUIRE_FALSE(c->ok());
    REQUIRE(c->diagnostics.all().size() == 1);
    const auto& error = c->diagnostics.all()[0];
    CHECK(error.code == "E0206");
    CHECK(c->sources.text(error.span) == "count");
    REQUIRE(error.labels.size() == 1);
    CHECK(c->sources.position(error.labels[0].span).line == 1);
    auto json = c->diagnostics.render_json(c->sources);
    CHECK(json.find("\"E0206\"") != std::string::npos);
    CHECK(json.find("immutable.yugo") != std::string::npos);
}
TEST_CASE("atom views stay valid while more atoms are interned", "[frontend]") {
    Atoms atoms;
    auto first = atoms.intern("conforms");
    auto view = atoms.get(first);
    for (int i = 0; i < 100000; ++i) {
        atoms.intern("istanbul_" + std::to_string(i));
    }
    CHECK(view.data() == atoms.get(first).data());
    CHECK(view == "conforms");
}
TEST_CASE("literal ranges and conversions are explicit", "[frontend]") {
    auto c = compile_for_host({{"test.yugo", "func main() { let n: i8 = 128 }"}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0204");
    c = compile_for_host({{"test.yugo", "func main() { let n: Int = 67\n let small: i8 = n }"}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0203");
    auto valid = checked("func main() -> Int { let n: i8 = -128; return Int(n) + 195 }");
    CHECK(mir::interpret(valid->module).result == 67);
}
TEST_CASE("profile arithmetic is defined and separately configurable", "[mir]") {
    std::string source = "func main() -> Int { var n: i8 = 127; n += 1; return Int(n) }";
    auto debug = checked(source);
    CHECK(mir::interpret(debug->module).error == "integer overflow");
    CompileOptions options;
    options.profile = Profile::Release;
    auto release = checked(source, options);
    auto value = mir::interpret(release->module);
    CHECK(value.ok());
    CHECK(static_cast<int64_t>(value.result) == -128);
    options.overflow_checks = true;
    CHECK(mir::interpret(checked(source, options)->module).error == "integer overflow");
}
TEST_CASE("MIR rejects invalid operands and branch initialization", "[mir]") {
    auto c = checked("func main() -> Int { return 67 }");
    auto& function = c->module.functions[c->module.main.value];
    function.blocks[1].terminator.value = mir::LocalId{999};
    Diagnostics errors;
    CHECK_FALSE(mir::verify(c->module, errors));
    CHECK(errors.all()[0].code == "E0901");
    c = checked("func main() -> Int { let n = 67; return n }");
    auto& fn = c->module.functions[c->module.main.value];
    fn.blocks[1].instructions.erase(fn.blocks[1].instructions.begin() + 1);
    Diagnostics uninitialized;
    CHECK_FALSE(mir::verify(c->module, uninitialized));
    CHECK(uninitialized.all()[0].code == "E0221");
}
TEST_CASE("short circuit and argument evaluation order are observable", "[mir]") {
    auto c = checked(R"(
func next(_ counter: inout Int) -> Int { counter += 1; return counter }
func combine(_ a: Int, _ b: Int) -> Int { return a * 10 + b }
func main() -> Int {
    var counter = 0
    let ignored = false && next(&counter) == 1
    let result = combine(next(&counter), next(&counter))
    assert(!ignored)
    assert(counter == 2)
    return result + 55
}
)");
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("unsupported constructs produce source diagnostics before lowering", "[diagnostics]") {
    for (const auto& source :
         {"func main() { let x = 1...3 }", "func main() { let x = ~1.5 }",
          "func main() { let x = *67 }", "func main() { let x = 67? }", "func f(_ x: Void) {}",
          "func main() { var x = true; x += false }"}) {
        auto c = compile_for_host({{"unsupported.yugo", source}});
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
}
TEST_CASE("parser recovers bounds diagnostics and supplies unambiguous fixits", "[diagnostics]") {
    CompileOptions options;
    options.max_errors = 2;
    auto c = compile_for_host(
        {{"broken.yugo", "func main() {\n let a = ;\n let b = ;\n let c = ;\n}"}}, options);
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.error_count() <= 2);
    c = compile_for_host({{"separators.yugo", "func main() { let a = 1 let b = 2 }"}});
    REQUIRE_FALSE(c->ok());
    REQUIRE(!c->diagnostics.all()[0].fixes.empty());
    auto fix = c->diagnostics.all()[0].fixes[0];
    CHECK(fix.machine_applicable);
    CHECK(fix.span.begin == fix.span.end);
    std::string fixed = "func main() { let a = 1 let b = 2 }";
    fixed.insert(fix.span.begin, fix.replacement);
    CHECK(compile_for_host({{"separators.yugo", fixed}})->ok());
    std::string nested =
        "func main() { let x = " + std::string(600, '(') + "67" + std::string(600, ')') + " }";
    c = compile_for_host({{"deep.yugo", nested}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].message.find("nesting") != std::string::npos);
}
TEST_CASE("integer oracle preserves all 64 bits through conversions", "[mir]") {
    auto c = checked(R"(
func main() {
    let max: u64 = 18446744073709551615
    print(u64(max))
    let large: i64 = 9223372036854775807
    print(u64(large))
    let low: i8 = -128
    print(Int(low))
}
)");
    auto result = mir::interpret(c->module);
    REQUIRE(result.ok());
    CHECK(result.output == "18446744073709551615\n9223372036854775807\n-128\n");
}
TEST_CASE("function signatures may wrap before their result and body", "[frontend]") {
    auto c = compile_for_host({{"wrapped.yugo", R"(
func value(_ input: borrowing Int)
    ->
    Ref<Int>
    from input
{
    return borrow input
}
func main()
    -> Int
{
    let input = 67
    return value(input).pointee
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
