#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static std::unique_ptr<Compilation> generic_program(std::string source) {
    return compile_for_host({{"generic.yugo", std::move(source)}});
}
TEST_CASE("generic functions are checked symbolically and instantiated concretely", "[generics]") {
    auto c = generic_program(R"(
func identity<T>(_ value: T) -> T { return consume value }
func copy<T: Copyable>(_ value: borrowing T) -> T { return value }
func count<T, const N: Int>(_ values: borrowing [T; N]) -> Int { return N }
func main() -> Int {
    let values = [60, 7]
    let answer = identity<Int>(values[0]) + copy<Int>(values[1])
    assert(count<Int, 2>(values) == 2)
    return answer
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("array literals and conditional values infer generic arguments", "[generics]") {
    auto c = generic_program(R"(
enum Yon { case kuzey, guney }
struct Sanduk<T> { let v: T }
func id<T>(_ v: T) -> T { return consume v }
func ikili<T: Copyable>(_ p: (T, T)) -> T { return p.1 }
func main() -> Int {
    let ready = true
    let x = 60
    let yonler = id([Yon.kuzey, .guney])
    let sanduk = Sanduk(v: [Optional<Int>.some(2), .none])
    _ = sanduk
    var total = id(if ready { 60 } else { 0 })
    total += id(switch x { case 60: 7 default: 0 })
    total += -(id(if ready { 6 } else { 0 })) + ikili((if ready { 1 } else { 2 }, 6))
    switch yonler[1] {
    case .guney: total += 0
    case .kuzey: total += 100
    }
    return total
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("unused generic bodies reject operations not justified by their contracts",
          "[generics][diagnostics]") {
    for (auto source : {"func bad<T>(_ value: T) -> T { return value }",
                        "func bad<T>(_ value: T) -> Int { return value.missing }",
                        "func bad<T>(_ value: T) -> T { return value + value }",
                        "func bad<const N: Int>(_ value: [Int; N + 1]) -> [Int; N] { "
                        "return value }"}) {
        auto c = generic_program(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->module.functions.size() == 1);
    }
}
TEST_CASE("generic records enums methods and destructors retain type arguments",
          "[generics][ownership]") {
    auto c = generic_program(R"(
struct Box<T: Copyable> {
    let value: T
    func get() -> T { return self.value }
    static func make(_ value: T) -> Self { return Self(value: consume value) }
}
struct Cleanup<T> {
    let value: T
    deinit { print(7) }
}
enum Choice<T> { case none; case some(T) }
func main() -> Int {
    let box: Box<Int> = Box<Int>.make(67)
    let resource = Cleanup<Int>(value: box.get())
    let value: Choice<Int> = Choice<Int>.some(resource.value)
    switch value {
    case .some(let answer): return answer
    case .none: return 0
    }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK(result.result == 67);
    CHECK(result.output == "7\n");
}
TEST_CASE("method-only protocols dispatch through explicit conformances", "[generics][protocols]") {
    auto c = generic_program(R"(
protocol Value {
    func value() -> Int
    mutating func add(_ amount: Int)
    static func make() -> Self
}
struct Counter: Value {
    var number: Int
    func value() -> Int { return self.number }
    mutating func add(_ amount: Int) { self.number += amount }
    static func make() -> Self { return Self(number: 60) }
}
func read<T: Value>(_ value: borrowing T) -> Int { return value.value() }
func advance<T: Value>(_ value: inout T) { value.add(7) }
func create<T: Value>() -> T { return T.make() }
func main() -> Int {
    var value = create<Counter>()
    advance<Counter>(&value)
    return read<Counter>(value)
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("generic constraints and protocol signatures have related diagnostics",
          "[generics][diagnostics]") {
    for (auto source :
         {"protocol P { func get() -> Int }\nstruct S: P {}",
          "protocol P { mutating func get() -> Int }\nstruct S: P { func get() -> Int { return 67 "
          "} }",
          "func copy<T: Copyable>(_ value: borrowing T) -> T { return value }\nnoncopyable struct "
          "S {}\nfunc main() { let value = S(); copy<S>(value) }",
          "func f<T>() {}\nfunc main() { f<Ref<Int>>() }"}) {
        auto c = generic_program(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code.starts_with("E025"));
    }
}
TEST_CASE("unused generic recursive inline definitions and expanding instances are bounded",
          "[generics][robustness]") {
    auto c = generic_program("struct Infinite<T> { let next: Infinite<[T; 1]> }");
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0205");
    c = generic_program("func expand<T>() { expand<[T; 1]>() }\nfunc main() { expand<Int>() }");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0252");
    CHECK_FALSE(c->diagnostics.all()[0].labels.empty());
}
TEST_CASE("the specialization budget counts instances, not source functions",
          "[generics][robustness]") {
    std::string source = "func velicina<const N: Int>() -> Int { let n = #size_of([u8; N]); "
                         "return n }\nfunc zbir<const N: Int>() -> Int { return N }\n";
    std::string body = "func main() -> Int {\n    var ukupno = 0\n";
    for (unsigned i = 1; i <= 2100; ++i) {
        auto k = std::to_string(i);
        source += "func obicna" + k + "() -> Int { return " + k + " }\n";
        body += "    ukupno += velicina<" + k + ">() - zbir<" + k + ">() + obicna" + k + "() - " +
                k + "\n";
    }
    auto c = generic_program(source + body + "    return ukupno + 67\n}\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(c->module.functions.size() > 6300);
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("unused generic bodies have mandatory availability and optional loan analysis",
          "[generics][borrowing]") {
    for (bool check : {true, false}) {
        CompileOptions options;
        options.borrow_check = check;
        auto c = compile_for_host({{"unused.yugo", R"(
func invalid<T>(_ value: T) {
    let first = consume value
    let second = consume value
}
)"}},
                                  options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0221");
        CHECK(c->module.functions.size() == 1);
        for (auto source :
             {"func invalid<T>(_ input: borrowing T) -> Ref<Int> from input { let local = 67; "
              "return borrow local }",
              "func use<T>(_ view: Ref<T>) {}\nfunc invalid<T>(_ value: inout T, _ replacement: T) "
              "{ let view = borrow value; value = consume replacement; use<T>(view) }"}) {
            c = compile_for_host({{"unused.yugo", source}}, options);
            INFO(c->diagnostics.render_text(c->sources));
            CHECK(c->ok() == !check);
            if (check) {
                auto code = c->diagnostics.all()[0].code;
                CHECK((code == "E0211" || code == "E0218"));
                CHECK_FALSE(c->diagnostics.all()[0].labels.empty());
            }
        }
    }
}
