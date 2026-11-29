#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <chrono>

using namespace yugo;
TEST_CASE("source mutations produce diagnostics without invalid IR or process exits",
          "[robustness]") {
    const std::string seed = R"(
struct Pair { var x: Int; let y: Int }
enum Number { case none; case some(Int) }
func change(_ x: inout Int) { x += 1 }
func main() -> Int {
    var p = Pair(x: 60, y: 6)
    change(&p.x)
    let values = [p.x, p.y]
    var sum = 0
    for i in 0..<2 { sum += values[i] }
    if sum > 0 { return sum }
    return 0
}
)";
    uint32_t state = 67;
    auto random = [&] {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        return state;
    };
    std::string punctuation = "(){}[]:;,<>!?=+-*/\n";
    for (unsigned i = 0; i < 400; ++i) {
        auto source = seed;
        size_t at = random() % source.size();
        if (i % 3 == 0) {
            source.erase(at, 1 + random() % 6);
        } else if (i % 3 == 1) {
            source.insert(at, 1, punctuation[random() % punctuation.size()]);
        } else {
            source[at] = punctuation[random() % punctuation.size()];
        }
        INFO("mutation " << i << "\n" << source);
        std::unique_ptr<Compilation> c;
        REQUIRE_NOTHROW(c = compile_for_host({{"mutation.yugo", source}}));
        for (const auto& diagnostic : c->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
            CHECK(diagnostic.span.end >= diagnostic.span.begin);
        }
    }
}
TEST_CASE("malformed MIR type metadata is rejected before layout traversal", "[robustness][mir]") {
    mir::Module module;
    auto record = module.types.record("Invalid");
    module.types[record].data = std::monostate{};
    Diagnostics errors;
    CHECK_FALSE(mir::verify(module, errors));
    REQUIRE(errors.has_errors());
    CHECK(errors.all()[0].code == "E0901");
    mir::Module other;
    auto pointer = other.types.pointer(mir::builtin(mir::Builtin::I64), true);
    other.types[pointer].data = mir::PointerType{mir::TypeId{9999}, true};
    Diagnostics second;
    CHECK_FALSE(mir::verify(other, second));
    auto compiled = compile_for_host({{"valid.yugo", "func main() { print(67) }"}});
    REQUIRE(compiled->ok());
    compiled->module.functions[compiled->module.main.value].locals.clear();
    Diagnostics missing_locals;
    CHECK_FALSE(mir::verify(compiled->module, missing_locals));
}
TEST_CASE("method temporaries and unsupported storage receive source errors", "[robustness]") {
    auto borrowed = compile_for_host(
        {{"boundary.yugo", "struct Item { let x: Int; func get() -> Int { return self.x } }\n"
                           "func main() { print(Item(x: 67).get()) }"}});
    INFO(borrowed->diagnostics.render_text(borrowed->sources));
    CHECK(borrowed->ok());
    for (auto source :
         {"struct Item { var x: Int; mutating func set() { self.x = 7 } }\nfunc main() { "
          "Item(x: 67).set() }",
          "struct Item { static let x: Int }\n", "@unknown struct Item { let x: Int }\n",
          "func main() { let value: Optional<Void> = nil }",
          "@extern(\"C\", name: \"f\") unsafe func a()\n@extern(\"C\", name: \"f\") unsafe func "
          "b()"}) {
        auto c = compile_for_host({{"boundary.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
}
TEST_CASE("Void array elements are diagnosed before ownership lowering",
          "[robustness][diagnostics]") {
    for (bool checking : {true, false}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto c = compile_for_host({{"void-array.yugo", "func main() { let values = [print(67)] }"}},
                                  options);
        REQUIRE_FALSE(c->ok());
        REQUIRE(c->diagnostics.all().size() == 1);
        CHECK(c->diagnostics.all()[0].code == "E0203");
        CHECK(c->sources.text(c->diagnostics.all()[0].span) == "print(67)");
    }
}
TEST_CASE("postfix lookahead cannot bypass expression nesting limits",
          "[robustness][diagnostics]") {
    std::string source = "func main() { print(unknown";
    for (size_t i = 0; i < 60000; ++i) {
        source += ".a";
    }
    source += ") }";
    auto c = compile_for_host({{"postfix.yugo", source}});
    REQUIRE_FALSE(c->ok());
    REQUIRE(!c->diagnostics.all().empty());
    CHECK(c->diagnostics.all()[0].code == "E0204");
    CHECK(c->diagnostics.all()[0].message.find("nesting") != std::string::npos);
    // The driver has a different stack footprint from the embedding harness.
    TempDirectory bursa;
    auto ankara = bursa.path() / "ankara.yugo";
    std::string izmir;
    REQUIRE(write_file(ankara, source, izmir));
    auto edirne = run_process({YUGO_TEST_COMPILER, "--check", "--diagnostics=json",
                               "--validation-cache=off", ankara.string()},
                              60, 64 * 1024);
    INFO(edirne.err);
    REQUIRE(edirne.error.empty());
    REQUIRE_FALSE(edirne.timed_out);
    REQUIRE(edirne.signal == 0);
    REQUIRE(edirne.exit_code == 1);
    CHECK(edirne.err.find("\"code\":\"E0204\"") != std::string::npos);
    CHECK(edirne.err.find("nesting") != std::string::npos);
}
TEST_CASE("nested array repeats stay within the interpreter element budget", "[robustness]") {
    auto c = compile_for_host({{"repeat.yugo", R"(
func big() -> [[Int; 3000]; 3000] { return [[67; 3000]; 3000] }
static let g: Int = big()[1][1]
func main() { print(g) }
)"}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all().front().code == "E0843");
    auto runtime = compile_for_host({{"repeat.yugo", R"(
func main() {
    let a = [[67; 1000]; 900]
    print(a[1][1])
    let b = [[67; 3000]; 3000]
    print(b[1][1])
}
)"}});
    INFO(runtime->diagnostics.render_text(runtime->sources));
    REQUIRE(runtime->ok());
    auto result = mir::interpret(runtime->module);
    CHECK(result.output == "67\n");
    CHECK(result.error == "interpreter element budget exceeded");
}
TEST_CASE("large declaration counts, switches and instantiations check in linear time",
          "[robustness]") {
    auto repeat = [](size_t count, auto&& line) {
        std::string text;
        for (size_t i = 0; i < count; ++i) {
            text += line(i);
        }
        return text;
    };
    std::vector<std::pair<std::string, std::string>> programs{
        {"enum cases",
         "enum Vardar {\n" +
             repeat(150000, [](size_t i) { return "    case river_" + std::to_string(i) + "\n"; }) +
             "}\nfunc main() { let v = Vardar.river_0\n    _ = v }\n"},
        {"struct fields",
         "struct Prespa {\n" +
             repeat(150000,
                    [](size_t i) { return "    var lake_" + std::to_string(i) + ": Int\n"; }) +
             "}\nfunc main() {}\n"},
        {"functions", repeat(150000,
                             [](size_t i) {
                                 return "func ohrid_" + std::to_string(i) +
                                        "(_ x: Int) -> Int { return x }\n";
                             }) +
                          "func main() { print(ohrid_0(1)) }\n"},
        {"switch arms",
         "func f(_ x: Int) -> Int {\n    switch x {\n" +
             repeat(48000,
                    [](size_t i) { return "    case " + std::to_string(i) + ": return 1\n"; }) +
             "    default: return 0\n    }\n}\nfunc main() { print(f(3)) }\n"},
        {"generic instances",
         "struct Sanduk<T> { let v: T }\n"
         "func al<T: Copyable>(_ k: borrowing Sanduk<T>) -> T { return k.v }\n" +
             repeat(
                 12000,
                 [](size_t i) { return "struct S_" + std::to_string(i) + " { let x: Int }\n"; }) +
             "func main() {\n    var t = 0\n" +
             repeat(12000,
                    [](size_t i) {
                        return "    t += al(Sanduk(v: S_" + std::to_string(i) + "(x: 1))).x\n";
                    }) +
             "    print(t)\n}\n"},
    };
    for (const auto& [shape, source] : programs) {
        CAPTURE(shape);
        auto start = std::chrono::steady_clock::now();
        auto c = compile_for_host({{"scale.yugo", source}});
        auto seconds =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        INFO(c->diagnostics.render_text(c->sources).substr(0, 2000));
        CHECK(c->ok());
        CHECK(seconds < 20);
    }
}
