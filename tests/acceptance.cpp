#include "collection_support.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static CompileOptions workload_options(Profile profile, bool checking = true) {
    CompileOptions options;
    options.profile = profile;
    options.borrow_check = checking;
    options.load_module = collection_test::library;
    return options;
}
static void execute_workload(Compilation& c, bool oracle, std::string_view output) {
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(c.ok());
    if (oracle) {
        auto result = mir::interpret(c.module, {}, 20000000);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 0);
        CHECK(result.output == output);
    }
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "program.o", binary = directory.path() / "program";
        auto emitted =
            emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::Object, optimization, true});
        INFO(c.diagnostics.render_text(c.sources));
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked =
            run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto result = run_process({binary.string()});
        INFO(result.err);
        CHECK(result.exit_code == 0);
        CHECK(result.out == output);
    }
#endif
}
TEST_CASE("parser arena and numerical workloads run in both arithmetic profiles", "[acceptance]") {
    for (auto file : {"parser.yugo", "numerical.yugo", "matrix.yugo", "concurrency.yugo"}) {
        std::string error;
        auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" / file;
        auto source = read_file(path, error);
        REQUIRE(source);
        for (auto profile : {Profile::Debug, Profile::Release}) {
            bool oracle = std::string_view(file) != "concurrency.yugo";
            auto c = compile_for_host({{path.string(), *source}}, workload_options(profile));
            execute_workload(*c, oracle, oracle ? "67\n" : "2000\n");
        }
    }
}
TEST_CASE("explicit arithmetic retains its contracts across profiles and widths",
          "[acceptance][numeric]") {
    std::string source = R"(
import core
func check(_ a: Int, _ b: Int) {
    let first = i8(a)
    let second = i8(b)
    let addition = a + b
    let subtraction = a - b
    let multiplication = a * b
    switch core.checked_add(first, second) {
    case .none: assert(addition < -128 || addition > 127)
    case .some(let value): assert(Int(value) == addition)
    }
    switch core.checked_subtract(first, second) {
    case .none: assert(subtraction < -128 || subtraction > 127)
    case .some(let value): assert(Int(value) == subtraction)
    }
    switch core.checked_multiply(first, second) {
    case .none: assert(multiplication < -128 || multiplication > 127)
    case .some(let value): assert(Int(value) == multiplication)
    }
    assert(Int(core.saturating_add(first, second)) == core.clamp(addition, lower: -128, upper: 127))
    assert(Int(core.saturating_subtract(first, second)) == core.clamp(subtraction, lower: -128, upper: 127))
    assert(Int(core.saturating_multiply(first, second)) == core.clamp(multiplication, lower: -128, upper: 127))
}

func main() {
    let edges = [-128, -127, -67, -1, 0, 1, 7, 126, 127]
    for a in 0..<9 { for b in 0..<9 { check(edges[a], edges[b]) } }
)";
    for (auto [suffix, ty, maximum, minimum] :
         std::vector<std::tuple<std::string, std::string, std::string, std::string>>{
             {"I8", "i8", "127", "-128"},
             {"I16", "i16", "32767", "-32768"},
             {"I32", "i32", "2147483647", "-2147483648"},
             {"Int", "Int", "9223372036854775807", "-9223372036854775808"},
             {"U8", "u8", "255", "0"},
             {"U16", "u16", "65535", "0"},
             {"U32", "u32", "4294967295", "0"},
             {"UInt", "UInt", "18446744073709551615", "0"}}) {
        auto block = "{ let maximum: " + ty + " = " + maximum + "; let minimum: " + ty + " = " +
                     minimum + "\n";
        block += "switch core.checked_add(maximum, 1) { case .none: assert(true); case .some(let "
                 "bad): assert(false) }\n";
        block += "switch core.checked_subtract(minimum, 1) { case .none: assert(true); case "
                 ".some(let bad): assert(false) }\n";
        block += "switch core.checked_multiply(maximum, 2) { case .none: assert(true); case "
                 ".some(let bad): assert(false) }\n";
        block += "assert(core.saturating_add(maximum, 1) == maximum)\n";
        block += "assert(core.saturating_subtract(minimum, 1) == minimum)\n";
        block += "assert(core.saturating_multiply(maximum, 2) == maximum)\n";
        if (minimum != "0") {
            block += "assert(core.saturating_multiply(minimum, -1) == maximum)\n";
            block += "assert(core.saturating_negate(minimum) == maximum)\n";
            block += "switch core.checked_negate(minimum) { case .none: assert(true); case "
                     ".some(let bad): assert(false) }\n";
        }
        source += block + "}\n";
    }
    source += "}\n";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        auto c = compile_for_host({{"arithmetic.yugo", source}}, workload_options(profile));
        execute_workload(*c, true, "");
    }
}
TEST_CASE("MIR rejects invalid guard acquisition and unsafe thread callbacks",
          "[mir][guards][threads]") {
    {
        auto c = compile_for_host({{"bad-guard.yugo", R"(
import builtin
func main() { let a = builtin.system_allocator()
    switch builtin.try_kutu<Int>(67, a) {
    case .err(let original): return
    case .ok(let owner): let held = builtin.try_read_kutu<Int>(owner)
    }
}
)"}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        bool changed = false;
        for (auto& function : c->module.functions) {
            for (auto& block : function.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::GuardAcquire) {
                        in.checked = true;
                        changed = true;
                    }
                }
            }
        }
        REQUIRE(changed);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        CHECK(diagnostics.all()[0].message.find("blocking mode") != std::string::npos);
    }
    {
        auto c = compile_for_host({{"bad-thread.yugo", R"(
import builtin
func worker(_ value: Int) -> Int { return value }
func main() { let thread = builtin.thread_spawn<Int, Int>(worker, 67) }
)"}});
        REQUIRE(c->ok());
        bool changed = false;
        for (auto& function : c->module.functions) {
            for (auto& block : function.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::FunctionAddress) {
                        c->module.functions[in.callee.value].unsafe = true;
                        auto type = function.locals[in.result.value].type;
                        std::get<mir::FunctionType>(c->module.types[type].data).unsafe = true;
                        changed = true;
                    }
                }
            }
        }
        REQUIRE(changed);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        CHECK(diagnostics.all()[0].message.find("must be safe") != std::string::npos);
    }
}
TEST_CASE("entry validation preserves i32 return support", "[hardening][native]") {
    auto c = compile_for_host({{"entry.yugo", "func main() -> i32 { print(67); return 0 }"}});
    execute_workload(*c, true, "67\n");
    c = compile_for_host({{"external-entry.yugo",
                           "@extern(\"C\", name: \"foreign_entry\") unsafe func main() -> i32"}});
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(c->ok());
}
TEST_CASE("generated ownership paths agree with the oracle at O0 and O2",
          "[hardening][ownership][native]") {
    std::string source = R"(
struct R { let n: Int; deinit { print(self.n) } }
func choose<T>(_ value: T, _ fail: Bool) -> Result<T, Int> {
    if fail { return .err(67) }
    return .ok(consume value)
}
)";
    std::string main = "func main() {\n", expected;
    for (int sample = 0; sample < 12; ++sample) {
        const int base = sample * 100;
        const bool fail = sample % 2 == 0;
        const int stop = 1 + sample % 3;
        const auto id = std::to_string(sample);
        source += "func exercise" + id + "() -> Result<R, Int> {\n";
        source += "let before = R(n: " + std::to_string(base + 1) + ")\n";
        source += "var original = R(n: " + std::to_string(base + 2) + ")\n";
        source += "let selected = choose<R>(consume original, " +
                  std::string(fail ? "true" : "false") + ")?\n";
        source += "original = R(n: " + std::to_string(base + 3) + ")\n";
        source += "for i in 0..<4 { let local = R(n: " + std::to_string(base + 10) +
                  " + i); "
                  "if i == " +
                  std::to_string(stop) + " { break }; if i == 0 { continue } }\n";
        source += "return .ok(consume selected)\n}\n";
        main += "switch exercise" + id +
                "() { case .ok(let r): print(r.n + 50); case .err(let e): print(e) }\n";
        if (fail) {
            expected += std::to_string(base + 2) + "\n" + std::to_string(base + 1) + "\n67\n";
        } else {
            for (int i = 0; i <= stop; ++i) {
                expected += std::to_string(base + 10 + i) + "\n";
            }
            expected += std::to_string(base + 3) + "\n" + std::to_string(base + 1) + "\n" +
                        std::to_string(base + 52) + "\n" + std::to_string(base + 2) + "\n";
        }
    }
    source += main + "}\n";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {true, false}) {
            auto c = compile_for_host({{"ownership-paths.yugo", source}},
                                      workload_options(profile, checking));
            execute_workload(*c, true, expected);
        }
    }
}
