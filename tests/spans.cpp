#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static std::unique_ptr<Compilation> spans(std::string source, bool checking = true) {
    CompileOptions options;
    options.borrow_check = checking;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name != "core") {
            return {{}, "unexpected module"};
        }
        std::string error;
        auto text = read_file(std::filesystem::path(YUGO_TEST_STDLIB) / "core/span.yugo", error);
        return text ? ModuleLoadResult{{{"core/span.yugo", *text}}, {}}
                    : ModuleLoadResult{{}, error};
    };
    return compile_for_host({{"spans.yugo", std::move(source)}}, options);
}
static constexpr auto span_program = R"(
import core
func split(_ span: WriteSpan<Int>) -> (WriteSpan<Int>, WriteSpan<Int>) from span {
    return core.split_write<Int>(consume span, at: 2)
}
func reference(_ span: ReadSpan<Int>, _ index: Int) -> Ref<Int> from span { return borrow span[index] }
func main() -> Int {
    var values = [10, 20, 30, 7]
    let span = core.write_span<Int, 4>(&values)
    assert(span.count == 4)
    let halves = split(consume span)
    let (left, right) = consume halves
    let (empty, tail) = core.split_write<Int>(consume right, at: 0)
    assert(empty.count == 0)
    left[0] = 20
    tail[0] = 40
    let first = borrow left[0]
    tail[1] = 7
    assert(first.pointee == 20)
    let total = left[0] + tail[0] + tail[1]
    let read = core.read_only<Int>(consume left)
    let alias = read
    assert(reference(alias, 0).pointee == 20)
    values[0] = 67
    let final = core.read_span<Int, 4>(values)
    assert(final[0] == total)
    var zero: [Int; 0] = []
    let (a, b) = core.split_write<Int>(core.write_span<Int, 0>(&zero), at: 0)
    assert(a.count == 0)
    assert(b.count == 0)
    return total
}
)";
TEST_CASE("scoped spans split through source wrappers and end at their last dependent use",
          "[spans]") {
    for (bool checking : {true, false}) {
        auto c = spans(span_program, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            TempDirectory directory;
            auto object = directory.path() / "program.o";
            auto binary = directory.path() / "program";
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(emitted.success);
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            auto linked = run_process(
                {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
            INFO(linked.err);
            REQUIRE(linked.ok());
            auto run = run_process({binary.string()});
            INFO(run.err);
            CHECK(run.exit_code == 67);
        }
#endif
    }
}
TEST_CASE("span bounds and split indices trap independently of optimization", "[spans][native]") {
    for (auto body :
         {"return span[-1]", "let index: i8 = -1; return span[index]", "return span[2]",
          "let halves = core.split_write<Int>(consume span, at: 3); return halves.0.count",
          "let halves = core.split_write<Int>(consume span, at: -1); return halves.0.count"}) {
        std::string values = "1, 2";
        unsigned count = 2;
        if (std::string_view(body).find("i8") != std::string_view::npos) {
            count = 300;
            for (unsigned i = 2; i < count; ++i) {
                values += ", 0";
            }
        }
        auto c = spans("import core\nfunc main() -> Int { var values = [" + values +
                       "]; let span = "
                       "core.write_span<Int, " +
                       std::to_string(count) + ">(&values); " + std::string(body) + " }");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK_FALSE(result.ok());
        CHECK(result.error.find("out of bounds") != std::string::npos);
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            TempDirectory directory;
            auto object = directory.path() / "program.o";
            auto binary = directory.path() / "program";
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            REQUIRE(emitted.success);
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            auto linked = run_process(
                {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
            REQUIRE(linked.ok());
            auto run = run_process({binary.string()});
            CHECK(run.exit_code == 101);
            CHECK(run.err.find(result.error) != std::string::npos);
        }
#endif
    }
}
TEST_CASE("span diagnostics reject escaping views aliasing and implicit exclusive copies",
          "[spans][diagnostics]") {
    for (auto body : {"let alias = span; return alias.count",
                      "let halves = core.split_write<Int>(consume span, at: 1); return span.count",
                      "let view = borrow span[0]; span[0] = 7; return view.pointee",
                      "let halves = core.split_write<Int>(consume span, at: 1); let view = borrow "
                      "halves.0[0]; halves.0[0] = 7; return view.pointee",
                      "let view = core.read_span<Int, 2>(values); span[0] = 7; return view[0]",
                      "let halves = core.split_write<Int>(consume span, at: 1); values[1] = 7; "
                      "return halves.1[0]",
                      "let view = core.read_only<Int>(consume span); view[0] = 7; return view[0]",
                      "let pair = (consume span, 1); let (only,) = consume pair; return 67"}) {
        auto c = spans("import core\nfunc main() -> Int { var values = [1, 2]; let span = "
                       "core.write_span<Int, 2>(&values); " +
                       std::string(body) + " }");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
    for (auto source :
         {"struct Bad { let stored: ReadSpan<Int> }", "func bad(_ v: [KutuReadGuard<Int>; 2]) {}",
          "func bad(_ v: Shared<WriteSpan<Int>>) {}",
          "import core\nfunc bad(_ input: borrowing [Int; 2]) -> ReadSpan<Int> from input { let "
          "local = [1, 2]; return core.read_span<Int, 2>(local) }",
          "import core\nfunc bad<T: Copyable, const N: Int>(_ input: borrowing [T; N]) -> "
          "ReadSpan<T> from "
          "input { let local = input; return core.read_span<T, N>(local) }"}) {
        auto c = spans(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
}
TEST_CASE("whole tuple destructuring transfers resources and cleans up in reverse order",
          "[spans][ownership]") {
    auto c = spans(R"(
struct Resource { let id: Int; deinit { print(self.id) } }
func main() -> Int {
    let pair = (Resource(id: 60), Resource(id: 7))
    let (first, second) = consume pair
    return first.id + second.id
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK(result.result == 67);
    CHECK(result.output == "7\n60\n");
}
TEST_CASE("simultaneous exclusive result regions must be disjoint in the defining body",
          "[spans][borrowing]") {
    auto c = spans(R"(
func bad(_ values: inout [Int; 2]) -> (MutRef<Int>, MutRef<Int>) from values {
    return (inout values[0], inout values[0])
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0211");
}
TEST_CASE("MIR cannot turn a shared array borrow into a writable span", "[spans][mir]") {
    auto c = spans("import builtin\nfunc main() -> Int { let values = [67]; let view = "
                   "builtin.read_span<Int, 1>(values); return view[0] }");
    REQUIRE(c->ok());
    auto writable = c->module.types.span(mir::builtin(mir::Builtin::I64), true);
    auto& main = c->module.functions[c->module.main.value];
    bool changed = false;
    for (auto& block : main.blocks) {
        for (auto& instruction : block.instructions) {
            if (instruction.op == mir::Op::SpanFromArray) {
                main.locals[instruction.result.value].type = writable;
                changed = true;
            }
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    CHECK(diagnostics.all()[0].message.find("exclusive input") != std::string::npos);
}
