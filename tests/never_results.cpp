#include "collection_support.h"
#include "concurrency_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
const std::string prelude = R"(
import core
func belgrade_stop() -> Never { core.panic("Belgrade stopped") }
)";
void traps(const std::string& source, std::string_view message, std::string_view output = "") {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = collection_test::compile_source(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module, {}, 20000000);
            CHECK_FALSE(result.ok());
            CHECK(result.error.find(message) != std::string::npos);
            CHECK(result.output == output);
#ifdef YUGO_HAS_LLVM
            for (auto optimization : {0u, 2u}) {
                auto run = concurrency_test::native(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == 101);
                CHECK(run.err.find(message) != std::string::npos);
                CHECK(run.out == output);
            }
#endif
        }
    }
}
void rejects(const std::string& source, std::string_view code) {
    for (bool checking : {true, false}) {
        auto c = collection_test::compile_source(source, checking);
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        bool found = false;
        for (const auto& diagnostic : c->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
            if (diagnostic.severity == Severity::Error && diagnostic.code == code) {
                CHECK(diagnostic.span.file.value != 0);
                found = true;
            }
        }
        CHECK(found);
        CHECK(c->diagnostics.render_json(c->sources).find(code) != std::string::npos);
    }
}
}

TEST_CASE("Never branches preserve values and conditional evaluation", "[never][native]") {
    collection_test::execute(prelude + R"(
func sarajevo(_ izmir: Bool) -> Int {
    let mostar = if izmir { 60 } else { belgrade_stop() }
    let nis = switch mostar { case 60: 7 default: belgrade_stop() }
    let kotor: Int? = .some(mostar + nis)
    assert((false && belgrade_stop()) == false)
    assert(true || belgrade_stop())
    return kotor ?? belgrade_stop()
}
func main() -> Int { return sarajevo(true) }
)");
}

TEST_CASE("Never calls stop eager operands without pending cleanup", "[never][native]") {
    traps(prelude + R"(
struct Kapija { let nis: Int; deinit { print(self.nis) } }
func skopje() -> Int { print(99); return 67 }
func istanbul(_ kapija: Kapija, _ nis: Int, _ mostar: Int) -> Int { return nis + mostar }
func main() -> Int {
    defer { print(98) }
    let kapija = Kapija(nis: 97)
    print(67)
    return istanbul(Kapija(nis: 96), belgrade_stop(), skopje())
}
)",
          "Belgrade stopped", "67\n");
}

TEST_CASE("Never propagates through nested eager and conditional contexts", "[never][native]") {
    const std::vector<std::string> bodies = {
        "let nis: Int = if true { belgrade_stop() } else { belgrade_stop() }; return nis",
        "let nis: Int? = .none; return nis ?? belgrade_stop()",
        "return switch false { case true: belgrade_stop() case false: belgrade_stop() }",
        "if belgrade_stop(), true { return 67 }; return 0",
        "while belgrade_stop() {}; return 0",
        "let nis: (Int, Int) = (67, belgrade_stop()); return nis.0",
        "var nis = [67]; nis[belgrade_stop()] = 0; return nis[0]",
        "return sarajevo(belgrade_stop())",
    };
    for (const auto& body : bodies) {
        INFO(body);
        traps(prelude +
                  "func sarajevo(_ nis: borrowing Int) -> Int { return nis }\n"
                  "func main() -> Int { " +
                  body + " }",
              "Belgrade stopped");
    }
}

TEST_CASE("Never calls work through thin and erased callable signatures", "[never][closures]") {
    const std::vector<std::string> invocations = {
        "let nis: () -> Never = belgrade_stop; return nis()",
        "let nis = { [] () -> Never in belgrade_stop() }; return nis()",
        "let nis: () -> Never = { [] in belgrade_stop() }; return nis()",
        "let nis = { [] () -> Never in belgrade_stop() }; "
        "let mostar = Ref<any Call<() -> Never>>(borrow nis); return mostar.pointee()",
    };
    for (const auto& invocation : invocations) {
        INFO(invocation);
        traps(prelude + "func main() -> Int { " + invocation + " }", "Belgrade stopped");
    }
}

TEST_CASE("Never methods satisfy explicit protocol results", "[never][protocols]") {
    traps(prelude + R"(
protocol Kapija { func stop() -> Never }
struct Mostar: Kapija { func stop() -> Never { belgrade_stop() } }
func sarajevo<T: Kapija>(_ nis: borrowing T) -> Int { return nis.stop() }
func main() -> Int {
    let mostar = Mostar()
    let nis = Ref<any Kapija>(borrow mostar)
    if false { return sarajevo(mostar) }
    return nis.pointee.stop()
}
)",
          "Belgrade stopped");
}

TEST_CASE("panic_bytes preserves UTF8 and embedded NUL bytes", "[never][native]") {
    traps(R"(
import core
func main() {
    let edirne = [b'I', b'\0', b'\xC4', b'\x9F', b'!']
    core.panic_bytes(core.read_span(edirne))
}
)",
          std::string("I\0\xC4\x9F!", 5));
}

TEST_CASE("completion analysis stays bounded on fluent calls", "[never]") {
    std::string source = R"(
struct Mostar {
    let broj: Int
    func next() -> Self { return self }
}
func main() -> Int { return Mostar(broj: 67))";
    for (unsigned i = 0; i < 67; ++i) {
        source += ".next()";
    }
    source += ".broj }";
    collection_test::execute(source);
}

TEST_CASE("Never bodies allow terminating returns and literal endless loops", "[never]") {
    collection_test::execute(prelude + R"(
func ohrid() -> Never { return belgrade_stop() }
func mostar<T>(_ nis: T) -> Never { while true { while true { break } } }
func skopje() -> Never { outer: while true { while true { continue outer } } }
func sarajevo(_ nis: Bool) -> Never {
    if nis { ohrid() } else { while true {} }
}
func main() -> Int {
    if false { mostar(67); skopje(); sarajevo(true) }
    return 67
}
)");
    for (const auto& body : {"", "return", "return 67", "while false {}", "while true { break }",
                             "outer: while true { while true { break outer } }"}) {
        rejects("func belgrade() -> Never { " + std::string(body) + " }",
                std::string(body).starts_with("return") ? "E0203" : "E0208");
    }
    rejects("func belgrade<T>(_ nis: T) -> Never {}", "E0208");
    rejects("protocol Kapija { func stop() -> Never {} }", "E0208");
}

TEST_CASE("Never is restricted to results and callable signatures match exactly", "[never]") {
    for (const auto& source :
         {"func belgrade(_ nis: Never) {}", "func belgrade(_ nis: borrowing Never) {}",
          "struct Kapija { let nis: Never }", "enum Kapija { case nis(Never) }",
          "func belgrade(_ nis: Optional<Never>) {}", "func belgrade(_ nis: Result<Int, Never>) {}",
          "func belgrade(_ nis: Ref<Never>) {}",
          "import builtin\nfunc main() { let nis = builtin.trap(\"Belgrade\") }",
          "import builtin\nfunc main() { let nis: Never = builtin.trap(\"Belgrade\") }",
          "import builtin\nfunc belgrade() -> Never { builtin.trap(\"Belgrade\") }\n"
          "func main() { let nis: () -> Int = belgrade }"}) {
        rejects(source, "E0203");
    }
    rejects("func belgrade(_ nis: (Never) -> Int) {}", "E0260");
    rejects("struct Kapija<T: ?Sized> {}\nfunc belgrade(_ nis: Kapija<Never>) {}", "E0250");
}

TEST_CASE("Never retains entrypoint and nonordinary signature restrictions", "[never]") {
    rejects("func main() -> Never { while true {} }", "E0213");
    for (const auto& source : {"const func belgrade() -> Never { while true {} }",
                               "import core\nasync func belgrade() -> Never { while true {} }",
                               "import core\nfunc belgrade() -> yields Never { while true {} }",
                               "@kernel func belgrade() -> Never { while true {} }"}) {
        rejects(source, "E0203");
    }
    rejects(prelude + "func main() { let nis = { [mostar = belgrade_stop()] in 67 } }", "E0261");
}

TEST_CASE("C-linked functions may not return", "[never][ffi]") {
    const std::string source =
        R"(@extern("C", name: "exit") unsafe func c_exit(_ code: i32) -> Never
@export("C", name: "ohrid_stop")
func ohrid_stop(_ code: i32) -> Never {
    unsafe { c_exit(code) }
}
func main() -> Int {
    ohrid_stop(67)
}
)";
    auto c = collection_test::compile_source(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
    }
    auto ir = concurrency_test::llvm_ir(*c, 0);
    CHECK(ir.find("declare void @exit(i32") != std::string::npos);
    CHECK(ir.find("define void @ohrid_stop(i32") != std::string::npos);
    CHECK(ir.find("noreturn") != std::string::npos);
#endif
    rejects("@export(\"C\", name: \"ohrid_stop\") func ohrid_stop() -> Never { return }", "E0203");
    auto environment = collection_test::compile_source(
        "@extern(\"C\", name: \"exit\") unsafe func c_exit(_ code: i32) -> Never\n"
        "@export(\"C\", name: \"yugo_env_kotor\") func kotor(_ code: i32) -> Never {\n"
        "    unsafe { c_exit(code) }\n}\n");
    INFO(environment->diagnostics.render_text(environment->sources));
    CHECK(environment->ok());
    rejects("@export(\"C\", name: \"yugo_kotor\") func kotor() -> Int { return 67 }", "E0212");
}

TEST_CASE("Never expressions do not infer generic payload types or closure results", "[never]") {
    collection_test::execute(prelude + R"(
func sarajevo<T>(_ nis: T, _ mostar: T) -> T { return consume mostar }
func main() -> Int {
    let edirne = { [] in belgrade_stop() }
    let mostar: () -> () = { [] in belgrade_stop() }
    if false { let nis: Int = sarajevo(belgrade_stop(), 67) }
    let beograd: Int? = .some(60)
    let bursa = core.flat_map(beograd) { [] broj in
        if broj == 0 { return belgrade_stop() }
        return .some(broj + 7)
    }
    assert(bursa == .some(67))
    return 67
}
)");
    rejects(prelude + "func sarajevo<T>(_ nis: T) {}\n"
                      "func main() { sarajevo(belgrade_stop()) }",
            "E0250");
    rejects(prelude + "func main() { let nis: Int? = .some(67); "
                      "let mostar = core.flat_map(nis) { [] broj in belgrade_stop() } }",
            "E0269");
}

TEST_CASE("MIR enforces resultless terminating calls and no Never return", "[never][mir]") {
    auto c = collection_test::compile_source(prelude + "func main() { belgrade_stop() }");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto rejected = [&](mir::Module module) {
        Diagnostics diagnostics;
        REQUIRE_FALSE(mir::verify(module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
    };
    SECTION("call cannot fall through") {
        auto module = c->module;
        auto& block = module.functions[module.main.value].blocks[1];
        block.terminator = {mir::TermKind::Return, {}, {}, {}, {}};
        rejected(std::move(module));
    }
    SECTION("call cannot produce a local") {
        auto module = c->module;
        auto& function = module.functions[module.main.value];
        function.locals.push_back({"nis", mir::builtin(mir::Builtin::I64), {}});
        function.blocks[1].instructions.back().result =
            mir::LocalId{static_cast<uint32_t>(function.locals.size() - 1)};
        rejected(std::move(module));
    }
    SECTION("Never function cannot return") {
        auto module = c->module;
        for (auto& function : module.functions) {
            if (function.result == mir::builtin(mir::Builtin::Never) &&
                function.blocks.size() > 1) {
                function.blocks[1].instructions.clear();
                function.blocks[1].terminator = {mir::TermKind::Return, {}, {}, {}, {}};
                break;
            }
        }
        rejected(std::move(module));
    }
    SECTION("Never storage is invalid") {
        auto module = c->module;
        module.types.pointer(mir::builtin(mir::Builtin::Never), false, true);
        rejected(std::move(module));
    }
}

TEST_CASE("MIR requires indirect and dynamic Never calls to terminate", "[never][mir]") {
    for (const auto& body :
         {"let nis: () -> Never = belgrade_stop; nis()",
          "let nis = { [] () -> Never in belgrade_stop() }; "
          "let mostar = Ref<any Call<() -> Never>>(borrow nis); mostar.pointee()"}) {
        auto c = collection_test::compile_source(prelude + "func main() { " + body + " }");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        bool changed = false;
        for (auto& function : c->module.functions) {
            for (auto& block : function.blocks) {
                if (!block.instructions.empty() &&
                    (block.instructions.back().op == mir::Op::IndirectCall ||
                     block.instructions.back().op == mir::Op::DynamicCall)) {
                    block.terminator.kind = mir::TermKind::Return;
                    changed = true;
                }
            }
        }
        REQUIRE(changed);
        Diagnostics diagnostics;
        REQUIRE_FALSE(mir::verify(c->module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].message.find("terminating") != std::string::npos);
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("LLVM marks Never definitions and calls noreturn without making loops cold",
          "[never][codegen]") {
    auto c = collection_test::compile_source(R"(
func belgrade() -> Never { while true {} }
func sarajevo(_ nis: () -> Never) -> Never { nis() }
func main() -> Int { if false { sarajevo(belgrade) }; return 67 }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 0);
    CHECK(ir.find("noreturn") != std::string::npos);
    bool checked = false;
    for (const auto& function : c->module.functions) {
        if (function.name != "belgrade" && !function.name.ends_with(".belgrade")) {
            continue;
        }
        checked = true;
        auto definition = ir.find("@" + function.symbol + "(");
        REQUIRE(definition != std::string::npos);
        auto attribute = ir.find('#', definition);
        REQUIRE(attribute != std::string::npos);
        auto end = ir.find_first_not_of("0123456789", attribute + 1);
        auto group = ir.find("attributes " + ir.substr(attribute, end - attribute) + " =");
        REQUIRE(group != std::string::npos);
        auto attributes = ir.substr(group, ir.find('\n', group) - group);
        CHECK(attributes.find("noreturn") != std::string::npos);
        CHECK(attributes.find("cold") == std::string::npos);
    }
    CHECK(checked);
    CHECK(ir.find("call void %") != std::string::npos);
}
#endif
