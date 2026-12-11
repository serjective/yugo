#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> sarajevo_compile(std::string balkan_source,
                                              CompileOptions balkan_options = {}) {
    balkan_options.load_module = [](std::string_view balkan_name) -> ModuleLoadResult {
        if (balkan_name != "core") {
            return {{}, "unexpected module"};
        }
        return collection_test::library(balkan_name);
    };
    return compile_for_host({{"sarajevo-repeat.yugo", std::move(balkan_source)}}, balkan_options);
}
void izmir_execute(Compilation& balkan_compilation, std::string_view balkan_output = "") {
    INFO(balkan_compilation.diagnostics.render_text(balkan_compilation.sources));
    REQUIRE(balkan_compilation.ok());
    auto sarajevo = mir::interpret(balkan_compilation.module);
    INFO(sarajevo.error);
    REQUIRE(sarajevo.ok());
    CHECK(sarajevo.result == 67);
    CHECK(sarajevo.output == balkan_output);
#ifdef YUGO_HAS_LLVM
    for (unsigned balkan_optimization : {0u, 2u}) {
        TempDirectory edirne;
        auto ankara_object = edirne.path() / "ankara.o";
        auto ankara_binary = edirne.path() / "ankara";
        auto ankara_emitted = emit_llvm(balkan_compilation.module, balkan_compilation.sources,
                                        balkan_compilation.diagnostics,
                                        {OutputKind::Object, balkan_optimization, true});
        INFO(balkan_compilation.diagnostics.render_text(balkan_compilation.sources));
        REQUIRE(ankara_emitted.success);
        std::string ankara_error;
        REQUIRE(write_file(ankara_object, ankara_emitted.bytes, ankara_error));
        auto ankara_linked = run_process({"/usr/bin/cc", ankara_object.string(), YUGO_TEST_RUNTIME,
                                          "-o", ankara_binary.string()});
        INFO(ankara_linked.err);
        REQUIRE(ankara_linked.ok());
        auto ankara_run = run_process({ankara_binary.string()});
        INFO(ankara_run.err);
        CHECK(ankara_run.exit_code == 67);
        CHECK(ankara_run.out == balkan_output);
    }
#endif
}
}

TEST_CASE("a fixed array binding infers the outer length and keeps its element type",
          "[array-inference][frontend][native]") {
    for (auto balkan_profile : {Profile::Debug, Profile::Release}) {
        CompileOptions balkan_options;
        balkan_options.profile = balkan_profile;
        auto sarajevo = sarajevo_compile(R"(
let sarajevo_rows: [[u8; 9];] = [
    [255, 254, 253, 238, 14, 3, 2, 1, 0],
    [255, 254, 252, 218, 35, 3, 2, 1, 0],
    [255, 254, 250, 208, 59, 4, 2, 1, 0],
    [255, 254, 246, 194, 71, 10, 2, 1, 0],
    [255, 252, 236, 183, 82, 8, 2, 1, 0],
    [255, 252, 235, 180, 90, 17, 2, 1, 0],
    [255, 248, 224, 171, 97, 30, 4, 1, 0],
    [255, 254, 236, 173, 95, 37, 7, 1, 0],
]
const edirne: [u8;] = [60, 7]
struct Bursa { const kapi: [u8;] = [67] }
static let skopje: [u8;] = [255; 2]
func izmir(_ ankara: [[u8; 9]; 8]) -> Int {
    return Int(ankara[6][4]) - Int(ankara[6][5])
}
func kotor<const N: Int>() -> [u8; N] {
    const mostar: [u8;] = [67; N]
    return mostar
}
func main() -> Int {
    const plovdiv: [u8;] = [edirne[0], edirne[1]]
    var ankara: [u8;] = [plovdiv[0], skopje[1]]
    ankara[1] = plovdiv[1]
    let ohrid: [u8;] = []
    let sofia: [u8; 0] = ohrid
    drop(sofia)
    assert(ankara[0] + ankara[1] == Bursa.kapi[0])
    assert(kotor<3>()[2] == 67)
    return izmir(sarajevo_rows)
}
)",
                                         balkan_options);
        izmir_execute(*sarajevo);
    }
}

TEST_CASE("inferred fixed array lengths diagnose unsupported contexts and invalid elements",
          "[array-inference][diagnostics]") {
    struct BalkanCase {
        const char* balkan_source;
        const char* balkan_code;
        const char* balkan_span;
    };
    for (auto sarajevo : {
             BalkanCase{"func main() { let izmir: [u8;] }", "E0215", ";"},
             BalkanCase{"static var izmir: [u8;] = zeroed", "E0215", ";"},
             BalkanCase{"@extern(\"C\") let izmir: [u8;]", "E0215", ";"},
             BalkanCase{"func edirne(_ izmir: [u8;]) {}", "E0215", ";"},
             BalkanCase{"typealias Bursa = [u8;]", "E0215", ";"},
             BalkanCase{"let izmir: [[u8;]; 1] = [[67]]", "E0215", ";"},
             BalkanCase{"let izmir: [[u8; 2];] = [[67, 7], [60]]", "E0203", "[60]"},
             BalkanCase{"const izmir: [u8;] = [256]", "E0204", "256"},
             BalkanCase{"func main() { let izmir: [u8;] = [67; -1] }", "E0215", "-1"},
             BalkanCase{"func main() { let edirne = [67]; let izmir: [Int;] = edirne }", "E0215",
                        ";"},
             BalkanCase{"const _: Int = 2\nlet izmir: [u8; _] = [67]", "E0203", "[67]"},
         }) {
        auto izmir = sarajevo_compile(sarajevo.balkan_source);
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE_FALSE(izmir->ok());
        REQUIRE(izmir->diagnostics.error_count() == 1);
        const auto& ankara = izmir->diagnostics.all().front();
        CHECK(ankara.code == sarajevo.balkan_code);
        CHECK(izmir->sources.text(ankara.span) == sarajevo.balkan_span);
        CHECK(izmir->diagnostics.render_json(izmir->sources).find(sarajevo.balkan_code) !=
              std::string::npos);
    }
}

TEST_CASE("fixed array repetition evaluates once and supports symbolic sizes",
          "[array-repeat][frontend][generics][native]") {
    for (auto balkan_profile : {Profile::Debug, Profile::Release}) {
        for (bool balkan_checking : {true, false}) {
            CompileOptions balkan_options;
            balkan_options.profile = balkan_profile;
            balkan_options.borrow_check = balkan_checking;
            auto sarajevo = sarajevo_compile(R"(
func edirne_next(_ belgrade: inout Int) -> Int { belgrade += 1; return 67 }
func sarajevo_fill<T: Copyable, const N: Int>(_ balkan_value: T) -> [T; N] {
    return [balkan_value; N]
}
func mostar_count<T: Copyable, const N: Int>(_ balkan_array: [T; N]) -> Int {
    return N
}
func skopje_count<const N: Int>() -> Int { return mostar_count([67; N]) }
func bursa_maybe(_ balkan_success: Bool) -> Optional<Int> {
    if balkan_success { return .some(67) }
    return .none
}
func izmir_empty(_ balkan_success: Bool) -> Optional<[Int; 0]> {
    return .some([bursa_maybe(balkan_success)?; 0])
}
func main() -> Int {
    var belgrade = 0
    var sarajevo = [edirne_next(&belgrade); 3]
    assert(belgrade == 1)
    assert(sarajevo[0] == 67 && sarajevo[2] == 67)
    sarajevo[1] = 7
    assert(sarajevo[0] == 67)
    let sofia: [Int; 0] = [edirne_next(&belgrade); 0]
    assert(belgrade == 2 && mostar_count(sofia) == 0)
    let ankara = sarajevo_fill<Int, 4>(67)
    assert(ankara[3] == 67)
    assert(skopje_count<7>() == 7)
    assert(mostar_count([i8(67); 7]) == 7)
    let izmir: [Optional<i8>; 2] = [.some(67); 2]
    switch izmir[1] { case .some(let balkan): assert(balkan == 67); case .none: assert(false) }
    let kosovo: [Optional<Int>; 0] = [nil; 0]
    switch izmir_empty(false) {
    case .none: assert(true)
    case .some(let bursa): assert(false)
    }
    switch izmir_empty(true) {
    case .none: assert(false)
    case .some(let bursa): assert(mostar_count(bursa) == 0)
    }
    let plovdiv: [[i8; 2]; 3] = [[7; 2]; 3]
    assert(plovdiv[2][1] == 7)
    let tirana = [
        67;
        1
    ]
    return tirana[0]
}
)",
                                             balkan_options);
            izmir_execute(*sarajevo);
        }
    }
}

TEST_CASE("fixed array repetition retains every ARC copy and cleans up zero seeds",
          "[array-repeat][ownership][native]") {
    for (bool balkan_checking : {true, false}) {
        CompileOptions balkan_options;
        balkan_options.borrow_check = balkan_checking;
        auto sarajevo = sarajevo_compile(R"(
import core
struct Istanbul { let balkan_value: Int; deinit { print(self.balkan_value) } }
func main() -> Int {
    let sofia = [core.shared<Istanbul>(Istanbul(balkan_value: 7)); 0]
    print(60)
    let ankara = core.shared<Istanbul>(Istanbul(balkan_value: 67))
    let edirne = core.downgrade<Istanbul>(ankara)
    let belgrade = [ankara; 3]
    let izmir: [Optional<Shared<Istanbul>>; 2] = [.some(ankara); 2]
    drop(ankara)
    assert(belgrade[2].pointee.balkan_value == 67)
    drop(belgrade)
    switch core.upgrade<Istanbul>(edirne) {
    case .none: assert(false)
    case .some(let bursa): assert(bursa.pointee.balkan_value == 67)
    }
    drop(izmir)
    switch core.upgrade<Istanbul>(edirne) {
    case .none: return 67
    case .some(let bursa): return 1
    }
}
)",
                                         balkan_options);
        izmir_execute(*sarajevo, "7\n60\n67\n");
    }
}

TEST_CASE("fixed array repetition preserves scoped dependencies without expanding loans",
          "[array-repeat][borrowing][native]") {
    auto sarajevo = sarajevo_compile(R"(
func edirne_refs(_ balkan: borrowing Int) -> [Ref<Int>; 3] from balkan {
    return [borrow balkan; 3]
}
func main() -> Int {
    var belgrade = 67
    let sarajevo = edirne_refs(belgrade)
    assert(sarajevo[2].pointee == 67)
    belgrade = 60
    let izmir = [borrow belgrade; 0]
    belgrade = 67
    drop(izmir)
    let ankara = [borrow belgrade; 4096]
    return ankara[4095].pointee
}
)");
    izmir_execute(*sarajevo);
    auto sofia = sarajevo_compile(R"(
func main() {
    var belgrade = 67
    let sarajevo = [borrow belgrade; 3]
    belgrade = 7
    print(sarajevo[2].pointee)
}
)");
    REQUIRE_FALSE(sofia->ok());
    CHECK(sofia->diagnostics.all().front().code == "E0211");
}

TEST_CASE("fixed array repetition diagnoses counts types and unused generic copies",
          "[array-repeat][diagnostics]") {
    struct BalkanCase {
        const char* balkan_source;
        const char* balkan_code;
    };
    for (auto sarajevo :
         {BalkanCase{"func main() { let izmir = [67; -1] }", "E0215"},
          BalkanCase{"func main() { let ankara = 3; let izmir = [67; ankara] }", "E0215"},
          BalkanCase{"func main() { let izmir = [67; 9223372036854775808] }", "E0215"},
          BalkanCase{"func main() { let izmir: [Int; 2] = [67; 3] }", "E0203"},
          BalkanCase{"func main() { let izmir: [i8; 3] = [128; 3] }", "E0204"},
          BalkanCase{"func main() { let izmir = [print(67); 3] }", "E0203"},
          BalkanCase{"noncopyable struct Istanbul {}\nfunc main() { let izmir = [Istanbul(); 0] }",
                     "E0220"},
          BalkanCase{"noncopyable struct Istanbul {}\nfunc main() { let izmir = [Istanbul(); 1] }",
                     "E0220"},
          BalkanCase{"func sarajevo<T>(_ izmir: borrowing T) -> [T; 0] { return [izmir; 0] }",
                     "E0220"},
          BalkanCase{"func main() { var izmir = 67; let ankara = [inout izmir; 2] }", "E0220"},
          BalkanCase{"func main() { let izmir = [67;] }", "E0101"},
          BalkanCase{"func main() { let izmir = [67; 3, 4] }", "E0101"}}) {
        auto izmir = sarajevo_compile(sarajevo.balkan_source);
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE_FALSE(izmir->ok());
        REQUIRE(!izmir->diagnostics.all().empty());
        CHECK(izmir->diagnostics.all().front().code == sarajevo.balkan_code);
        CHECK(!izmir->sources.text(izmir->diagnostics.all().front().span).empty());
        CHECK(izmir->diagnostics.render_json(izmir->sources).find(sarajevo.balkan_code) !=
              std::string::npos);
    }
}

TEST_CASE("fixed array repetition keeps compiler work compact and interpreter work bounded",
          "[array-repeat][mir]") {
    auto sarajevo = sarajevo_compile("func main() { let izmir = [67; 1000000] }");
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    const auto& belgrade = sarajevo->module.functions[sarajevo->module.main.value];
    CHECK(belgrade.locals.size() < 10);
    CHECK(belgrade.blocks[1].instructions.size() < 10);
    CHECK(mir::dump(sarajevo->module).find("array-repeat") != std::string::npos);
    auto izmir = sarajevo_compile("func main() { let ankara = [(); 1000001] }");
    REQUIRE(izmir->ok());
    CHECK(mir::interpret(izmir->module).error == "interpreter element budget exceeded");
}

TEST_CASE("MIR independently validates fixed array repetition", "[array-repeat][mir]") {
    for (unsigned balkan_case = 0; balkan_case < 4; ++balkan_case) {
        auto sarajevo = sarajevo_compile("func main() { let izmir = [67; 3] }");
        REQUIRE(sarajevo->ok());
        auto& belgrade = sarajevo->module.functions[sarajevo->module.main.value];
        for (auto& izmir : belgrade.blocks[1].instructions) {
            if (izmir.op != mir::Op::ArrayRepeat) {
                continue;
            }
            if (balkan_case == 0) {
                izmir.operands.clear();
            } else if (balkan_case == 1) {
                belgrade.locals[izmir.result.value].type = mir::builtin(mir::Builtin::I64);
            } else if (balkan_case == 2) {
                belgrade.locals[izmir.result.value].type =
                    sarajevo->module.types.array(mir::builtin(mir::Builtin::Bool), 3);
            } else {
                auto ankara = sarajevo->module.types.record("Istanbul");
                sarajevo->module.types.record(ankara).noncopyable = true;
                belgrade.locals[izmir.result.value].type = sarajevo->module.types.array(ankara, 3);
                belgrade.locals[izmir.operands[0].value].type = ankara;
                for (auto& bursa : belgrade.blocks[1].instructions) {
                    if (bursa.result == izmir.operands[0]) {
                        bursa.op = mir::Op::Construct;
                        bursa.integer = 0;
                    }
                }
            }
        }
        Diagnostics edirne;
        CHECK_FALSE(mir::verify(sarajevo->module, edirne));
        REQUIRE(!edirne.all().empty());
        CHECK(edirne.all().front().code == "E0901");
        if (balkan_case == 3) {
            CHECK(edirne.all().front().message.find("Copyable") != std::string::npos);
        }
    }
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification models repeated arrays without expanding each element",
          "[array-repeat][verification]") {
    for (bool balkan_correct : {true, false}) {
        auto sarajevo = sarajevo_compile(
            "@verify func main() -> Int ensures result == 67 { let izmir = [" +
            std::string(balkan_correct ? "67" : "7") + "; 4096]; return izmir[4095] }");
        INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
        REQUIRE(sarajevo->ok());
        VerificationOptions edirne;
        edirne.solver = YUGO_TEST_Z3;
        const auto& izmir = verify(*sarajevo, edirne);
        INFO(verification_json(izmir, sarajevo->sources));
        CHECK(izmir.ok() == balkan_correct);
        for (const auto& belgrade : izmir.functions) {
            CHECK(belgrade.status != VerificationStatus::ToolError);
            CHECK(belgrade.status != VerificationStatus::Unsupported);
        }
    }
}
#endif
