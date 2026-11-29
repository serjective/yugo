#include "collection_support.h"
#include "lsp_support.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, std::string triple = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"kotor.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"kotor.yugo", std::move(source)}}, options);
}
std::vector<const Diagnostic*> coded(const Compilation& c, std::string_view code) {
    std::vector<const Diagnostic*> result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            result.push_back(&d);
        }
    }
    return result;
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}

const std::string kotor_prelude = R"(import bare
func kotor_wait(_ n: Int) -> Int uses bare.Sleep { return n + 1 }
static let kotor_lock: bare.SpinLock<Int> = bare.spin_lock(0)
static let kotor_once: bare.SpinOnce = zeroed
static let kotor_cell: bare.SpinOnceCell<Int> = zeroed
)";
}

TEST_CASE("callbacks that must not sleep refuse code that may", "[context][diagnostics]") {
    struct Case {
        std::string statement, callee;
    };
    for (const auto& ohrid : {
             Case{"kotor_lock.with({ [] (value: inout Int) -> () in value += kotor_wait(1) })",
                  "kotor_lock.with"},
             Case{"_ = kotor_lock.try_with({ [] (value: inout Int) -> () in value += "
                  "kotor_wait(1) })",
                  "kotor_lock.try_with"},
             Case{"_ = kotor_once.call({ [] () -> () in _ = kotor_wait(1) })", "kotor_once.call"},
             Case{"_ = kotor_cell.get_or_init({ [] () -> Int in kotor_wait(1) })",
                  "kotor_cell.get_or_init"},
         }) {
        CAPTURE(ohrid.statement);
        auto c = built(kotor_prelude + "func kotor_worker() uses bare.Sleep {\n    " +
                       ohrid.statement + "\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto errors = coded(*c, "E0850");
        REQUIRE(errors.size() == 1);
        CHECK(c->diagnostics.error_count() == 1);
        CHECK(errors[0]->message == "this needs 'bare.Sleep', but '" + ohrid.callee +
                                        "' runs this callback where 'bare.Sleep' is not available");
        CHECK(c->sources.text(errors[0]->span) == "kotor_wait(1)");
        REQUIRE(errors[0]->labels.size() == 1);
        CHECK(errors[0]->labels[0].message == "the callback of '" + ohrid.callee + "'");
        CHECK(errors[0]->notes ==
              std::vector<std::string>{"'bare.Sleep' is a marker effect: it cannot be captured, "
                                       "and a callback that needs it declares 'uses bare.Sleep' in "
                                       "its type"});
    }
    auto typed = built(kotor_prelude + "func kotor_worker() uses bare.Sleep {\n    "
                                       "kotor_lock.with({ [] (value: inout Int) -> () uses "
                                       "bare.Sleep in value += kotor_wait(1) })\n}\n");
    auto errors = coded(*typed, "E0850");
    REQUIRE(errors.size() == 1);
    CHECK(errors[0]->message == "this callback uses 'bare.Sleep', but 'kotor_lock.with' calls "
                                "it where 'bare.Sleep' is not available");
    auto captured = built(kotor_prelude + "func kotor_worker() uses bare.Sleep {\n    "
                                          "kotor_lock.with({ [bare.Sleep] (value: inout Int) -> "
                                          "() in value += kotor_wait(1) })\n}\n");
    errors = coded(*captured, "E0850");
    REQUIRE(!errors.empty());
    CHECK(errors[0]->message == "'bare.Sleep' is a marker effect and cannot be captured");
    CHECK(captured->sources.text(errors[0]->span) == "bare.Sleep");
    CHECK(contains(captured->diagnostics.render_json(captured->sources), "\"E0850\""));
    auto nested = built(
        kotor_prelude +
        R"(func kotor_twice<F: CallOnce<() -> Int>>(_ body: F) -> Int { return (consume body)() }
func kotor_worker() uses bare.Sleep {
    kotor_lock.with({ [] (value: inout Int) -> () in
        value += kotor_twice({ [] () -> Int in kotor_wait(1) })
    })
}
)");
    errors = coded(*nested, "E0850");
    REQUIRE(errors.size() == 1);
    CHECK(contains(errors[0]->message, "'kotor_twice' runs this callback"));
}

TEST_CASE("interrupt masking and exception handlers never sleep", "[context][diagnostics][arm64]") {
    const std::string prelude = R"(import arm64
import bare
func kotor_wait(_ n: Int) -> Int uses bare.Sleep { return n + 1 }
static let kotor_lock: arm64.IrqSpinLock<Int> = arm64.irq_spin_lock(0)
)";
    for (const auto& [statement, callee] :
         {std::pair{"_ = arm64.with_interrupts_masked({ [] () -> Int in kotor_wait(1) })",
                    "arm64.with_interrupts_masked"},
          {"kotor_lock.with({ [] (value: inout Int) -> () in value += kotor_wait(1) })",
           "kotor_lock.with"}}) {
        CAPTURE(statement);
        auto c =
            built(prelude + "func kotor_worker() uses bare.Sleep {\n    " + statement + "\n}\n",
                  "arm64-none");
        INFO(c->diagnostics.render_text(c->sources));
        auto errors = coded(*c, "E0850");
        REQUIRE(errors.size() == 1);
        CHECK(contains(errors[0]->message, "but '" + std::string(callee) + "' runs this callback"));
    }
    auto handler = built(prelude + R"(@export("C", name: "yugo_env_arm64_exception")
unsafe func kotor_exception(_ frame: *mut arm64.ExceptionFrame) {
    frame.pointee.x[0] = u64(kotor_wait(66))
}
)",
                         "arm64-none");
    auto errors = coded(*handler, "E0700");
    REQUIRE(errors.size() == 1);
    CHECK(errors[0]->message == "this needs the effect 'bare.Sleep', but nothing here provides it");
    CHECK(errors[0]->notes ==
          std::vector<std::string>{"'bare.Sleep' is a marker effect: only its module gives "
                                   "handlers, so this root has it only where it provides one from "
                                   "that module ('provide bare.Sleep = ...'), asserting the "
                                   "capability"});
    CHECK(errors[0]->fixes.empty());
}

TEST_CASE("only bare gives the capability", "[context][diagnostics]") {
    auto fake = built("import bare\nstruct KotorFake: bare.Sleep {}\n");
    auto errors = coded(*fake, "E0702");
    REQUIRE(errors.size() == 1);
    CHECK(errors[0]->message == "only the module that declares a marker effect may give it "
                                "handlers");
    CHECK(
        contains(fake->sources.file(errors[0]->labels.at(0).span.file).name, "bare/context.yugo"));
    auto asserted = built("import bare\nfunc kotor_wait() uses bare.Sleep {}\nfunc main() {\n"
                          "    provide bare.Sleep = bare.sleep_allowed() { kotor_wait() }\n}\n");
    CHECK(!coded(*asserted, "E0210").empty());
    auto propagated = built("import bare\nfunc kotor_wait() uses bare.Sleep {}\n"
                            "func kotor_worker() { kotor_wait() }\n");
    errors = coded(*propagated, "E0700");
    REQUIRE(errors.size() == 1);
    REQUIRE(errors[0]->fixes.size() == 1);
    CHECK(errors[0]->fixes[0].replacement == "uses bare.Sleep ");
    auto declared = built("import bare\nfunc kotor_block() uses bare.Sleep {}\n"
                          "effect KotorClock { func now() -> Int }\n"
                          "func kotor_idle() uses KotorClock {}\n");
    auto warnings = coded(*declared, "W0006");
    REQUIRE(warnings.size() == 1);
    CHECK(contains(warnings[0]->message, "kotor_idle"));
}

TEST_CASE("code in a context that may sleep runs as written", "[context]") {
    auto c = built(R"(import bare
func kotor_wait(_ n: Int) -> Int uses bare.Sleep { return n + 1 }
func kotor_run<F: CallOnce<() -> Int uses bare.Sleep>>(_ body: F) -> Int uses bare.Sleep {
    return (consume body)()
}
static let kotor_lock: bare.SpinLock<Int> = bare.spin_lock(0)
func kotor_worker() -> Int uses bare.Sleep {
    kotor_lock.with({ [] (value: inout Int) -> () in value += 1 })
    return kotor_run({ [] () -> Int uses bare.Sleep in kotor_wait(60) }) + kotor_wait(5)
}
func main() -> Int {
    unsafe {
        provide bare.Sleep = bare.sleep_allowed() { return kotor_worker() }
    }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(c->diagnostics.all().empty());
    CHECK(mir::interpret(c->module).result == 67);
#ifdef YUGO_HAS_LLVM
    auto direct = built(R"(import bare
@inline(.never) func kotor_wait(_ n: Int) -> Int uses bare.Sleep { return n + 1 }
@export("C", name: "kotor_entry")
func kotor_entry(_ n: Int) -> Int {
    unsafe {
        provide bare.Sleep = bare.sleep_allowed() { return kotor_wait(n) }
    }
}
)",
                        "arm64-none");
    REQUIRE(direct->ok());
    auto ir = emit_llvm(direct->module, direct->sources, direct->diagnostics,
                        {OutputKind::LLVM, 2, true});
    REQUIRE(ir.success);
    CHECK(std::regex_search(ir.bytes, std::regex(R"(call [^\n]*kotor_wait[^\n]*\(i64 %\d+\))")));
#endif
}

TEST_CASE("the language server publishes E0850", "[context]") {
    lsp_test::Client ohrid(lsp_test::options());
    ohrid.initialize();
    const std::string document = "untitled:kotor";
    ohrid.open(document, kotor_prelude + "func kotor_worker() uses bare.Sleep {\n    "
                                         "kotor_lock.with({ [bare.Sleep] (value: inout Int) -> () "
                                         "in value += 1 })\n}\n");
    ohrid.settle();
    auto published = ohrid.diagnostics(document);
    REQUIRE(published);
    auto codes = lsp_test::error_codes(*published);
    CHECK(std::find(codes.begin(), codes.end(), "E0850") != codes.end());
}
