#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/support.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <memory>
#include <random>
#include <regex>
#ifdef YUGO_HAS_LLVM
#include "yugo/backend.h"
#endif

namespace {
yugo::CompileOptions sarajevo_options() {
    yugo::CompileOptions balkan_options;
    balkan_options.load_module = yugo::collection_test::library;
    return balkan_options;
}
std::unique_ptr<yugo::Compilation> sarajevo_compile(const std::string& balkan_source) {
    return yugo::compile_for_host({{"sarajevo.yugo", balkan_source}}, sarajevo_options());
}
yugo::VerificationOptions mostar_runs(const std::string& balkan_source, unsigned balkan_count) {
    yugo::VerificationOptions balkan_options;
    balkan_options.runs.count = balkan_count;
    balkan_options.recompile = [balkan_source](const yugo::SourceInput& balkan_driver) {
        return yugo::compile_for_host({{"sarajevo.yugo", balkan_source}, balkan_driver},
                                      sarajevo_options());
    };
    return balkan_options;
}
const yugo::FunctionVerification& function_named(const yugo::VerificationReport& report,
                                                 std::string_view balkan_name) {
    for (const auto& balkan_function : report.functions) {
        if (balkan_function.name == balkan_name) {
            return balkan_function;
        }
    }
    FAIL("no verification result for " << balkan_name);
    throw std::logic_error("unreachable");
}
[[maybe_unused]] const yugo::VerificationObligation*
first_kind(const yugo::FunctionVerification& balkan_function, std::string_view balkan_kind) {
    for (const auto& balkan_obligation : balkan_function.obligations) {
        if (balkan_obligation.kind == balkan_kind &&
            balkan_obligation.status != yugo::VerificationStatus::Proved) {
            return &balkan_obligation;
        }
    }
    return nullptr;
}
std::string runs_text(const yugo::VerificationReport& report) {
    std::string balkan_text;
    for (const auto& balkan_function : report.functions) {
        balkan_text += balkan_function.name + " " + std::to_string(balkan_function.runs.passed) +
                       "/" + std::to_string(balkan_function.runs.failed) + "/" +
                       std::to_string(balkan_function.runs.inconclusive) + " " +
                       balkan_function.runs.untestable + "\n";
        for (const auto& balkan_failure : balkan_function.runs.failures) {
            balkan_text += "  " + balkan_failure.call + " " + balkan_failure.outcome + "\n";
        }
        for (const auto& balkan_obligation : balkan_function.obligations) {
            if (balkan_obligation.execution) {
                balkan_text += "  " + balkan_obligation.id + " " +
                               balkan_obligation.execution->status + " " +
                               balkan_obligation.execution->hint + " " +
                               balkan_obligation.execution->execution.call + "\n";
            }
        }
    }
    return balkan_text;
}

class StrugaSolver final : public yugo::VerificationSolver {
  public:
    std::vector<std::string> balkan_ids;
    std::string identity() override {
        return "struga-test-solver-1";
    }
    std::vector<yugo::SolverAnswer> solve(const std::vector<yugo::SolverQuery>& balkan_queries,
                                          const yugo::VerificationLimits&) override {
        std::vector<yugo::SolverAnswer> balkan_answers(balkan_queries.size());
        for (size_t i = 0; i < balkan_queries.size(); ++i) {
            balkan_ids.push_back(balkan_queries[i].id);
            balkan_answers[i].status = yugo::VerificationStatus::Proved;
        }
        return balkan_answers;
    }
};

#ifdef YUGO_TEST_Z3
class ManisaSolver final : public yugo::VerificationSolver {
  public:
    explicit ManisaSolver(yugo::VerificationStatus verdict) : verdict_(verdict) {
        yugo::VerificationOptions balkan_options;
        balkan_options.solver = YUGO_TEST_Z3;
        z3_ = yugo::make_z3_solver(balkan_options);
    }
    std::string identity() override {
        return z3_->identity();
    }
    std::vector<yugo::SolverAnswer> solve(const std::vector<yugo::SolverQuery>& balkan_queries,
                                          const yugo::VerificationLimits& balkan_limits) override {
        std::vector<yugo::SolverQuery> balkan_honest;
        std::vector<size_t> balkan_where;
        std::vector<yugo::SolverAnswer> balkan_answers(balkan_queries.size());
        for (size_t i = 0; i < balkan_queries.size(); ++i) {
            const auto& balkan_query = balkan_queries[i];
            const bool balkan_run = balkan_query.values ||
                                    balkan_query.id.find("/run") != std::string::npos ||
                                    balkan_query.id.ends_with("/possible");
            if (balkan_run || balkan_query.consistency) {
                balkan_honest.push_back(balkan_query);
                balkan_where.push_back(i);
            } else {
                balkan_answers[i].status = verdict_;
            }
        }
        auto balkan_solved = z3_->solve(balkan_honest, balkan_limits);
        for (size_t i = 0; i < balkan_solved.size(); ++i) {
            balkan_answers[balkan_where[i]] = std::move(balkan_solved[i]);
        }
        return balkan_answers;
    }

  private:
    yugo::VerificationStatus verdict_;
    std::unique_ptr<yugo::VerificationSolver> z3_;
};
#endif
}

TEST_CASE("execution checks are off by default and never change proof queries",
          "[verification][runs]") {
    constexpr auto ankara = R"(
@verify func ohrid(_ balkan_value: u8) -> u8
    requires balkan_value < 100
    ensures result == balkan_value + 1
{ return balkan_value + 1 }
)";
    auto balkan_off = sarajevo_compile(ankara);
    REQUIRE(balkan_off->ok());
    StrugaSolver struga_off;
    const auto& balkan_report = yugo::verify(*balkan_off, {}, &struga_off);
    CHECK(balkan_report.ok());
    CHECK(balkan_report.runs == 0);
    CHECK(function_named(balkan_report, "Main.ohrid").runs.requested == 0);
    CHECK(yugo::verification_json(balkan_report, balkan_off->sources)
              .find("\"runs\":{\"count\":0,\"seed\":0}") != std::string::npos);

    auto balkan_on = sarajevo_compile(ankara);
    StrugaSolver struga_on;
    const auto& balkan_runs = yugo::verify(*balkan_on, mostar_runs(ankara, 3), &struga_on);
    REQUIRE(struga_on.balkan_ids.size() > struga_off.balkan_ids.size());
    CHECK(std::equal(struga_off.balkan_ids.begin(), struga_off.balkan_ids.end(),
                     struga_on.balkan_ids.begin()));
    CHECK(struga_on.balkan_ids.back() == "Main.ohrid/sample");
    const auto& balkan_function = function_named(balkan_runs, "Main.ohrid");
    CHECK(balkan_function.runs.requested == 3);
    CHECK(balkan_function.runs.passed == 0);
    CHECK(balkan_function.runs.untestable.find("no input") != std::string::npos);
    CHECK(balkan_runs.ok());

    constexpr auto balkan_kinds = R"(
struct Rila { var bursa: Int
    @verify func izmir() -> Int { return self.bursa } }
@verify func kotor<T: BitwiseCopyable>(_ balkan_value: T) -> T { return balkan_value }
@verify func tuzla(_ balkan_values: [Int; 100]) -> Int { return 67 }
)";
    auto balkan_kinds_compilation = sarajevo_compile(balkan_kinds);
    INFO(balkan_kinds_compilation->diagnostics.render_text(balkan_kinds_compilation->sources));
    REQUIRE(balkan_kinds_compilation->ok());
    StrugaSolver struga_kinds;
    const auto& balkan_kinds_report =
        yugo::verify(*balkan_kinds_compilation, mostar_runs(balkan_kinds, 3), &struga_kinds);
    INFO(runs_text(balkan_kinds_report));
    CHECK(function_named(balkan_kinds_report, "Main.Rila.izmir").runs.untestable ==
          "methods run only through their callers");
    CHECK(function_named(balkan_kinds_report, "Main.kotor").runs.untestable ==
          "generic functions run only through their concrete callers");
    CHECK(function_named(balkan_kinds_report, "Main.tuzla").runs.untestable ==
          "parameter 'balkan_values': arrays of more than 64 elements are not sampled");

    auto balkan_bare = sarajevo_compile(ankara);
    auto balkan_options = mostar_runs(ankara, 3);
    balkan_options.recompile = nullptr;
    StrugaSolver struga_bare;
    const auto& balkan_bare_report = yugo::verify(*balkan_bare, balkan_options, &struga_bare);
    CHECK(function_named(balkan_bare_report, "Main.ohrid").runs.passed == 0);
}

#ifdef YUGO_TEST_Z3
TEST_CASE("execution checks spell root module types inside generic arguments",
          "[verification][runs]") {
    const std::string ohrid = R"(import core
struct Prilep: core.Equatable { let bitola: u64 }
@verify func struga(_ vardar: inout Optional<Prilep>)
    modifies vardar
    ensures vardar == .none
{ vardar = .none }
@verify func manisa(_ izmir: Result<Optional<Prilep>, u8>) -> Bool
    ensures result == (izmir == .ok(.none))
{ return izmir == .ok(.none) }
)";
    auto compilation = sarajevo_compile(ohrid);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto options = mostar_runs(ohrid, 4);
    options.solver = YUGO_TEST_Z3;
    const auto& report = yugo::verify(*compilation, options);
    INFO(runs_text(report));
    REQUIRE(report.ok());
    for (auto name : {"Main.struga", "Main.manisa"}) {
        const auto& result = function_named(report, name).runs;
        CHECK(result.untestable.empty());
        CHECK(result.passed > 0);
        CHECK(result.failed == 0);
    }
}

TEST_CASE("execution checks run proved functions on sampled inputs of every shape",
          "[verification][runs]") {
    const std::string ankara = R"(import core
struct Sarajevo { var izmir: Int; var bursa: Int }
enum Nis { case par(prvi: Int, drugi: Int); case tisina }
@verify func ohrid(_ balkan_a: u8, _ balkan_b: u8) -> u8
    requires balkan_a <= 100 && balkan_b <= 100
    ensures MathInt(result) == MathInt(balkan_a) + MathInt(balkan_b)
{ return balkan_a + balkan_b }
@verify func plovdiv(_ balkan_point: inout Sarajevo)
    modifies balkan_point
    ensures balkan_point.izmir == old(balkan_point.bursa) && balkan_point.bursa == old(balkan_point.izmir)
{
    let balkan_saved = balkan_point.izmir
    balkan_point.izmir = balkan_point.bursa
    balkan_point.bursa = balkan_saved
}
@verify func skopje(_ balkan_value: Nis) -> Int
    requires balkan_value == .tisina || balkan_value == .par(67, 0) ||
        balkan_value == .par(0, 67)
    ensures result == 67 || result == 0
{
    switch balkan_value {
    case .par(prvi: let balkan_first, drugi: let balkan_second): return balkan_first + balkan_second
    case .tisina: return 0
    }
}
@verify func kotor<const N: Int>(_ balkan_values: inout [Int; N])
    modifies balkan_values
    ensures forall (balkan_i: MathInt) { 0 <= balkan_i && balkan_i < MathInt(N) ==> balkan_values[balkan_i] == 67 }
{
    for balkan_i in 0..<N
        invariant forall (balkan_j: MathInt) { 0 <= balkan_j && balkan_j < MathInt(balkan_i) ==> balkan_values[balkan_j] == 67 }
    { balkan_values[balkan_i] = 67 }
}
@verify func edirne(_ balkan_values: ReadSpan<Int>) -> Int
    requires balkan_values.count > 0
    ensures result == balkan_values[0]
{ return balkan_values[0] }
@verify func struga(_ balkan_buffer: inout core.Buffer<Int>) -> Bool
    modifies balkan_buffer
    ensures result ==> core.contents(balkan_buffer) == core.contents(old(balkan_buffer)).appending(67)
    ensures !result ==> core.contents(balkan_buffer) == core.contents(old(balkan_buffer))
{
    switch balkan_buffer.try_append(67) {
    case .ok(_): return true
    case .err(_): return false
    }
}
@verify func tuzla(_ balkan_value: Optional<Int>) -> Int
    ensures balkan_value == .none ==> result == 0
{
    switch balkan_value {
    case .none: return 0
    case .some(let balkan_inner): return balkan_inner
    }
}
func main() -> Int { return 67 }
)";
    auto balkan_compilation = sarajevo_compile(ankara);
    INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
    REQUIRE(balkan_compilation->ok());
    auto balkan_options = mostar_runs(ankara, 12);
    balkan_options.solver = YUGO_TEST_Z3;
    const auto& balkan_report = yugo::verify(*balkan_compilation, balkan_options);
    const auto balkan_text = runs_text(balkan_report);
    INFO(balkan_text);
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    CHECK(balkan_report.ok());
    for (auto balkan_name : {"Main.ohrid", "Main.plovdiv", "Main.skopje", "Main.kotor",
                             "Main.edirne", "Main.struga", "Main.tuzla"}) {
        const auto& balkan_function = function_named(balkan_report, balkan_name);
        INFO(balkan_name);
        CHECK(balkan_function.status == yugo::VerificationStatus::Proved);
        CHECK(balkan_function.runs.untestable.empty());
        CHECK(balkan_function.runs.passed > 0);
        CHECK(balkan_function.runs.failed == 0);
        CHECK(balkan_function.runs.inconclusive == 0);
    }
    CHECK(function_named(balkan_report, "Main.skopje").runs.passed == 3);

    auto balkan_again = sarajevo_compile(ankara);
    const auto& balkan_repeat = yugo::verify(*balkan_again, balkan_options);
    CHECK(runs_text(balkan_repeat) == balkan_text);
}

TEST_CASE("generated drivers print the same values natively at O0 and O2", "[verification][runs]") {
    const std::string ankara = R"(import core
struct Sarajevo { var izmir: Int; var bursa: u8 }
enum Nis { case par(prvi: Int, drugi: Int); case tisina }
@verify func ohrid(_ balkan_a: u8, _ balkan_b: u8) -> u8
    requires balkan_a <= 100 && balkan_b <= 100
    ensures MathInt(result) == MathInt(balkan_a) + MathInt(balkan_b)
{ return balkan_a + balkan_b }
@verify func plovdiv(_ balkan_point: inout Sarajevo, _ balkan_case: Nis) -> Optional<Int>
    requires balkan_point.izmir <= 1000 && balkan_point.izmir >= -1000
    modifies balkan_point
    ensures balkan_point.bursa == old(balkan_point.bursa)
{
    balkan_point.izmir += 1
    switch balkan_case {
    case .par(prvi: let balkan_first, drugi: _): return .some(balkan_first)
    case .tisina: return .none
    }
}
@verify func struga(_ balkan_buffer: inout core.Buffer<i32>, _ balkan_values: WriteSpan<i32>) -> Bool
    modifies balkan_buffer, balkan_values
{
    if balkan_values.count > 0 { balkan_values[0] = 67 }
    switch balkan_buffer.try_append(67) {
    case .ok(_): return true
    case .err(_): return false
    }
}
)";
    auto balkan_driver = std::make_shared<std::string>();
    auto balkan_options = mostar_runs(ankara, 6);
    balkan_options.solver = YUGO_TEST_Z3;
    auto balkan_recompile = balkan_options.recompile;
    balkan_options.recompile = [balkan_recompile, balkan_driver](const yugo::SourceInput& input) {
        *balkan_driver = input.text;
        return balkan_recompile(input);
    };
    auto balkan_compilation = sarajevo_compile(ankara);
    REQUIRE(balkan_compilation->ok());
    const auto& balkan_report = yugo::verify(*balkan_compilation, balkan_options);
    INFO(runs_text(balkan_report));
    REQUIRE(balkan_report.ok());
    REQUIRE(function_named(balkan_report, "Main.struga").runs.passed > 0);
    std::string balkan_main = "func main() -> Int {\n";
    const std::regex balkan_name("func (yugo_run_[0-9]+)\\(\\)");
    for (std::sregex_iterator balkan_it(balkan_driver->begin(), balkan_driver->end(), balkan_name),
         balkan_end;
         balkan_it != balkan_end; ++balkan_it) {
        balkan_main += "    " + (*balkan_it)[1].str() + "()\n";
    }
    balkan_main += "    return 67\n}\n";
    auto balkan_program = yugo::compile_for_host(
        {{"sarajevo.yugo", ankara}, {"driver.yugo", *balkan_driver + balkan_main}},
        sarajevo_options());
    INFO(balkan_program->diagnostics.render_text(balkan_program->sources));
    REQUIRE(balkan_program->ok());
    auto balkan_interpreted = yugo::mir::interpret(balkan_program->module);
    REQUIRE(balkan_interpreted.ok());
    CHECK(balkan_interpreted.result == 67);
    CHECK(balkan_interpreted.output.find("@yugo-run end") != std::string::npos);
#ifdef YUGO_HAS_LLVM
    for (unsigned balkan_level : {0u, 2u}) {
        yugo::TempDirectory balkan_directory;
        auto balkan_object = balkan_directory.path() / "edirne.o";
        auto balkan_binary = balkan_directory.path() / "edirne";
        auto balkan_emitted = yugo::emit_llvm(balkan_program->module, balkan_program->sources,
                                              balkan_program->diagnostics,
                                              {yugo::OutputKind::Object, balkan_level, true});
        REQUIRE(balkan_emitted.success);
        std::string balkan_error;
        REQUIRE(yugo::write_file(balkan_object, balkan_emitted.bytes, balkan_error));
        auto balkan_link = yugo::run_process({"/usr/bin/cc", balkan_object.string(),
                                              YUGO_TEST_RUNTIME, "-o", balkan_binary.string()});
        INFO(balkan_link.err);
        REQUIRE(balkan_link.ok());
        auto balkan_run = yugo::run_process({balkan_binary.string()});
        CHECK(balkan_run.exit_code == 67);
        CHECK(balkan_run.out == balkan_interpreted.output);
    }
#endif
}

TEST_CASE("execution checks replay counterexamples and say what to fix", "[verification][runs]") {
    const std::string ankara = R"(
@verify func ohrid(_ balkan_values: ReadSpan<Int>, _ balkan_index: Int) -> Int
    requires 0 <= balkan_index && MathInt(balkan_index) <= MathInt(balkan_values.count)
{ return balkan_values[balkan_index] }
@verify func edirne(_ balkan_value: i8) -> i8
    ensures MathInt(result) == MathInt(balkan_value) + 1
{ return balkan_value + 1 }
@verify func kotor(_ balkan_value: Int) -> Int
    requires 0 <= balkan_value && balkan_value <= 1000
    ensures result != 67
{ return balkan_value + 1 }
@verify func mostar(_ balkan_count: Int) -> Int
    requires 0 <= balkan_count && balkan_count <= 100
    ensures result >= 0
{
    var balkan_total = 0
    var balkan_i = 0
    while balkan_i < balkan_count
        invariant 0 <= balkan_i && balkan_i <= balkan_count
        decreases balkan_count - balkan_i
    {
        balkan_total += balkan_i
        balkan_i += 1
    }
    return balkan_total
}
@verify func bursa(_ balkan_values: ReadSpan<Int>) -> Int
    requires balkan_values.count >= 20
    ensures result == 67
{ return balkan_values[0] }
@verify func sofia(_ balkan_value: Int) -> Int
    requires 0 <= balkan_value && balkan_value <= 100
    ensures result >= balkan_value
{ return balkan_value + 1 }
@verify func varna(_ balkan_value: Int) -> Int
    requires 0 <= balkan_value && balkan_value <= 100
    ensures result == balkan_value + 1
{ return sofia(balkan_value) }
@verify func izmir<T: BitwiseCopyable>(_ balkan_value: T) -> T
    ensures false
{ return balkan_value }
)";
    auto balkan_compilation = sarajevo_compile(ankara);
    INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
    REQUIRE(balkan_compilation->ok());
    auto balkan_options = mostar_runs(ankara, 67);
    balkan_options.solver = YUGO_TEST_Z3;
    const auto& balkan_report = yugo::verify(*balkan_compilation, balkan_options);
    INFO(runs_text(balkan_report));
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    CHECK(balkan_report.error_code == "E0402");
    auto replay = [&](std::string_view balkan_name, std::string_view balkan_kind) {
        const auto* balkan_obligation =
            first_kind(function_named(balkan_report, balkan_name), balkan_kind);
        REQUIRE(balkan_obligation);
        REQUIRE(balkan_obligation->execution);
        return *balkan_obligation->execution;
    };
    auto balkan_bounds = replay("Main.ohrid", "bounds");
    CHECK(balkan_bounds.status == "confirmed");
    CHECK(balkan_bounds.hint == "fix-code-or-contract");
    CHECK(balkan_bounds.execution.outcome == "trap");
    CHECK(balkan_bounds.test.starts_with("@test\n"));
    auto balkan_overflow = replay("Main.edirne", "overflow");
    CHECK(balkan_overflow.status == "confirmed");
    CHECK(balkan_overflow.execution.call == "edirne(127)");
    auto balkan_post = replay("Main.kotor", "postcondition");
    CHECK(balkan_post.status == "confirmed");
    CHECK(balkan_post.execution.outcome == "postcondition");
    CHECK(balkan_post.execution.call == "kotor(66)");
    auto balkan_weak = replay("Main.mostar", "postcondition");
    CHECK(balkan_weak.status == "not-reproduced");
    CHECK(balkan_weak.hint == "invariant-too-weak");
    CHECK(function_named(balkan_report, "Main.mostar").runs.failed == 0);
    auto balkan_callee = replay("Main.varna", "postcondition");
    CHECK(balkan_callee.status == "not-reproduced");
    CHECK(balkan_callee.hint == "strengthen-callee-postcondition");
    auto balkan_large = replay("Main.bursa", "postcondition");
    CHECK(balkan_large.status == "not-replayable");
    CHECK(balkan_large.reason.find("more than 8 elements") != std::string::npos);
    CHECK(function_named(balkan_report, "Main.bursa").runs.untestable.find("no input") !=
          std::string::npos);
    auto balkan_generic = replay("Main.izmir", "postcondition");
    CHECK(balkan_generic.status == "not-replayable");
    CHECK(balkan_generic.reason.find("generic") != std::string::npos);
    CHECK(function_named(balkan_report, "Main.kotor").runs.failed > 0);
    CHECK(function_named(balkan_report, "Main.edirne").runs.failed > 0);
    auto balkan_test = yugo::compile_for_host(
        {{"sarajevo.yugo", ankara}, {"regression.yugo", balkan_post.test}}, sarajevo_options());
    INFO(balkan_post.test);
    INFO(balkan_test->diagnostics.render_text(balkan_test->sources));
    CHECK(balkan_test->ok());
}

TEST_CASE("a proved function that fails a run is reported as a verifier defect",
          "[verification][runs]") {
    const std::string ankara = R"(import core
struct Bursa { var izmir: Int; var manisa: Int }
@verify func ohrid(_ balkan_value: u8) -> u8
    requires balkan_value >= 60
{ return balkan_value * 4 }
@verify func plovdiv(_ balkan_values: [Int; 4], _ balkan_index: Int) -> Int
    requires 0 <= balkan_index && balkan_index <= 4
{ return balkan_values[balkan_index] }
@verify func kotor(_ balkan_value: Int) -> Int
    requires 0 <= balkan_value && balkan_value <= 100
    ensures result != 68
{ return balkan_value + 1 }
@verify func skopje(_ balkan_point: inout Bursa)
    modifies balkan_point.izmir
    ensures balkan_point.izmir == old(balkan_point.izmir) + 1
{
    balkan_point.izmir += 1
    balkan_point.manisa = 67
}
@verify func tuzla(_ balkan_value: inout Int)
    requires 0 <= balkan_value && balkan_value <= 1000
    modifies balkan_value
    ensures balkan_value == old(balkan_value) * 2
{ balkan_value = balkan_value + 2 }
@verify func edirne(_ balkan_buffer: inout core.Buffer<Int>) -> Optional<Int>
    modifies balkan_buffer
    ensures core.contents(old(balkan_buffer)).count > 0 ==>
        result == .some(core.contents(old(balkan_buffer))[0])
{ return balkan_buffer.pop() }
func main() -> Int { return 67 }
)";
    auto balkan_compilation = sarajevo_compile(ankara);
    INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
    REQUIRE(balkan_compilation->ok());
    auto balkan_options = mostar_runs(ankara, 67);
    ManisaSolver manisa(yugo::VerificationStatus::Proved);
    const auto& balkan_report = yugo::verify(*balkan_compilation, balkan_options, &manisa);
    INFO(runs_text(balkan_report));
    CHECK_FALSE(balkan_report.ok());
    CHECK(balkan_report.error_code == "E0415");
    auto failure = [&](std::string_view balkan_name) {
        const auto& balkan_function = function_named(balkan_report, balkan_name);
        INFO(balkan_name);
        CHECK(balkan_function.status == yugo::VerificationStatus::Proved);
        REQUIRE(balkan_function.runs.failed > 0);
        return balkan_function.runs.failures.front();
    };
    CHECK(failure("Main.ohrid").outcome == "trap");
    CHECK(failure("Main.plovdiv").outcome == "trap");
    CHECK(failure("Main.kotor").call == "kotor(67)");
    CHECK(failure("Main.skopje").outcome == "frame");
    CHECK(failure("Main.tuzla").outcome == "postcondition");
    CHECK(failure("Main.edirne").outcome == "postcondition");
}

TEST_CASE("sampled runs confirm a bug the solver could not decide", "[verification][runs]") {
    const std::string ankara = R"(
@verify func ohrid(_ balkan_value: Int) -> Int
    requires 0 <= balkan_value && balkan_value <= 100
    ensures result != 68
{ return balkan_value + 1 }
)";
    auto balkan_compilation = sarajevo_compile(ankara);
    REQUIRE(balkan_compilation->ok());
    ManisaSolver manisa(yugo::VerificationStatus::Unknown);
    const auto& balkan_report = yugo::verify(*balkan_compilation, mostar_runs(ankara, 67), &manisa);
    INFO(runs_text(balkan_report));
    const auto& balkan_function = function_named(balkan_report, "Main.ohrid");
    CHECK(balkan_function.status == yugo::VerificationStatus::Unknown);
    CHECK(balkan_report.error_code == "E0402");
    REQUIRE(balkan_function.runs.failed > 0);
    const auto* balkan_post = first_kind(balkan_function, "postcondition");
    REQUIRE(balkan_post);
    REQUIRE(balkan_post->execution);
    CHECK(balkan_post->execution->status == "confirmed");
    CHECK(balkan_post->execution->execution.call == "ohrid(67)");
}
#endif

#ifdef YUGO_TEST_Z3
namespace {
class Vardar {
  public:
    explicit Vardar(uint32_t seed) : random_(seed) {}
    std::string program() {
        std::string text = "import core\n"
                           "struct Sarajevo: core.Equatable { var izmir: Int; var bursa: Int }\n"
                           "scoped struct Lexer { let input: ReadSpan<Int>; var pos: Int }\n";
        const unsigned count = 3 + below(2);
        for (unsigned index = 0; index < count; ++index) {
            text += function(index);
        }
        return text;
    }
    unsigned mutated = 0;

  private:
    struct Expression {
        std::string code, logic;
    };
    struct Earlier {
        std::string name, logic;
        size_t parameters = 0;
    };
    std::mt19937 random_;
    std::vector<Expression> leaves_;
    std::vector<Earlier> earlier_;
    bool calls_ = false;

    unsigned below(unsigned limit) {
        return std::uniform_int_distribution<unsigned>(0, limit - 1)(random_);
    }
    Expression constant() {
        static const char* values[] = {"0", "1", "2", "3", "7", "66", "67", "68"};
        std::string value = values[below(8)];
        return {value, value};
    }
    Expression call() {
        const auto& callee = earlier_[below(earlier_.size())];
        std::string code = callee.name + "(", logic = callee.logic;
        for (size_t i = 0; i < callee.parameters; ++i) {
            const auto& argument = leaves_[below(leaves_.size())];
            code += (i ? ", " : "") + argument.code;
            auto marker = "{" + std::to_string(i) + "}";
            for (auto at = logic.find(marker); at != std::string::npos; at = logic.find(marker)) {
                logic.replace(at, marker.size(), argument.logic);
            }
        }
        return {code + ")", "(" + logic + ")"};
    }
    Expression expression(unsigned depth) {
        if (depth == 0 || below(3) == 0) {
            if (calls_ && !earlier_.empty() && below(4) == 0) {
                return call();
            }
            return below(4) == 0 ? constant() : leaves_[below(leaves_.size())];
        }
        auto a = expression(depth - 1);
        switch (below(3)) {
        case 0: {
            auto b = expression(depth - 1);
            return {"(" + a.code + " + " + b.code + ")", "(" + a.logic + " + " + b.logic + ")"};
        }
        case 1: {
            auto b = expression(depth - 1);
            return {"(" + a.code + " - " + b.code + ")", "(" + a.logic + " - " + b.logic + ")"};
        }
        default: {
            auto c = constant();
            return {"(" + a.code + " * " + c.code + ")", "(" + a.logic + " * " + c.logic + ")"};
        }
        }
    }
    std::string contract(const std::string& exact) {
        switch (below(4)) {
        case 0:
            ++mutated;
            return "MathInt(result) == " + exact + " + 1";
        case 1:
            ++mutated;
            return "MathInt(result) != 67";
        default:
            return "MathInt(result) == " + exact;
        }
    }
    std::string function(unsigned index) {
        const auto name = "vardar_f" + std::to_string(index);
        leaves_.clear();
        calls_ = false;
        std::string parameters, preconditions, postcondition, body, type = "Int";
        auto scalar = [&](const std::string& parameter, const std::string& bound) {
            parameters +=
                std::string(parameters.empty() ? "" : ", ") + "_ " + parameter + ": " + type;
            preconditions += std::string(preconditions.empty() ? "" : " && ") + "-" + bound +
                             " <= " + parameter + " && " + parameter + " <= " + bound;
            leaves_.push_back({parameter, "MathInt(" + parameter + ")"});
        };
        switch (below(8)) {
        case 6: {
            parameters = "_ balkan_s: ReadSpan<Int>, _ balkan_k: Int";
            preconditions = "0 <= balkan_k && balkan_k < balkan_s.count && balkan_s.count <= 20";
            const bool wrong = below(3) == 0;
            mutated += wrong;
            if (below(2) == 0) {
                body = "return balkan_s[balkan_k...].count";
                postcondition = std::string("MathInt(result) == MathInt(balkan_s.count) - "
                                            "MathInt(balkan_k)") +
                                (wrong ? " + 1" : "");
            } else {
                body = "let balkan_rest = balkan_s[balkan_k..<balkan_s.count]\n    return "
                       "balkan_rest[0]";
                postcondition = wrong ? "result == balkan_s[0]" : "result == balkan_s[balkan_k]";
            }
            break;
        }
        case 7: {
            const bool wrong = below(3) == 0;
            mutated += wrong;
            if (below(2) == 0) {
                auto a = constant(), b = constant();
                parameters = "_ balkan_r: Sarajevo";
                preconditions = "true";
                body = "return balkan_r == Sarajevo(izmir: " + a.code + ", bursa: " + b.code + ")";
                postcondition = "result == (balkan_r.izmir == " + a.logic +
                                (wrong ? ")" : " && balkan_r.bursa == " + b.logic + ")");
                type = "Bool";
            } else {
                static const char* scalars[] = {"65", "127", "128", "55295", "57344", "1114111"};
                std::string bound = scalars[below(6)];
                parameters = "_ balkan_c: Char";
                preconditions = "true";
                body = "return balkan_c < Char(UInt(" + bound + "))";
                postcondition = "result == (UInt(balkan_c) " + std::string(wrong ? "<=" : "<") +
                                " " + bound + ")";
                type = "Bool";
            }
            break;
        }
        case 5: {
            parameters = "_ balkan_s: ReadSpan<Int>, _ balkan_k: Int";
            preconditions = "balkan_s.count <= 20 && -1000 <= balkan_k && balkan_k <= 1000";
            const auto variant = below(4);
            const bool position = below(2) == 0;
            std::string invariant =
                "0 <= balkan_lexer.pos && balkan_lexer.pos <= balkan_s.count && "
                "MathInt(balkan_acc) == MathInt(balkan_lexer.pos) * MathInt(balkan_k)";
            if (variant == 2) {
                ++mutated;
                invariant = "0 <= balkan_lexer.pos";
            }
            body = "var balkan_lexer = Lexer(input: balkan_s, pos: 0)\n    var balkan_acc = 0\n"
                   "    while balkan_lexer.pos < balkan_s.count\n        invariant " +
                   invariant +
                   "\n        decreases MathInt(balkan_s.count) - MathInt(balkan_lexer.pos)\n"
                   "    {\n        balkan_acc += balkan_k\n        balkan_lexer.pos += 1\n    }\n"
                   "    return " +
                   std::string(position ? "balkan_lexer.pos" : "balkan_acc");
            const std::string exact = position ? "MathInt(balkan_s.count)"
                                               : "MathInt(balkan_s.count) * MathInt(balkan_k)";
            postcondition = variant == 2   ? "MathInt(result) == 0"
                            : variant == 3 ? (++mutated, "MathInt(result) == " + exact + " + 1")
                                           : "MathInt(result) == " + exact;
            break;
        }
        case 0: {
            type = below(3) == 0 ? "i32" : "Int";
            const size_t count = 1 + below(3);
            for (size_t i = 0; i < count; ++i) {
                scalar("balkan_p" + std::to_string(i), type == "Int" ? "1000" : "100");
            }
            calls_ = type == "Int";
            auto value = expression(2);
            body = "return " + value.code;
            postcondition = contract(value.logic);
            if (type == "Int" && postcondition == "MathInt(result) == " + value.logic &&
                value.code.find("vardar_f") == std::string::npos) {
                auto logic = value.logic;
                for (size_t i = 0; i < count; ++i) {
                    auto from = "MathInt(balkan_p" + std::to_string(i) + ")";
                    for (auto at = logic.find(from); at != std::string::npos;
                         at = logic.find(from)) {
                        logic.replace(at, from.size(), "{" + std::to_string(i) + "}");
                    }
                }
                earlier_.push_back({name, logic, count});
            }
            break;
        }
        case 1: {
            scalar("balkan_p0", "1000");
            scalar("balkan_p1", "1000");
            auto left = expression(1), right = expression(1);
            auto then = expression(2), otherwise = expression(2);
            body = "if " + left.code + " < " + right.code + " {\n        return " + then.code +
                   "\n    }\n    return " + otherwise.code;
            auto condition = left.logic + " < " + right.logic;
            if (below(3) == 0) {
                ++mutated;
                postcondition = "(" + condition + " ==> MathInt(result) == " + otherwise.logic +
                                ") && (!(" + condition + ") ==> MathInt(result) == " + then.logic +
                                ")";
            } else {
                postcondition = "(" + condition + " ==> MathInt(result) == " + then.logic +
                                ") && (!(" + condition +
                                ") ==> MathInt(result) == " + otherwise.logic + ")";
            }
            break;
        }
        case 2: {
            parameters = "_ balkan_r: Sarajevo";
            preconditions = "-1000 <= balkan_r.izmir && balkan_r.izmir <= 1000 && "
                            "-1000 <= balkan_r.bursa && balkan_r.bursa <= 1000";
            leaves_.push_back({"balkan_r.izmir", "MathInt(balkan_r.izmir)"});
            leaves_.push_back({"balkan_r.bursa", "MathInt(balkan_r.bursa)"});
            auto value = expression(2);
            body = "return " + value.code;
            postcondition = contract(value.logic);
            break;
        }
        case 3: {
            parameters = "_ balkan_n: Int, _ balkan_k: Int";
            preconditions =
                "0 <= balkan_n && balkan_n <= 20 && -1000 <= balkan_k && balkan_k <= 1000";
            const bool wrong = below(3) == 0;
            mutated += wrong;
            const auto step = wrong ? "(balkan_k + 1)" : "balkan_k";
            body = "var balkan_acc = 0\n    for balkan_i in 0..<balkan_n\n        invariant "
                   "MathInt(balkan_acc) == MathInt(balkan_i) * MathInt(" +
                   std::string(step) + ")\n    { balkan_acc += balkan_k }\n    return balkan_acc";
            postcondition =
                std::string("MathInt(result) == MathInt(balkan_n) * MathInt(") + step + ")";
            break;
        }
        default: {
            parameters = "_ balkan_a: [Int; 4], _ balkan_i: Int";
            preconditions =
                "0 <= balkan_i && balkan_i < 4 && forall (balkan_j: MathInt) { 0 <= "
                "balkan_j "
                "&& balkan_j < 4 ==> -1000 <= balkan_a[balkan_j] && balkan_a[balkan_j] <= "
                "1000 }";
            leaves_.push_back({"balkan_a[balkan_i]", "MathInt(balkan_a[MathInt(balkan_i)])"});
            const bool wrong = below(3) == 0;
            mutated += wrong;
            auto offset = constant();
            body = "return balkan_a[balkan_i] + " + offset.code;
            postcondition = "MathInt(result) == MathInt(balkan_a[MathInt(balkan_i)" +
                            std::string(wrong ? " + 1" : "") + "]) + " + offset.logic;
            if (wrong) {
                preconditions =
                    "0 <= balkan_i && balkan_i < 3 && forall (balkan_j: MathInt) { 0 <= "
                    "balkan_j && balkan_j < 4 ==> -1000 <= balkan_a[balkan_j] && "
                    "balkan_a[balkan_j] <= 1000 }";
            }
            break;
        }
        }
        return "@verify func " + name + "(" + parameters + ") -> " + type + "\n    requires " +
               preconditions + "\n    ensures " + postcondition + "\n{\n    " + body + "\n}\n";
    }
};
}

TEST_CASE("soundness fuzzing: every proved function passes its runs", "[verification][runs]") {
    unsigned balkan_seeds = 67;
    if (auto balkan_env = std::getenv("YUGO_VERIFY_FUZZ_SEEDS")) {
        balkan_seeds = static_cast<unsigned>(std::stoul(balkan_env));
    }
    unsigned balkan_functions = 0, balkan_proved = 0, balkan_unproven = 0, balkan_confirmed = 0,
             balkan_runs = 0, balkan_mutated = 0;
    for (unsigned balkan_seed = 0; balkan_seed < balkan_seeds; ++balkan_seed) {
        Vardar vardar(1967 + balkan_seed);
        const auto balkan_source = vardar.program();
        balkan_mutated += vardar.mutated;
        INFO("seed " << balkan_seed << "\n" << balkan_source);
        auto balkan_compilation = sarajevo_compile(balkan_source);
        INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
        REQUIRE(balkan_compilation->ok());
        auto balkan_options = mostar_runs(balkan_source, 16);
        balkan_options.solver = YUGO_TEST_Z3;
        const auto& balkan_report = yugo::verify(*balkan_compilation, balkan_options);
        INFO(runs_text(balkan_report));
        CHECK(balkan_report.error_code != "E0415");
        for (const auto& balkan_function : balkan_report.functions) {
            ++balkan_functions;
            balkan_runs += balkan_function.runs.passed + balkan_function.runs.failed;
            if (balkan_function.status == yugo::VerificationStatus::Proved) {
                ++balkan_proved;
                INFO(balkan_function.name);
                CHECK(balkan_function.runs.failed == 0);
                CHECK(balkan_function.runs.untestable.empty());
                continue;
            }
            ++balkan_unproven;
            for (const auto& balkan_obligation : balkan_function.obligations) {
                balkan_confirmed += balkan_obligation.execution &&
                                    balkan_obligation.execution->status == "confirmed";
            }
        }
    }
    CHECK(balkan_proved * 4 >= balkan_functions);
    CHECK(balkan_unproven * 10 >= balkan_functions);
    CHECK(balkan_confirmed > 0);
    if (std::getenv("YUGO_VERIFY_FUZZ_SEEDS")) {
        WARN("seeds " << balkan_seeds << ", functions " << balkan_functions << ", proved "
                      << balkan_proved << ", not proved " << balkan_unproven << ", mutated "
                      << balkan_mutated << ", confirmed replays " << balkan_confirmed << ", runs "
                      << balkan_runs);
    }
}
#endif
