#include "../src/verify/lean/witness.h"
#include "hosted_compile.h"
#include "lean_support.h"
#include "yugo/frontend.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <random>
#include <regex>

namespace {
std::unique_ptr<yugo::Compilation> ankara_compile(std::string balkan_source) {
    return yugo::compile_for_host({{"ankara.yugo", std::move(balkan_source)}});
}

constexpr auto rila_enums = R"(
enum Rila { case none; case balkan_value(Int) }
struct Ohrid { var depth: Int; var clear: Bool }
spec func sofia(_ balkan_value: Rila) -> MathInt {
    switch balkan_value { case .none: return 0; case .balkan_value(let balkan_n): return MathInt(balkan_n) }
}
@verify func plovdiv(_ balkan_value: Rila, _ lake: Ohrid) -> Int
    requires lake.clear == true
    ensures MathInt(result) == sofia(balkan_value)
{
    switch balkan_value { case .none: return 0; case .balkan_value(let balkan_n): return balkan_n }
}
)";

constexpr auto bursa_arrays = R"(
@verify func bursa(_ divisor: Int, _ bits: u16) -> Int
    requires divisor > 0 && divisor < 67
    ensures result >= 0
{
    var values = [0; 4]
    values[1] = 67
    // Reads under a pattern stay reads of the stored array (constant and store).
    proof { assert(forall (k: MathInt) { 0 <= k && k < 4 ==> trigger(values[k]) >= 0 }) }
    // Two symbolic operands (a constant mask is exact arithmetic): a bitwise conversion.
    let masked = Int(bits & (bits >> 3))
    return (values[1] + masked) / divisor
}
)";

constexpr auto mostar_generic = R"(
@verify func mostar<T: BitwiseCopyable>(_ balkan_value: borrowing T) -> T
    requires balkan_value == balkan_value
    ensures result == balkan_value
{ return balkan_value }
)";

yugo::VerificationOptions certify_options() {
    yugo::VerificationOptions balkan_options;
    balkan_options.lean.certify = true;
    return balkan_options;
}

std::string run_statements(const char* balkan_source) {
    auto ankara = ankara_compile(balkan_source);
    REQUIRE(ankara->ok());
    BosphorusSolver izmir;
    BosphorusChecker kotor;
    const auto& balkan_report = yugo::verify(*ankara, certify_options(), &izmir, &kotor);
    INFO(yugo::verification_json(balkan_report, ankara->sources));
    CHECK(balkan_report.ok());
    CHECK(kotor.balkan_calls == 1);
    return kotor.statements();
}
}

TEST_CASE("Lean certification is opt-in and never runs a checker by default",
          "[verification][lean-printer]") {
    auto ankara = ankara_compile(rila_enums);
    REQUIRE(ankara->ok());
    BosphorusSolver izmir;
    BosphorusChecker kotor;
    const auto& balkan_report = yugo::verify(*ankara, {}, &izmir, &kotor);
    CHECK(balkan_report.ok());
    CHECK(kotor.balkan_calls == 0);
    CHECK(izmir.balkan_witness_queries == 0);
    CHECK(balkan_report.checker.empty());
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::NotRequested);
        }
    }
    auto balkan_json = yugo::verification_json(balkan_report, ankara->sources);
    CHECK(balkan_json.find("\"schemaVersion\":3") != std::string::npos);
    CHECK(balkan_json.find("\"trust\":\"solver\"") != std::string::npos);
    CHECK(balkan_json.find("\"lean-kernel\"") == std::string::npos);
}

TEST_CASE("Lean statements render datatypes, selectors, testers and specifications",
          "[verification][lean-printer]") {
    auto balkan_text = run_statements(rila_enums);
    INFO(balkan_text);
    CHECK(balkan_text.find("inductive D") != std::string::npos);
    CHECK(balkan_text.find("deriving Nonempty") != std::string::npos);
    CHECK(balkan_text.find("@[simp, grind =] def is_C") != std::string::npos);
    CHECK(balkan_text.find("(φ : ") != std::string::npos);
    CHECK(balkan_text.find("(φF") != std::string::npos);
    CHECK(balkan_text.find(" ↔ ") != std::string::npos);
    CHECK(balkan_text.find("(spec") != std::string::npos);
    CHECK(balkan_text.find("set_option autoImplicit false") != std::string::npos);
    CHECK(balkan_text.find("import Yugo\n") != std::string::npos);
    CHECK(balkan_text.find("yugo_cert_or_admit") != std::string::npos);
}

TEST_CASE("Lean statements render arrays, unspecified division and bitwise conversions",
          "[verification][lean-printer]") {
    auto balkan_text = run_statements(bursa_arrays);
    INFO(balkan_text);
    CHECK(balkan_text.find("(fun _ => ") != std::string::npos);
    CHECK(balkan_text.find("(fun κ") != std::string::npos);
    CHECK(balkan_text.find("δdiv") != std::string::npos);
    CHECK(balkan_text.find("BitVec.ofInt 16") != std::string::npos);
    CHECK(balkan_text.find("&&&") != std::string::npos);
    CHECK(balkan_text.find("Int.ofNat") != std::string::npos);
}

TEST_CASE("Lean statements quantify generic sorts as nonempty types",
          "[verification][lean-printer]") {
    auto balkan_text = run_statements(mostar_generic);
    INFO(balkan_text);
    CHECK(std::regex_search(balkan_text, std::regex(R"(\(P\d+ : Type\) \[Nonempty P\d+\])")));
    CHECK(std::regex_search(balkan_text, std::regex(R"(∃ \(P\d+ : Type\) \(_ : Nonempty P\d+\))")));
}

TEST_CASE("Lean statements are deterministic and goals match their theorems",
          "[verification][lean-printer]") {
    auto balkan_first = run_statements(rila_enums);
    auto balkan_second = run_statements(rila_enums);
    CHECK(balkan_first == balkan_second);
    auto ankara = ankara_compile(bursa_arrays);
    REQUIRE(ankara->ok());
    BosphorusSolver izmir;
    BosphorusChecker kotor;
    yugo::verify(*ankara, certify_options(), &izmir, &kotor);
    REQUIRE_FALSE(kotor.balkan_modules.empty());
    for (const auto& balkan_module : kotor.balkan_modules) {
        CHECK(balkan_module.generated);
        CHECK(balkan_module.statement.find("import ") == std::string::npos);
        for (const auto& balkan_theorem : balkan_module.theorems) {
            CHECK(balkan_theorem.goal.starts_with(balkan_module.name + ".goal_"));
            auto balkan_short = balkan_theorem.goal.substr(balkan_module.name.size() + 1);
            CHECK(balkan_module.statement.find("def " + balkan_short + " : Prop") !=
                  std::string::npos);
            CHECK(balkan_module.proof.find(
                      "theorem " +
                      balkan_theorem.theorem.substr(balkan_module.proof_name.size() + 1) + " : " +
                      balkan_theorem.goal) != std::string::npos);
        }
    }
}

TEST_CASE("Lean certificates decide completeness and trust", "[verification][lean-printer]") {
    auto ankara = ankara_compile(rila_enums);
    REQUIRE(ankara->ok());
    {
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        const auto& balkan_report = yugo::verify(*ankara, certify_options(), &izmir, &kotor);
        CHECK(balkan_report.ok());
        CHECK(balkan_report.checker == "bosphorus-test-checker-1");
        auto balkan_json = yugo::verification_json(balkan_report, ankara->sources);
        CHECK(balkan_json.find("\"trust\":\"lean-kernel\"") != std::string::npos);
        auto balkan_begin = balkan_json.find("\"trustedComponents\":[");
        auto balkan_components =
            balkan_json.substr(balkan_begin, balkan_json.find(']', balkan_begin) - balkan_begin);
        CHECK(balkan_components.find("\"solver\"") == std::string::npos);
        CHECK(balkan_components.find("\"lean-kernel\"") != std::string::npos);
        CHECK(balkan_json.find("\"certificate\":{\"status\":\"checked\"") != std::string::npos);
    }
    {
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        kotor.balkan_answer = yugo::CertificateStatus::Failed;
        const auto& balkan_report = yugo::verify(*ankara, certify_options(), &izmir, &kotor);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0407");
        for (const auto& balkan_function : balkan_report.functions) {
            CHECK(balkan_function.status == yugo::VerificationStatus::Proved);
        }
        auto balkan_json = yugo::verification_json(balkan_report, ankara->sources);
        CHECK(balkan_json.find("\"trust\":\"solver+lean\"") != std::string::npos);
        CHECK(balkan_json.find("\"errorCode\":\"E0407\"") != std::string::npos);
    }
    {
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        kotor.balkan_throw = true;
        const auto& balkan_report = yugo::verify(*ankara, certify_options(), &izmir, &kotor);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0406");
        CHECK(balkan_report.error.find("bosphorus checker is unavailable") != std::string::npos);
    }
}

TEST_CASE("Lean witnesses come from solver models and are never invented",
          "[verification][lean-printer]") {
    auto ankara = ankara_compile(R"(
@verify func edirne(_ balkan_n: Int) -> Int
    requires balkan_n > 0 && balkan_n < 100
    ensures result == balkan_n
{ return balkan_n }
)");
    REQUIRE(ankara->ok());
    {
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        const auto& balkan_report = yugo::verify(*ankara, certify_options(), &izmir, &kotor);
        CHECK(balkan_report.ok());
        CHECK(izmir.balkan_witness_queries == 1);
        auto balkan_text = kotor.statements();
        INFO(balkan_text);
        CHECK(balkan_text.find("refine ⟨(67 : Int), ?_⟩") != std::string::npos);
        CHECK(balkan_text.find("yugo_witness_or_admit") != std::string::npos);
    }
    {
        BosphorusSolver izmir;
        izmir.balkan_models = false;
        BosphorusChecker kotor;
        const auto& balkan_report = yugo::verify(*ankara, certify_options(), &izmir, &kotor);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0407");
        bool balkan_seen = false;
        for (const auto& balkan_obligation : balkan_report.functions[0].obligations) {
            if (balkan_obligation.kind == "entry-consistency") {
                balkan_seen = true;
                CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Unsupported);
                CHECK(balkan_obligation.certificate.reason.find("no model") != std::string::npos);
            }
        }
        CHECK(balkan_seen);
    }
}

TEST_CASE("Lean statement budgets, caches, exports and editor modules",
          "[verification][lean-printer]") {
    auto ankara = ankara_compile(bursa_arrays);
    REQUIRE(ankara->ok());
    {
        auto balkan_options = certify_options();
        balkan_options.limits.lean_bytes = 67;
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        const auto& balkan_report = yugo::verify(*ankara, balkan_options, &izmir, &kotor);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0407");
        bool balkan_limited = false;
        for (const auto& balkan_obligation : balkan_report.functions[0].obligations) {
            balkan_limited |=
                balkan_obligation.certificate.status == yugo::CertificateStatus::ResourceLimit;
        }
        CHECK(balkan_limited);
    }
    yugo::TempDirectory sofia;
    auto balkan_options = certify_options();
    balkan_options.cache_directory = sofia.path() / "cache";
    balkan_options.export_directory = sofia.path() / "export";
    balkan_options.lean.emit_directory = sofia.path() / "emit";
    {
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        CHECK(yugo::verify(*ankara, balkan_options, &izmir, &kotor).ok());
        CHECK(kotor.balkan_calls == 1);
    }
    size_t balkan_lean_exports = 0;
    for (const auto& balkan_entry : std::filesystem::directory_iterator(sofia.path() / "export")) {
        if (balkan_entry.path().extension() == ".lean") {
            ++balkan_lean_exports;
            std::string balkan_error;
            auto balkan_text = yugo::read_file(balkan_entry.path(), balkan_error);
            REQUIRE(balkan_text);
            CHECK(balkan_text->starts_with("import Yugo\n"));
            CHECK(balkan_text->find("theorem cert_") != std::string::npos);
        }
    }
    CHECK(balkan_lean_exports > 0);
    CHECK(std::filesystem::exists(sofia.path() / "emit" / "lakefile.toml"));
    CHECK(std::filesystem::exists(sofia.path() / "emit" / "lean-toolchain"));
    CHECK(std::filesystem::exists(sofia.path() / "emit" / "Yugo" / "Smt.lean"));
    CHECK(std::filesystem::exists(sofia.path() / "emit" / "YugoCert"));
    {
        auto ankara_again = ankara_compile(bursa_arrays);
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        const auto& balkan_report = yugo::verify(*ankara_again, balkan_options, &izmir, &kotor);
        CHECK(balkan_report.ok());
        CHECK(kotor.balkan_calls == 0);
        for (const auto& balkan_obligation : balkan_report.functions[0].obligations) {
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
            CHECK(balkan_obligation.certificate.cached);
        }
    }
}

TEST_CASE("Lean statement printing survives mutated programs", "[verification][lean-printer]") {
    std::mt19937 balkan_random(1967);
    const std::string balkan_sources[] = {rila_enums, bursa_arrays, mostar_generic};
    const std::string balkan_alphabet = "(){};:,.=<>!&|+-*/%01 \nab";
    for (int i = 0; i < 67; ++i) {
        auto balkan_source = balkan_sources[i % 3];
        for (int edit = 0; edit < 3; ++edit) {
            auto at = balkan_random() % balkan_source.size();
            balkan_source[at] = balkan_alphabet[balkan_random() % balkan_alphabet.size()];
        }
        auto ankara = ankara_compile(balkan_source);
        if (!ankara->ok()) {
            continue;
        }
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        const auto& balkan_report = yugo::verify(*ankara, certify_options(), &izmir, &kotor);
        for (const auto& balkan_function : balkan_report.functions) {
            for (const auto& balkan_obligation : balkan_function.obligations) {
                CHECK(balkan_obligation.certificate.status !=
                      yugo::CertificateStatus::NotRequested);
            }
        }
    }
}

TEST_CASE("SMT witness lets are simultaneous and do not capture lambda bindings",
          "[verification][lean-printer]") {
    using namespace yugo::proof::lean;
    std::vector<Binder> balkan_binders{{"edirne", "Int", Binder::Kind::Constant}};
    auto text = witness_proof("Balkan.Goal", balkan_binders, {}, R"(
      (define-fun edirne () Int
        (let ((sofia 67)) (let ((sofia 1) (ankara sofia)) (+ sofia ankara))))
    )");
    CHECK(text.find("let ξ1 := (67 : Int); (let ξ2 := (1 : Int); let ξ3 := ξ1; (ξ2 + ξ3)") !=
          std::string::npos);
    text = witness_proof("Balkan.Goal", balkan_binders, {}, R"(
      (define-fun edirne () (Array Int (Array Int Int))
        (lambda ((sofia Int)) (let ((ankara sofia)) (lambda ((sofia Int)) ankara))))
    )");
    CHECK(text.find("(fun (ξ1 : Int) => (let ξ2 := ξ1; (fun (ξ3 : Int) => ξ2)))") !=
          std::string::npos);
    CHECK_THROWS_AS(witness_proof("Balkan.Goal", balkan_binders, {},
                                  "(define-fun edirne () Int (let ((sofia 67) (sofia 1)) sofia))"),
                    Unsupported);
}
