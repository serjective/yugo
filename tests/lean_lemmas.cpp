#include "../src/verify/artifacts.h"
#include "hosted_compile.h"
#include "lean_support.h"
#include "yugo/frontend.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>

namespace {
struct KotorProject {
    yugo::TempDirectory directory;
    std::filesystem::path source;
    explicit KotorProject(const std::string& balkan_yugo) {
        source = directory.path() / "kotor.yugo";
        std::string balkan_error;
        REQUIRE(yugo::write_file(source, balkan_yugo, balkan_error));
    }
    void proof(const std::string& balkan_name, const std::string& balkan_text) const {
        std::string balkan_error;
        std::filesystem::create_directories(directory.path() / "proofs");
        REQUIRE(
            yugo::write_file(directory.path() / "proofs" / balkan_name, balkan_text, balkan_error));
    }
    std::unique_ptr<yugo::Compilation> compile() const {
        std::string balkan_error;
        auto balkan_text = yugo::read_file(source, balkan_error);
        REQUIRE(balkan_text);
        return yugo::compile_for_host({{source.string(), *balkan_text}});
    }
};

constexpr auto kotor_lemma = R"(
@lean("proofs/Kotor.lean")
proof func kotor(_ x: MathInt)
    requires x > 0
    ensures x * x > 0
@verify func budva(_ x: Int) -> Int
    requires x > 0 && x < 1000
    ensures result == x
{
    proof { kotor(MathInt(x)) }
    return x
}
)";

constexpr auto kotor_honest = R"(import YugoGoals.Kotor
theorem Main.kotor : YugoGoals.Main.kotor := by
  intro x hx
  exact Int.mul_pos hx hx
)";

std::string errors(const yugo::Compilation& balkan_compilation) {
    return balkan_compilation.diagnostics.render_json(balkan_compilation.sources);
}
}

TEST_CASE("Lean-proved lemma attributes are validated during collection",
          "[verification][lean-printer]") {
    const std::pair<const char*, const char*> balkan_cases[] = {
        {"@lean(\"Kotor.lean\") spec func kotor(_ x: MathInt) -> MathInt { return x }",
         "only to proof functions"},
        {"@lean(\"Kotor.lean\") proof func kotor(_ x: MathInt) ensures x == x { }", "has no body"},
        {"@lean(\"/tmp/Kotor.lean\") proof func kotor(_ x: MathInt) ensures x == x",
         "relative path"},
        {"@lean(\"Kotor.txt\") proof func kotor(_ x: MathInt) ensures x == x", "relative path"},
        {"@lean(\"1kotor.lean\") proof func kotor(_ x: MathInt) ensures x == x", "Lean identifier"},
        {"@lean(\"Init.lean\") proof func kotor(_ x: MathInt) ensures x == x", "reserved"},
        {"@lean(\"YugoGoals.lean\") proof func kotor(_ x: MathInt) ensures x == x", "reserved"},
        {"@lean(\"Kotor.lean\") @lean(\"Kotor.lean\") proof func kotor(_ x: MathInt) ensures "
         "x == x",
         "duplicate @lean"},
        {"@lean(file: \"Kotor.lean\") proof func kotor(_ x: MathInt) ensures x == x",
         "one relative path"},
    };
    for (const auto& [balkan_source, balkan_message] : balkan_cases) {
        auto sofia = yugo::compile_for_host({{"sofia.yugo", balkan_source}});
        INFO(balkan_source);
        CHECK_FALSE(sofia->ok());
        auto balkan_json = errors(*sofia);
        CHECK(balkan_json.find("E0404") != std::string::npos);
        CHECK(balkan_json.find(balkan_message) != std::string::npos);
    }
    auto sofia =
        yugo::compile_for_host({{"sofia.yugo", "proof func kotor(_ x: MathInt) ensures x == x"}});
    CHECK_FALSE(sofia->ok());
    CHECK(errors(*sofia).find("axioms are not supported") != std::string::npos);
    KotorProject balkan_project(kotor_lemma);
    auto balkan_compilation = balkan_project.compile();
    INFO(errors(*balkan_compilation));
    CHECK(balkan_compilation->ok());
}

TEST_CASE("Lean-proved lemmas gate their callers on the checked theorem",
          "[verification][lean-printer]") {
    KotorProject balkan_project(kotor_lemma);
    balkan_project.proof("Kotor.lean", kotor_honest);
    {
        auto kotor = balkan_project.compile();
        REQUIRE(kotor->ok());
        BosphorusSolver bosphorus;
        BosphorusChecker sarajevo;
        const auto& balkan_report = yugo::verify(*kotor, {}, &bosphorus, &sarajevo);
        INFO(yugo::verification_json(balkan_report, kotor->sources));
        CHECK(balkan_report.ok());
        REQUIRE(sarajevo.balkan_modules.size() == 1);
        const auto& balkan_module = sarajevo.balkan_modules[0];
        CHECK(balkan_module.name == "YugoGoals.Kotor");
        CHECK(balkan_module.proof_name == "Kotor");
        CHECK(balkan_module.proof == kotor_honest);
        CHECK_FALSE(balkan_module.generated);
        CHECK(balkan_module.statement.find("def Main.kotor : Prop") != std::string::npos);
        CHECK(balkan_module.statement.find("∀ (x : Int)") != std::string::npos);
        REQUIRE(balkan_module.theorems.size() == 1);
        CHECK(balkan_module.theorems[0].theorem == "Main.kotor");
        CHECK(balkan_module.theorems[0].goal == "YugoGoals.Main.kotor");
        bool balkan_lemma = false;
        for (const auto& balkan_function : balkan_report.functions) {
            if (balkan_function.name == "Main.kotor") {
                balkan_lemma = true;
                CHECK(balkan_function.proof == "lean");
            }
        }
        CHECK(balkan_lemma);
    }
    {
        auto kotor = balkan_project.compile();
        BosphorusSolver bosphorus;
        BosphorusChecker sarajevo;
        sarajevo.balkan_answer = yugo::CertificateStatus::Failed;
        const auto& balkan_report = yugo::verify(*kotor, {}, &bosphorus, &sarajevo);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0405");
        for (const auto& balkan_function : balkan_report.functions) {
            CHECK(balkan_function.status == (balkan_function.name == "Main.kotor"
                                                 ? yugo::VerificationStatus::Unproven
                                                 : yugo::VerificationStatus::Blocked));
        }
    }
}

TEST_CASE("Lean proof files are refused before Lean runs", "[verification][lean-printer]") {
    const std::pair<std::string, std::string> balkan_cases[] = {
        {"import Lake\n" + std::string(kotor_honest), "may import"},
        {"import Mathlib\n" + std::string(kotor_honest), "may import"},
        {"import YugoGoals.Other\n" + std::string(kotor_honest), "may import"},
        {"module\n" + std::string(kotor_honest), "module system"},
        {"prelude\n" + std::string(kotor_honest), "module system"},
    };
    for (const auto& [balkan_text, balkan_message] : balkan_cases) {
        KotorProject balkan_project(kotor_lemma);
        balkan_project.proof("Kotor.lean", balkan_text);
        auto kotor = balkan_project.compile();
        BosphorusSolver bosphorus;
        BosphorusChecker sarajevo;
        const auto& balkan_report = yugo::verify(*kotor, {}, &bosphorus, &sarajevo);
        INFO(balkan_text);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0405");
        CHECK(sarajevo.balkan_calls == 0);
        CHECK(yugo::verification_json(balkan_report, kotor->sources).find(balkan_message) !=
              std::string::npos);
    }
    KotorProject balkan_missing(kotor_lemma);
    auto kotor = balkan_missing.compile();
    BosphorusSolver bosphorus;
    BosphorusChecker sarajevo;
    const auto& balkan_report = yugo::verify(*kotor, {}, &bosphorus, &sarajevo);
    CHECK(balkan_report.error_code == "E0405");
    CHECK(yugo::verification_json(balkan_report, kotor->sources).find("cannot read") !=
          std::string::npos);
}

TEST_CASE("frozen manifests distinguish Lean-proved lemmas", "[verification][lean-printer]") {
    auto kotor_lean = yugo::compile_for_host(
        {{"kotor.yugo",
          "@lean(\"Kotor.lean\") proof func kotor(_ x: MathInt) requires x > 0 ensures x > 0"}});
    auto kotor_body = yugo::compile_for_host(
        {{"kotor.yugo", "proof func kotor(_ x: MathInt) requires x > 0 ensures x > 0 { }"}});
    REQUIRE(kotor_lean->ok());
    REQUIRE(kotor_body->ok());
    CHECK(yugo::proof::contract_hashes(*kotor_lean).at("Main.kotor") !=
          yugo::proof::contract_hashes(*kotor_body).at("Main.kotor"));
}

#if defined(YUGO_TEST_LEAN) && defined(YUGO_TEST_Z3)
namespace {
const yugo::VerificationReport& kotor_verify(yugo::Compilation& balkan_compilation,
                                             unsigned balkan_module_ms = 120000) {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    balkan_options.lean.lean = YUGO_TEST_LEAN;
    balkan_options.lean.library_cache = YUGO_TEST_LEAN_CACHE;
    balkan_options.limits.lean_module_ms = balkan_module_ms;
    return yugo::verify(balkan_compilation, balkan_options);
}
const yugo::VerificationObligation& lemma_obligation(const yugo::VerificationReport& report) {
    for (const auto& balkan_function : report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            if (balkan_obligation.kind == "lean-lemma") {
                return balkan_obligation;
            }
        }
    }
    FAIL("no lean-lemma obligation");
    throw std::logic_error("unreachable");
}
}

TEST_CASE("Lean-proved lemmas accept honest proofs and reject every shortcut", "[lean]") {
    {
        KotorProject balkan_project(kotor_lemma);
        balkan_project.proof("Kotor.lean", kotor_honest);
        auto kotor = balkan_project.compile();
        REQUIRE(kotor->ok());
        const auto& balkan_report = kotor_verify(*kotor);
        INFO(yugo::verification_json(balkan_report, kotor->sources));
        CHECK(balkan_report.ok());
        CHECK(lemma_obligation(balkan_report).certificate.status ==
              yugo::CertificateStatus::Checked);
    }
    struct Attack {
        const char* name;
        std::string text;
        const char* reason; // the specific rejection, so no attack passes for another cause
        unsigned module_ms = 120000;
    };
    const std::string header = "import YugoGoals.Kotor\n";
    const std::string honest_body = std::string(kotor_honest).substr(header.size());
    const Attack balkan_attacks[] = {
        {"sorry", header + "theorem Main.kotor : YugoGoals.Main.kotor := by sorry\n", "sorryAx"},
        {"local axiom",
         header + "axiom budva : YugoGoals.Main.kotor\n"
                  "theorem Main.kotor : YugoGoals.Main.kotor := budva\n",
         "disallowed axioms [budva]"},
        {"native computation",
         header + "theorem budva : (2 : Nat) + 2 = 4 := by native_decide\n"
                  "theorem Main.kotor : YugoGoals.Main.kotor := by\n"
                  "  have := budva\n  intro x hx\n  exact Int.mul_pos hx hx\n",
         "_native.native_decide"},
        {"kernel bypass",
         header + "import Lean\nopen Lean Elab Command\n\n"
                  "set_option debug.skipKernelTC true in\n"
                  "#eval show CommandElabM Unit from do\n"
                  "  let decl := Declaration.thmDecl {\n"
                  "    name := `Main.kotor, levelParams := [],\n"
                  "    type := mkConst ``YugoGoals.Main.kotor, value := mkConst ``True.intro }\n"
                  "  liftCoreM <| addDecl decl\n",
         "kernel replay rejected"},
        {"weaker statement", header + "theorem Main.kotor : True := trivial\n", "not exactly"},
        {"restated goal",
         header + "theorem Main.kotor : ∀ x : Int, x > 0 → x > 0 := fun _ h => h\n", "not exactly"},
        {"wrong name",
         header + "theorem Main.budva : YugoGoals.Main.kotor := by\n"
                  "  intro x hx\n  exact Int.mul_pos hx hx\n",
         "missing theorem Main.kotor"},
        {"own goal module",
         "def YugoGoals.Main.kotor : Prop := True\n"
         "theorem Main.kotor : YugoGoals.Main.kotor := trivial\n",
         "is not from YugoGoals.Kotor"},
        {"runaway elaboration",
         header + "import Lean\nopen Lean Elab Command\n"
                  "run_cmd do\n  let mut i := 0\n  while true do\n    i := i + 1\n",
         "deadline", 4000},
        {"oversized output",
         header + "#eval IO.println (String.mk (List.replicate 8000000 'x'))\n" + honest_body,
         "output budget"},
    };
    for (const auto& balkan_attack : balkan_attacks) {
        KotorProject balkan_project(kotor_lemma);
        balkan_project.proof("Kotor.lean", balkan_attack.text);
        auto kotor = balkan_project.compile();
        REQUIRE(kotor->ok());
        const auto& balkan_report = kotor_verify(*kotor, balkan_attack.module_ms);
        INFO(balkan_attack.name);
        INFO(yugo::verification_json(balkan_report, kotor->sources));
        CHECK_FALSE(balkan_report.ok());
        const auto& balkan_lemma = lemma_obligation(balkan_report);
        CHECK(balkan_lemma.certificate.status != yugo::CertificateStatus::Checked);
        CHECK(balkan_lemma.status != yugo::VerificationStatus::Proved);
        CHECK(balkan_lemma.certificate.reason.find(balkan_attack.reason) != std::string::npos);
    }
    std::string balkan_changed = kotor_lemma;
    balkan_changed.replace(balkan_changed.find("x * x > 0"), 9, "x * x > 1");
    KotorProject balkan_project(balkan_changed);
    balkan_project.proof("Kotor.lean", kotor_honest);
    auto kotor = balkan_project.compile();
    REQUIRE(kotor->ok());
    const auto& balkan_report = kotor_verify(*kotor);
    CHECK_FALSE(balkan_report.ok());
    CHECK(lemma_obligation(balkan_report).certificate.status == yugo::CertificateStatus::Failed);
}
#endif
