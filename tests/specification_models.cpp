#include "hol4_support.h"
#include "hosted_compile.h"
#include "lean_support.h"
#include "yugo/format.h"
#include "yugo/frontend.h"
#include "yugo/ide.h"
#include "yugo/models.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <map>

namespace {
constexpr auto vardar_model = R"(
struct VardarCpu {
    var a: u8
    var b: u8
    var zero: Bool
}
spec model Vardar {
    state {
        a: u8
        b: u8
        zero: Bool
    }
    operation inc() {
        let edirne = before.a &+ 1
        next a = edirne
        next zero = edirne == 0
        preserve b
    }
}
spec refinement VardarBinding: Vardar {
    state(_ cpu: VardarCpu) {
        a = cpu.a
        b = cpu.b
        zero = cpu.zero
    }
    bind vardar_inc to inc() state cpu modifies cpu
}
func vardar_inc(_ cpu: inout VardarCpu) {
    cpu.a = cpu.a &+ 1
    cpu.zero = cpu.a == 0
}
)";
std::unique_ptr<yugo::Compilation> sarajevo_model(std::string source) {
    return yugo::compile_for_host({{"sarajevo.yugo", std::move(source)}});
}
std::string izmir_errors(const yugo::Compilation& compilation) {
    return compilation.diagnostics.render_json(compilation.sources);
}
std::string mostar_replace(std::string text, std::string_view from, std::string_view to) {
    auto position = text.find(from);
    REQUIRE(position != std::string::npos);
    text.replace(position, from.size(), to);
    return text;
}
std::string vardar_trace_model() {
    auto source = mostar_replace(vardar_model, "operation inc()", "operation inc(_ event: u8)");
    source = mostar_replace(source, "to inc()", "to inc(event)");
    source = mostar_replace(source, "state cpu modifies cpu",
                            "state cpu modifies cpu\n    trace vardar_inc");
    return mostar_replace(source, "func vardar_inc(_ cpu: inout VardarCpu)",
                          "func vardar_inc(_ cpu: inout VardarCpu, _ event: u8)");
}
constexpr auto balkan_goals = R"((* Reviewed goal: the DSL increment wraps a and keeps b. *)
open HolKernel Parse boolLib bossLib wordsTheory ModelsTheory;
val _ = new_theory "BalkanGoals";
val belgrade_agrees_def = Define `belgrade_agrees <=>
  !before after (event : word8).
    ym_Main_2eVardar_2einc before after event ==>
    ym_Main_2eVardar_2eState_field_a after = ym_Main_2eVardar_2eState_field_a before + 1w /\
    ym_Main_2eVardar_2eState_field_b after = ym_Main_2eVardar_2eState_field_b before`;
val _ = export_theory ();
)";
constexpr auto balkan_proofs =
    R"(open HolKernel Parse boolLib bossLib ModelsTheory RefinementsTheory BalkanGoalsTheory;
val _ = new_theory "Balkan";
(* Theorem ohrid_commented: not a declaration. *)
Theorem belgrade_model_agrees:
  belgrade_agrees
Proof
  rw [belgrade_agrees_def, ym_Main_2eVardar_2einc_def]
QED
Theorem belgrade_step:
  ym_Main_2eVardarBinding_2evardar_5finc_goal
Proof
  ACCEPT_TAC ym_Main_2eVardarBinding_2evardar_5finc_refines
QED
val _ = export_theory ();
)";
constexpr auto kotor_proofs = R"(open HolKernel Parse boolLib bossLib BalkanGoalsTheory;
val _ = new_theory "Kotor";
val kotor_agrees = store_thm ("kotor_agrees", ``T``, simp []);
val _ = export_theory ();
)";
void balkan_write(const std::filesystem::path& directory) {
    std::string error;
    for (const auto& [name, text] :
         {std::pair{"BalkanGoalsScript.sml", balkan_goals},
          std::pair{"BalkanScript.sml", balkan_proofs}, std::pair{"KotorScript.sml", kotor_proofs},
          std::pair{"OhridScript.sml", "(* An unrelated sibling: never staged. *)\n"},
          std::pair{"Balkan.lean", "theorem belgrade : True := trivial\n"}}) {
        REQUIRE(yugo::write_file(directory / name, text, error));
    }
}
}

TEST_CASE("model metadata is lazy and logical declarations do not create native functions",
          "[verification][spec-models]") {
    auto belgrade = sarajevo_model("func belgrade() -> Int { return 67 }");
    REQUIRE(belgrade->ok());
    CHECK_FALSE(belgrade->models);
    CHECK(belgrade->proofs.records.empty());
    auto sarajevo = sarajevo_model(vardar_model);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    REQUIRE(sarajevo->models);
    CHECK(sarajevo->models->models.size() == 2);
    CHECK(sarajevo->models->operations.size() == 2);
    CHECK(sarajevo->models->refinements.size() == 2);
    CHECK(sarajevo->semantics.functions.size() == 2);
    REQUIRE(sarajevo->proofs.names.contains("Main.vardar_inc"));
    auto skopje = sarajevo->proofs.names.at("Main.vardar_inc");
    CHECK(sarajevo->proofs.functions[skopje.value].postconditions.size() == 3);
    CHECK(
        yugo::proof::validate(sarajevo->proofs, sarajevo->semantics.types, sarajevo->diagnostics));
}

TEST_CASE("model field coverage rejects omissions duplicates and cyclic updates",
          "[verification][spec-models][diagnostics]") {
    for (auto sarajevo_source :
         {mostar_replace(vardar_model, "preserve b", ""),
          mostar_replace(vardar_model, "preserve b", "preserve b, a"),
          mostar_replace(vardar_model, "preserve b", "preserve nis"),
          mostar_replace(vardar_model, "next a = edirne", "next a = after.a"),
          mostar_replace(vardar_model, "b = cpu.b", ""),
          mostar_replace(vardar_model, "b = cpu.b", "a = cpu.a"),
          mostar_replace(vardar_model, "bind vardar_inc", "bind skopje_missing"),
          mostar_replace(vardar_model, "to inc()", "to skopje_missing()")}) {
        auto sarajevo = sarajevo_model(sarajevo_source);
        INFO(sarajevo_source);
        INFO(izmir_errors(*sarajevo));
        CHECK_FALSE(sarajevo->ok());
        CHECK(sarajevo->recovery_stopped.empty());
    }
}

TEST_CASE("model coverage is checked on every conditional path",
          "[verification][spec-models][diagnostics]") {
    auto sarajevo_source = mostar_replace(vardar_model, "preserve b", R"(
        if before.a == 0 {
            preserve b
        } else {
            next b = before.b
        }
    )");
    auto sarajevo = sarajevo_model(sarajevo_source);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    auto edirne = sarajevo_model(mostar_replace(sarajevo_source, "next b = before.b", ""));
    CHECK_FALSE(edirne->ok());
    CHECK(izmir_errors(*edirne).find("E0418") != std::string::npos);
}

TEST_CASE("model state admits mathematical and sequence fields without runtime layouts",
          "[verification][spec-models]") {
    auto sarajevo = sarajevo_model(R"(
spec model Drina {
    state {
        count: MathInt
        values: Seq<u8>
    }
    operation same() {
        preserve count, values
    }
}

func edirne() -> Int { return 67 }
)");
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    CHECK(sarajevo->semantics.functions.size() == 2);
    CHECK(
        yugo::proof::validate(sarajevo->proofs, sarajevo->semantics.types, sarajevo->diagnostics));
}

TEST_CASE("model relational returns constrain scalar and record results",
          "[verification][spec-models]") {
    const std::string edirne_source = R"(
struct EdirneRange { let start: Int; let end: Int }
spec model BalkanRange {
    operation bounds(_ value: Int) -> EdirneRange {
        return where result.start == value && result.end == value
    }
    operation scalar(_ value: Int) -> Int {
        return where result == value
        ensures result <= value
    }
}
spec refinement BalkanFunctions: BalkanRange {
    bind edirne_bounds to bounds(value)
    bind edirne_scalar to scalar(value)
}
func edirne_bounds(_ value: Int) -> EdirneRange {
    return EdirneRange(start: value, end: value)
}
func edirne_scalar(_ value: Int) -> Int { return value }
)";
    auto sarajevo = sarajevo_model(edirne_source);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    auto formatted = yugo::format::format_source("edirne.yugo", edirne_source);
    REQUIRE(formatted->ok());
    CHECK(formatted->text.find("\n        ensures result <= value\n") != std::string::npos);
    REQUIRE(sarajevo_model(formatted->text)->ok());
    auto again = yugo::format::format_source("edirne.yugo", formatted->text);
    REQUIRE(again->ok());
    CHECK(again->text == formatted->text);
    for (auto invalid :
         {mostar_replace(edirne_source, "return where result == value", "return result"),
          mostar_replace(edirne_source, "return where result == value", "return where value"),
          mostar_replace(edirne_source, "ensures result <= value", "return where result <= value"),
          mostar_replace(edirne_source, "-> Int {\n        return where",
                         "{\n        return where"),
          mostar_replace(
              edirne_source, "func edirne_scalar(_ value: Int) -> Int { return value }",
              "func edirne_scalar(_ value: Int) -> Int { return where result == value }")}) {
        auto skopje = sarajevo_model(invalid);
        CHECK_FALSE(skopje->ok());
        CHECK(skopje->recovery_stopped.empty());
    }
#ifdef YUGO_TEST_Z3
    yugo::VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    auto& report = yugo::verify(*sarajevo, options);
    INFO(yugo::verification_json(report, sarajevo->sources));
    REQUIRE(report.ok());
    auto skopje = sarajevo_model(mostar_replace(edirne_source, "end: value)", "end: 67)"));
    REQUIRE(skopje->ok());
    CHECK_FALSE(yugo::verify(*skopje, options).ok());
#endif
}

TEST_CASE("model dispatch composes exhaustive operation relations", "[verification][spec-models]") {
    auto source =
        mostar_replace(vardar_model, "spec model Vardar {",
                       "enum VardarInstruction { case inc; case same }\nspec model Vardar {");
    source = mostar_replace(source, "    operation inc() {", R"(
    operation step(_ instruction: VardarInstruction) {
        switch instruction {
        case .inc: apply inc()
        case .same: preserve a, b, zero
        }
    }
    operation inc() {
)");
    auto sarajevo = sarajevo_model(source);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    auto incomplete = sarajevo_model(mostar_replace(source, "case .same: preserve a, b, zero", ""));
    CHECK_FALSE(incomplete->ok());
    auto duplicate = sarajevo_model(mostar_replace(source, "case .same: preserve a, b, zero",
                                                   "case .inc: preserve a, b, zero"));
    CHECK_FALSE(duplicate->ok());
    auto cyclic = sarajevo_model(
        mostar_replace(source, "case .inc: apply inc()", "case .inc: apply step(instruction)"));
    CHECK_FALSE(cyclic->ok());
}

namespace {
constexpr auto edirne_outcomes = R"(
struct EdirneCell { var value: u8 }
spec model Edirne {
    state { value: u8 }
    operation try_set(_ incoming: u8) -> Bool {
        case true { next value = incoming }
        case false { preserve value }
    }
}
spec refinement EdirneBinding: Edirne {
    state(_ cell: EdirneCell) { value = cell.value }
    bind edirne_try_set to try_set(incoming) state cell modifies cell
}
func edirne_try_set(_ cell: inout EdirneCell, _ incoming: u8) -> Bool {
    if incoming == 67 { return false }
    cell.value = incoming
    return true
}
)";
}

TEST_CASE("model outcomes are explicit exhaustive disjunctions",
          "[verification][spec-models][diagnostics]") {
    auto sarajevo = sarajevo_model(edirne_outcomes);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    for (auto source :
         {mostar_replace(edirne_outcomes, "case false { preserve value }", ""),
          mostar_replace(edirne_outcomes, "case false", "case true"),
          mostar_replace(edirne_outcomes, "case false { preserve value }", "case false {}"),
          mostar_replace(edirne_outcomes, "-> Bool {\n        case",
                         "-> Bool requires after.value == 0 {\n        case")}) {
        auto skopje = sarajevo_model(source);
        INFO(izmir_errors(*skopje));
        CHECK_FALSE(skopje->ok());
    }
    CHECK(yugo::proof::verification_roots(*sarajevo, "Main.Edirne").size() == 4);
    CHECK(yugo::proof::verification_roots(*sarajevo, "Main.EdirneBinding").size() == 1);
    auto manifest = yugo::verification_manifest(*sarajevo, {"Main.EdirneBinding"});
    CHECK(manifest.find("\"schemaVersion\":2") != std::string::npos);
    CHECK(manifest.find("Main.EdirneBinding") != std::string::npos);
}

#ifdef YUGO_TEST_Z3
TEST_CASE("model failure outcomes reject mutation before returning failure",
          "[verification][spec-models]") {
    yugo::VerificationOptions edirne_options;
    edirne_options.solver = YUGO_TEST_Z3;
    edirne_options.only = {"Main.EdirneBinding"};
    auto sarajevo = sarajevo_model(edirne_outcomes);
    REQUIRE(sarajevo->ok());
    auto& report = yugo::verify(*sarajevo, edirne_options);
    INFO(yugo::verification_json(report, sarajevo->sources));
    REQUIRE(report.ok());
    auto skopje =
        sarajevo_model(mostar_replace(edirne_outcomes, "if incoming == 67 { return false }",
                                      "if incoming == 67 { cell.value = incoming; return false }"));
    REQUIRE(skopje->ok());
    CHECK_FALSE(yugo::verify(*skopje, edirne_options).ok());
}
TEST_CASE("model-generated contracts prove and reject incorrect implementations",
          "[verification][spec-models]") {
    yugo::VerificationOptions edirne_options;
    edirne_options.solver = YUGO_TEST_Z3;
    auto sarajevo = sarajevo_model(vardar_model);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    auto& vardar_report = yugo::verify(*sarajevo, edirne_options);
    INFO(yugo::verification_json(vardar_report, sarajevo->sources));
    REQUIRE(vardar_report.ok());
    auto skopje =
        sarajevo_model(mostar_replace(vardar_model, "cpu.zero = cpu.a == 0", "cpu.zero = false"));
    REQUIRE(skopje->ok());
    CHECK_FALSE(yugo::verify(*skopje, edirne_options).ok());
}

TEST_CASE("model domains do not silently inherit stronger implementation requirements",
          "[verification][spec-models]") {
    auto sarajevo = sarajevo_model(
        mostar_replace(vardar_model, "func vardar_inc(_ cpu: inout VardarCpu) {",
                       "func vardar_inc(_ cpu: inout VardarCpu) requires cpu.a < 67 {"));
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions edirne_options;
    edirne_options.solver = YUGO_TEST_Z3;
    auto& vardar_report = yugo::verify(*sarajevo, edirne_options);
    INFO(yugo::verification_json(vardar_report, sarajevo->sources));
    CHECK_FALSE(vardar_report.ok());
    bool belgrade_domain = false;
    for (const auto& skopje_function : vardar_report.functions) {
        for (const auto& skopje_obligation : skopje_function.obligations) {
            belgrade_domain |= skopje_obligation.kind == "model-domain" &&
                               skopje_obligation.status == yugo::VerificationStatus::Unproven;
        }
    }
    CHECK(belgrade_domain);
}
#endif

TEST_CASE("logical records and Result outcomes are typed and erased",
          "[verification][spec-models]") {
    auto sarajevo = sarajevo_model(R"(
spec model Balkan<T> {
    struct Parcel { let values: Seq<T>; let count: MathInt }
    predicate ordered(_ parcel: Parcel) { return parcel.count == parcel.values.count }
    operation pack(_ values: Seq<T>) -> Result<Parcel, Bool> {
        case .ok(let parcel) { ensures ordered(parcel) && parcel.values == values }
        case .err(let failed) { ensures failed }
    }
}
func edirne() -> Int { return 67 }
)");
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    CHECK(sarajevo->semantics.functions.size() == 2);
    CHECK_FALSE(sarajevo->proofs.enumerations.empty());
    CHECK(
        yugo::proof::validate(sarajevo->proofs, sarajevo->semantics.types, sarajevo->diagnostics));
    auto malformed = sarajevo->proofs;
    auto& fields = malformed.records.front().fields;
    REQUIRE_FALSE(fields.empty());
    fields.push_back(fields.front());
    yugo::Diagnostics errors;
    CHECK_FALSE(yugo::proof::validate(malformed, sarajevo->semantics.types, errors));
}

TEST_CASE("model bindings cannot widen an existing footprint", "[verification][spec-models]") {
    auto source =
        mostar_replace(vardar_model, "func vardar_inc(_ cpu: inout VardarCpu) {",
                       "func vardar_inc(_ cpu: inout VardarCpu) modifies cpu.a, cpu.zero {");
    auto sarajevo = sarajevo_model(source);
    CHECK_FALSE(sarajevo->ok());
    CHECK(izmir_errors(*sarajevo).find("E0417") != std::string::npos);
}

TEST_CASE("model formatting and source navigation preserve declarations",
          "[spec-models][ide][fmt]") {
    auto formatted = yugo::format::format_source("vardar.yugo", vardar_model);
    INFO(formatted->diagnostics.render_text(formatted->sources));
    REQUIRE(formatted->ok());
    auto again = yugo::format::format_source("vardar.yugo", formatted->text);
    REQUIRE(again->ok());
    CHECK(again->text == formatted->text);
    auto compiled = sarajevo_model(formatted->text);
    REQUIRE(compiled->ok());
    yugo::ide::Snapshot snapshot(std::move(compiled));
    auto file = snapshot.compilation().source_modules.at(1).files.at(0);
    for (const auto& [needle, offset, expected] :
         std::vector<std::tuple<std::string, size_t, std::string>>{
             {"to inc()", 3, "inc"},
             {"bind vardar_inc", 5, "vardar_inc"},
             {"preserve b", 9, "b"},
             {"VardarBinding: Vardar", 15, "Vardar"}}) {
        auto position = formatted->text.find(needle);
        REQUIRE(position != std::string::npos);
        auto occurrence = snapshot.occurrence_at(file, static_cast<uint32_t>(position + offset));
        INFO(needle);
        REQUIRE(occurrence);
        auto declaration = snapshot.definition(occurrence->symbol);
        REQUIRE(declaration);
        CHECK(snapshot.compilation().sources.text(*declaration) == expected);
        CHECK_FALSE(snapshot.references(occurrence->symbol).empty());
        CHECK_FALSE(snapshot.declaration_text(occurrence->symbol.declaration).empty());
    }
}

TEST_CASE("direct model proofs have exact goals and finite traces compose the checked step",
          "[verification][spec-models][lean-printer]") {
    auto source = mostar_replace(vardar_model, "operation inc()", "operation inc(_ event: u8)");
    source = mostar_replace(source, "to inc()", "to inc(event)");
    source = mostar_replace(source, "state cpu modifies cpu",
                            "state cpu modifies cpu\n    trace vardar_inc");
    source = mostar_replace(source, "func vardar_inc(_ cpu: inout VardarCpu)",
                            "func vardar_inc(_ cpu: inout VardarCpu, _ event: u8)");
    auto sarajevo = sarajevo_model(source);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions options;
    options.lean.refine = {"Main.VardarBinding"};
    BosphorusSolver solver;
    BosphorusChecker checker;
    const auto& report = yugo::verify(*sarajevo, options, &solver, &checker);
    INFO(yugo::verification_json(report, sarajevo->sources));
    REQUIRE(report.translation_error.empty());
    REQUIRE(report.refinements.size() == 2);
    CHECK(report.refinements[0].certificate.kind == "direct-refinement");
    CHECK(report.refinements[1].certificate.kind == "finite-trace");
    REQUIRE(checker.balkan_modules.size() == 1);
    CHECK(checker.balkan_modules[0].theorems[0].goal == report.refinements[0].goal);
    CHECK(checker.balkan_modules[0].theorems[1].goal == report.refinements[1].goal);
    CHECK(checker.balkan_modules[0].proof.find("induction program generalizing c") !=
          std::string::npos);
    auto unsupported =
        sarajevo_model(mostar_replace(source, "to inc(event)", "to inc(event &+ 1)"));
    CHECK_FALSE(unsupported->ok());
}

TEST_CASE("HOL4 model proofs state exact goals over the exported evaluator",
          "[verification][spec-models][proof-backends]") {
    auto sarajevo = sarajevo_model(vardar_trace_model());
    REQUIRE(sarajevo->ok());
    yugo::TempDirectory edirne;
    yugo::VerificationOptions options;
    options.proof.backend = yugo::proof::Backend::Hol4;
    options.proof.emit_directory = edirne.path() / "emit";
    options.hol4.executable = (edirne.path() / "missing-holmake").string();
    options.lean.refine = {"Main.VardarBinding"};
    BosphorusSolver solver;
    const auto& report = yugo::verify(*sarajevo, options, &solver);
    INFO(yugo::verification_json(report, sarajevo->sources));
    REQUIRE(report.translation_error.empty());
    REQUIRE(report.refinements.size() == 2);
    CHECK(report.refinements[0].certificate.kind == "direct-refinement");
    CHECK(report.refinements[0].goal == "Models.ym_Main_2eVardarBinding_2evardar_5finc_goal");
    CHECK(report.refinements[1].certificate.kind == "finite-trace");
    CHECK(report.refinements[1].goal == "Models.ym_Main_2eVardarBinding_2evardar_5finc_trace_goal");
    CHECK_FALSE(report.complete);
    for (const auto& refinement : report.refinements) {
        CHECK(refinement.certificate.status != yugo::CertificateStatus::Checked);
    }
    std::string error;
    auto models = yugo::read_file(edirne.path() / "emit/refinements/ModelsScript.sml", error);
    auto proofs = yugo::read_file(edirne.path() / "emit/refinements/RefinementsScript.sml", error);
    REQUIRE(models);
    REQUIRE(proofs);
    CHECK(models->find("ym_Main_2eVardarBinding_2evardar_5finc_goal <=>") != std::string::npos);
    CHECK(models->find("Datatype `ym_Main_2eVardar_2eState =") != std::string::npos);
    CHECK(models->find("_valid") != std::string::npos);
    CHECK(models->find("?final.") != std::string::npos);
    CHECK(proofs->find("yugo_claim 60000 \"ym_Main_2eVardarBinding_2evardar_5finc_refines\"") !=
          std::string::npos);
    CHECK(proofs->find("YugoExecTactics") != std::string::npos);
    CHECK(std::filesystem::exists(edirne.path() / "emit/build/hol4/generated/YugoExecTactics.sml"));
    CHECK(proofs->find("yugo_trace_tac") != std::string::npos);
    auto tactics =
        yugo::read_file(edirne.path() / "emit/build/hol4/generated/YugoExecTactics.sml", error);
    REQUIRE(tactics);
    CHECK(tactics->find("Induct_on `program`") != std::string::npos);
    CHECK(proofs->find("cheat") == std::string::npos);
    CHECK(std::filesystem::exists(edirne.path() / "emit/build/hol4/generated"));
    auto bursa = sarajevo_model(
        "spec func ohrid_same<T>(_ x: T) -> T { return x }\n" +
        mostar_replace(vardar_model, "next a = edirne", "next a = ohrid_same(edirne)"));
    INFO(izmir_errors(*bursa));
    REQUIRE(bursa->ok());
    BosphorusSolver kotor;
    const auto& rejected = yugo::verify(*bursa, options, &kotor);
    CHECK(rejected.error_code == "E0408");
    CHECK(rejected.translation_error.find("generic") != std::string::npos);
    CHECK(rejected.refinements.empty());
}

TEST_CASE("HOL4 theorem files stage the theories they open and claim declared theorems",
          "[verification][spec-models][proof-backends]") {
    yugo::TempDirectory edirne;
    balkan_write(edirne.path());
    auto sarajevo = sarajevo_model(vardar_trace_model());
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions options;
    options.proof.backend = yugo::proof::Backend::Hol4;
    options.proof.emit_directory = edirne.path() / "emit";
    options.hol4.executable = (edirne.path() / "missing-holmake").string();
    options.lean.refine = {"Main.VardarBinding"};
    options.lean.theorems = {edirne.path() / "BalkanScript.sml", edirne.path() / "Balkan.lean"};
    options.lean.agreements = {"Balkan.belgrade_model_agrees=BalkanGoals:belgrade_agrees",
                               "Balkan.izmir_missing=BalkanGoals:belgrade_agrees"};
    BosphorusSolver solver;
    const auto& report = yugo::verify(*sarajevo, options, &solver);
    INFO(yugo::verification_json(report, sarajevo->sources));
    REQUIRE(report.translation_error.empty());
    std::map<std::string, const yugo::LeanTheoremReport*> theorems;
    for (const auto& theorem : report.theorems) {
        theorems[theorem.name] = &theorem;
    }
    REQUIRE(theorems.contains("Balkan.belgrade_model_agrees"));
    REQUIRE(theorems.contains("Balkan.belgrade_step"));
    CHECK_FALSE(theorems.contains("Balkan.ohrid_commented"));
    CHECK(theorems["Balkan.belgrade_model_agrees"]->certificate.kind == "model-agreement");
    CHECK(theorems["Balkan.belgrade_model_agrees"]->goal == "BalkanGoals:belgrade_agrees");
    CHECK(theorems["Balkan.belgrade_step"]->goal.empty());
    REQUIRE(theorems.contains("Balkan.izmir_missing"));
    CHECK(theorems["Balkan.izmir_missing"]->certificate.reason.find("not declared") !=
          std::string::npos);
    bool lean_rejected = false;
    for (const auto& theorem : report.theorems) {
        lean_rejected |= theorem.file.ends_with("Balkan.lean") &&
                         theorem.certificate.reason.find("THEORYScript.sml") != std::string::npos;
        CHECK(theorem.certificate.status != yugo::CertificateStatus::Checked);
    }
    CHECK(lean_rejected);
    CHECK(std::filesystem::exists(edirne.path() / "emit/refinements/BalkanScript.sml"));
    CHECK(std::filesystem::exists(edirne.path() / "emit/refinements/BalkanGoalsScript.sml"));
    CHECK_FALSE(std::filesystem::exists(edirne.path() / "emit/refinements/OhridScript.sml"));
    options.lean.theorems.clear();
    auto bursa = sarajevo_model(vardar_trace_model());
    REQUIRE(bursa->ok());
    BosphorusSolver kotor;
    const auto& rejected = yugo::verify(*bursa, options, &kotor);
    CHECK(rejected.error_code == "E0408");
    CHECK(rejected.translation_error.find("theorem files") != std::string::npos);
}

TEST_CASE("HOL4 checks model refinements and rejects a disagreeing implementation",
          "[hol4][spec-models][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    auto source = vardar_trace_model();
    for (bool agrees : {true, false}) {
        auto program =
            agrees ? source : mostar_replace(source, "cpu.zero = cpu.a == 0", "cpu.zero = false");
        auto sarajevo = sarajevo_model(program);
        REQUIRE(sarajevo->ok());
        yugo::VerificationOptions options;
        options.proof.backend = yugo::proof::Backend::Hol4;
        options.hol4.executable = *tool;
        if (auto cache = hol4_test_cache()) {
            options.proof.library_cache = *cache;
        }
        options.lean.refine = {"Main.VardarBinding"};
        BosphorusSolver solver;
        const auto& report = yugo::verify(*sarajevo, options, &solver);
        INFO(yugo::verification_json(report, sarajevo->sources));
        REQUIRE(report.refinements.size() == 2);
        CHECK((report.refinements[0].certificate.status == yugo::CertificateStatus::Checked) ==
              agrees);
        CHECK((report.refinements[1].certificate.status == yugo::CertificateStatus::Checked) ==
              agrees);
        if (agrees) {
            CHECK(report.refinements[0].digest.size() == 64);
        }
    }
}

TEST_CASE("HOL4 refinement proofs split results chosen by conditionals",
          "[hol4][spec-models][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    auto sarajevo = sarajevo_model(R"(
struct StrugaCursor {
    var index: u64
    var cycle: Bool
}
spec func struga_next(_ index: u64, _ entries: u64) -> MathInt {
    if MathInt(index) + 1 == MathInt(entries) { return 0 }
    return MathInt(index) + 1
}
spec model Struga {
    state { index: u64; cycle: Bool }
    operation advance(_ entries: u64)
        requires entries >= 16 && entries <= 4096 && before.index < entries
    {
        next index where MathInt(after.index) == struga_next(before.index, entries)
        next cycle = before.cycle != (MathInt(before.index) + 1 == MathInt(entries))
    }
}
spec refinement StrugaRing: Struga {
    state(_ cursor: StrugaCursor) { index = cursor.index; cycle = cursor.cycle }
    bind struga_advance to advance(entries) state cursor modifies cursor
}
@verify
func struga_advance(_ cursor: inout StrugaCursor, _ entries: u64)
    requires entries >= 16 && entries <= 4096 && cursor.index < entries
    modifies cursor
{
    cursor.index += 1
    if cursor.index == entries {
        cursor.index = 0
        cursor.cycle = !cursor.cycle
    }
}
)");
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions options;
    options.proof.backend = yugo::proof::Backend::Hol4;
    options.hol4.executable = *tool;
    if (auto cache = hol4_test_cache()) {
        options.proof.library_cache = *cache;
    }
    options.lean.refine = {"Main.StrugaRing"};
    BosphorusSolver solver;
    const auto& report = yugo::verify(*sarajevo, options, &solver);
    INFO(yugo::verification_json(report, sarajevo->sources));
    REQUIRE(report.refinements.size() == 1);
    CHECK(report.refinements[0].certificate.status == yugo::CertificateStatus::Checked);
}

TEST_CASE("HOL4 theorem files check model agreements against reviewed goals",
          "[hol4][spec-models][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    yugo::TempDirectory edirne;
    balkan_write(edirne.path());
    auto sarajevo = sarajevo_model(vardar_trace_model());
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions options;
    options.proof.backend = yugo::proof::Backend::Hol4;
    options.hol4.executable = *tool;
    if (auto cache = hol4_test_cache()) {
        options.proof.library_cache = *cache;
    }
    options.lean.refine = {"Main.VardarBinding"};
    options.lean.theorems = {edirne.path() / "BalkanScript.sml", edirne.path() / "KotorScript.sml"};
    options.lean.agreements = {"Balkan.belgrade_model_agrees=BalkanGoals:belgrade_agrees",
                               "Kotor.kotor_agrees=BalkanGoals:belgrade_agrees"};
    BosphorusSolver solver;
    const auto& report = yugo::verify(*sarajevo, options, &solver);
    INFO(yugo::verification_json(report, sarajevo->sources));
    std::map<std::string, const yugo::LeanTheoremReport*> theorems;
    for (const auto& theorem : report.theorems) {
        theorems[theorem.name] = &theorem;
    }
    REQUIRE(theorems.size() == 3);
    CHECK(theorems["Balkan.belgrade_model_agrees"]->certificate.status ==
          yugo::CertificateStatus::Checked);
    CHECK(theorems["Balkan.belgrade_step"]->certificate.status == yugo::CertificateStatus::Checked);
    CHECK(theorems["Balkan.belgrade_step"]->digest.size() == 64);
    CHECK(theorems["Kotor.kotor_agrees"]->certificate.status == yugo::CertificateStatus::Failed);
    CHECK_FALSE(report.complete);
    for (const auto& refinement : report.refinements) {
        CHECK(refinement.certificate.status == yugo::CertificateStatus::Checked);
    }
}

TEST_CASE("requested model agreements cannot be silently omitted", "[verification][spec-models]") {
    auto sarajevo = sarajevo_model(vardar_model);
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions options;
    options.lean.agreements = {"Balkan.agreement=Balkan.Goal"};
    BosphorusSolver solver;
    BosphorusChecker checker;
    const auto& report = yugo::verify(*sarajevo, options, &solver, &checker);
    CHECK_FALSE(report.complete);
    CHECK_FALSE(report.translation_error.empty());
}

TEST_CASE("model state stores values rather than borrowed descriptors",
          "[verification][spec-models]") {
    for (auto type : {"BalkanView", "Seq<BalkanView>"}) {
        auto source = std::string("scoped struct BalkanView { let values: ReadSpan<Int> }\n"
                                  "spec model Balkan { state { values: ") +
                      type + " } operation same() { preserve values } }";
        auto sarajevo = sarajevo_model(source);
        CHECK_FALSE(sarajevo->ok());
        CHECK(izmir_errors(*sarajevo).find("E0416") != std::string::npos);
        CHECK(sarajevo->recovery_stopped.empty());
    }
}

TEST_CASE("frozen refinement identities reject changed relations and projections",
          "[verification][spec-models]") {
    auto sarajevo = sarajevo_model(vardar_model);
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions options;
    options.only = {"Main.VardarBinding"};
    options.manifest = yugo::verification_manifest(*sarajevo, options.only);
    for (auto source :
         {mostar_replace(vardar_model, "next zero = edirne == 0", "next zero = edirne != 0"),
          mostar_replace(vardar_model, "b = cpu.b", "b = cpu.a")}) {
        auto skopje = sarajevo_model(source);
        REQUIRE(skopje->ok());
        BosphorusSolver solver;
        const auto& report = yugo::verify(*skopje, options, &solver);
        CHECK_FALSE(report.complete);
        CHECK(report.error.find("frozen specification changed") != std::string::npos);
    }
}
