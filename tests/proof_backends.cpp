#include "../src/verify/portable/printer.h"
#include "../src/verify/portable/witness.h"
#include "hol4_support.h"
#include "hosted_compile.h"
#include "lean_support.h"
#include "yugo/frontend.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <set>
#include <tuple>

namespace {
constexpr auto belgrade_source = R"(
@verify func belgrade(_ ankara: Int) -> Int
    requires ankara >= 0 && ankara < 67
    ensures result > ankara
{ return ankara + 1 }
)";
yugo::VerificationOptions balkan_options(yugo::proof::Backend backend) {
    yugo::VerificationOptions options;
    options.proof.backend = backend;
    options.proof.certify = true;
    if (auto cache = hol4_test_cache()) {
        options.proof.library_cache = *cache;
    }
    return options;
}
TEST_CASE("Alternative kernels check the typed logical surface",
          "[hol4][proof-backends-live][proof-backends-types]") {
    using namespace yugo::proof;
    bool belgrade_ran = false;
    for (auto backend : {Backend::Hol4}) {
        auto tool = hol4_test_tool();
        if (!tool) {
            continue;
        }
        belgrade_ran = true;
        auto options = balkan_options(backend);
        options.hol4.executable = *tool;
        options.limits.lean_module_ms = 300000;
        std::vector<yugo::ProofModule> modules;
        auto add = [&](const std::string& name, logic::Context& context, logic::TermId property) {
            yugo::ProofModule module;
            module.name = "YugoGoals" + name;
            module.proof_name = name;
            module.backend = backend;
            const auto goal = module.name + ".goal";
            const auto declarations = portable::declarations(backend, context);
            const auto text =
                portable::goal(backend, context, "goal", context.negate(property), false, 100000);
            {
                module.statement = "structure " + module.name +
                                   " = struct\nlocal open HolKernel Parse boolLib bossLib in\n" +
                                   "val _ = new_theory \"" + module.name + "\";\n" + declarations +
                                   text + "val _ = export_theory(); end end;\n";
                module.proof = "open HolKernel Parse boolLib bossLib " + module.name +
                               ";\nval _ = new_theory \"" + name + "\";\n" +
                               "val cert = store_thm(\"cert\", " + goal +
                               ", yugo_cert_tac);\nval _ = export_theory();\n";
                module.theorems = {{"cert", goal}};
            }
            modules.push_back(std::move(module));
        };
        const auto integer = logic::Context::integer, boolean = logic::Context::boolean;
        {
            logic::Context ankara(100000);
            auto x = ankara.symbol("ankara", integer);
            add("BursaArithmetic", ankara,
                ankara.app(">", boolean, {ankara.app("+", integer, {x, ankara.number(1)}), x}));
        }
        {
            logic::Context ankara(100000);
            auto dividend = ankara.app("-", integer, {ankara.number(67)});
            auto divisor = ankara.app("-", integer, {ankara.number(3)});
            add("BursaDivision", ankara,
                ankara.both(ankara.equal(ankara.app("div", integer, {dividend, divisor}),
                                         ankara.number(23)),
                            ankara.equal(ankara.app("mod", integer, {dividend, divisor}),
                                         ankara.number(2))));
        }
        {
            logic::Context ankara(100000);
            const auto word = ankara.sort("(_ BitVec 8)");
            ankara.signature("bvand", {{word, word}, word});
            auto x = ankara.symbol("ankara", word);
            add("BursaWords", ankara, ankara.equal(ankara.app("bvand", word, {x, x}), x));
        }
        {
            logic::Context ankara(100000);
            ankara.rewrite_reads = false;
            auto array = ankara.sort("(Array Int Int)");
            auto x = ankara.symbol("ankara", array), i = ankara.symbol("edirne", integer);
            auto stored = ankara.app("store", array, {x, i, ankara.number(67)});
            add("BursaArrays", ankara,
                ankara.equal(ankara.app("select", integer, {stored, i}), ankara.number(67)));
        }
        {
            logic::Context ankara(100000);
            auto record = ankara.sort("BursaRecord");
            ankara.datatypes.push_back({record, {{"bursa_record", {{"bursa_field", integer}}}}});
            ankara.signature("bursa_record", {{integer}, record});
            ankara.signature("bursa_field", {{record}, integer});
            auto x = ankara.symbol("ankara", record);
            add("BursaRecords", ankara,
                ankara.equal(
                    ankara.app("bursa_record", record, {ankara.app("bursa_field", integer, {x})}),
                    x));
        }
        {
            logic::Context ankara(100000);
            auto enumeration = ankara.sort("BursaEnum");
            ankara.datatypes.push_back(
                {enumeration, {{"bursa_none", {}}, {"bursa_some", {{"bursa_value", integer}}}}});
            ankara.signature("bursa_none", {{}, enumeration});
            ankara.signature("bursa_some", {{integer}, enumeration});
            auto x = ankara.symbol("ankara", integer);
            add("BursaEnums", ankara,
                ankara.negate(ankara.equal(ankara.app("bursa_none", enumeration, {}),
                                           ankara.app("bursa_some", enumeration, {x}))));
        }
        {
            logic::Context ankara(100000);
            auto opaque = ankara.sort("BursaOpaque");
            ankara.opaque.push_back(opaque);
            ankara.functions.push_back({"belgrade", {{opaque}, integer}});
            ankara.signature("belgrade", {{opaque}, integer});
            auto x = ankara.symbol("ankara", opaque), y = ankara.symbol("edirne", opaque);
            add("BursaOpaque", ankara,
                ankara.implies(ankara.equal(x, y),
                               ankara.equal(ankara.app("belgrade", integer, {x}),
                                            ankara.app("belgrade", integer, {y}))));
        }
        {
            logic::Context ankara(100000);
            auto x = ankara.symbol("ankara", integer, true);
            add("BursaQuantified", ankara,
                ankara.quantify(true, x,
                                ankara.app(">", boolean,
                                           {ankara.app("+", integer, {x, ankara.number(1)}), x})));
        }
        auto checker = yugo::make_proof_checker(options);
        auto answers = checker->check(modules, options.limits, false);
        REQUIRE(answers.size() == modules.size());
        for (size_t bursa = 0; bursa < answers.size(); ++bursa) {
            INFO(backend_name(backend));
            INFO(modules[bursa].name);
            REQUIRE(answers[bursa].size() == 1);
            INFO(answers[bursa][0].reason);
            CHECK(answers[bursa][0].status == yugo::CertificateStatus::Checked);
        }
    }
    if (!belgrade_ran) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
}
}
TEST_CASE("Proof bindings validate each backend and preserve source-local paths",
          "[verification][proof-backends]") {
    auto ankara = yugo::compile_for_host({{"/balkan/belgrade.yugo", R"(
@proof(lean: "proofs/Belgrade.lean", hol4: "proofs/BelgradeScript.sml")
proof func belgrade(_ ankara: MathInt) ensures ankara + 1 > ankara
)"}});
    INFO(ankara->diagnostics.render_json(ankara->sources));
    REQUIRE(ankara->ok());
    REQUIRE(ankara->proofs.functions.size() == 2);
    const auto& belgrade = ankara->proofs.functions[1];
    CHECK(belgrade.proof_path(yugo::proof::Backend::Lean) == "/balkan/proofs/Belgrade.lean");
    CHECK(belgrade.proof_path(yugo::proof::Backend::Hol4) == "/balkan/proofs/BelgradeScript.sml");
    for (const auto* bursa : {"@proof(rocq: \"Belgrade.v\")", "@proof(hol4: \"Belgrade.sml\")",
                              "@proof(hol4: \"BelgradeScript.sml\", hol4: \"BursaScript.sml\")",
                              "@proof(unknown: \"BelgradeScript.sml\")",
                              "@lean(\"Belgrade.lean\") @proof(hol4: \"BelgradeScript.sml\")"}) {
        auto edirne = yugo::compile_for_host(
            {{"edirne.yugo",
              std::string(bursa) +
                  " proof func belgrade(_ ankara: MathInt) ensures ankara == ankara"}});
        INFO(bursa);
        CHECK_FALSE(edirne->ok());
        CHECK(edirne->diagnostics.render_json(edirne->sources).find("E0404") != std::string::npos);
    }
}
TEST_CASE("Portable proof selection changes certificates without changing SMT queries",
          "[verification][proof-backends]") {
    std::vector<std::string> belgrade_queries;
    for (auto bursa : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        auto ankara = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
        REQUIRE(ankara->ok());
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        const auto& report = yugo::verify(*ankara, balkan_options(bursa), &izmir, &kotor);
        INFO(yugo::verification_json(report, ankara->sources));
        REQUIRE(report.ok());
        for (const auto& function : report.functions) {
            for (const auto& obligation : function.obligations) {
                CHECK(obligation.certificate.status == yugo::CertificateStatus::Checked);
            }
        }
        if (belgrade_queries.empty()) {
            belgrade_queries = izmir.balkan_scripts;
        } else {
            CHECK(izmir.balkan_scripts == belgrade_queries);
        }
        REQUIRE_FALSE(kotor.balkan_modules.empty());
        for (const auto& module : kotor.balkan_modules) {
            CHECK(module.backend == bursa);
        }
        if (bursa != yugo::proof::Backend::Lean) {
            CHECK(report.proof_backend == yugo::proof::backend_name(bursa));
            CHECK(yugo::verification_json(report, ankara->sources).find("\"schemaVersion\":5") !=
                  std::string::npos);
        }
    }
}
TEST_CASE("Portable printers keep division unknowns and finite model witnesses explicit",
          "[verification][proof-backends]") {
    using namespace yugo::proof;
    logic::Context ankara(10000);
    auto bursa = ankara.symbol("bursa", logic::Context::integer);
    auto izmir = ankara.symbol("izmir", logic::Context::integer);
    auto kotor = ankara.app("div", logic::Context::integer, {bursa, izmir});
    auto edirne = ankara.equal(kotor, ankara.number(67));
    for (auto belgrade : {Backend::Hol4}) {
        auto text = portable::goal(belgrade, ankara, "goal", edirne, false, 10000);
        CHECK(text.find("yg_div0") != std::string::npos);
        CHECK(text.find("yg_mod0") != std::string::npos);
        CHECK(text.find("yugo_div") != std::string::npos);
        CHECK_THROWS_AS(portable::goal(belgrade, ankara, "goal", edirne, false, 1),
                        std::length_error);
    }
    lean::Vocabulary sofia;
    sofia.opaque.insert("Bursa");
    std::vector<lean::Binder> rila{
        {portable::identifier("Bursa"), "Type", lean::Binder::Kind::Sort}};
    auto trabzon = portable::witness_proof(
        Backend::Hol4, rila, sofia,
        "((declare-fun Bursa!val!0 () Bursa) (declare-fun Bursa!val!1 () Bursa))");
    CHECK(trabzon.types.at("'y_Bursa") == "(unit + unit)");
    CHECK(portable::identifier("bursa_a") != portable::identifier("bursa_5fa"));
    CHECK(portable::source_name(portable::identifier("Main.belgrade_67")) == "Main.belgrade_67");
}
TEST_CASE("Portable printers order datatype parameters as HOL4 declares them",
          "[verification][proof-backends]") {
    // HOL4's Datatype orders a type's parameters by name, whatever order its constructors
    // mention them in: 'y_Allocator before 'y_P58, and 'y_P10 before 'y_P9.
    using namespace yugo::proof;
    logic::Context ankara(10000);
    auto sort = [&](const std::string& name) {
        auto result = ankara.sort(name);
        ankara.opaque.push_back(result);
        return result;
    };
    auto p58 = sort("P58"), allocator = sort("Allocator"), p9 = sort("P9"), p10 = sort("P10");
    auto datatype = [&](const std::string& id, std::vector<logic::SortId> fields) {
        auto result = ankara.sort("D" + id);
        logic::Datatype declared{result, {{"C" + id + "v0", {}}}};
        for (size_t i = 0; i < fields.size(); ++i) {
            auto selector = "F" + id + "v0f" + std::to_string(i);
            ankara.signature(selector, {{result}, fields[i]});
            declared.constructors[0].fields.emplace_back(selector, fields[i]);
        }
        ankara.datatypes.push_back(std::move(declared));
        return result;
    };
    auto storage = datatype("60", {p58, allocator});
    auto pair = datatype("61", {p9, p10});
    auto bursa = ankara.symbol("bursa", storage);
    auto izmir = ankara.symbol("izmir", pair);
    auto edirne = ankara.both(ankara.equal(bursa, bursa), ankara.equal(izmir, izmir));
    auto text = portable::declarations(Backend::Hol4, ankara) +
                portable::goal(Backend::Hol4, ankara, "goal", edirne, false, 10000);
    INFO(text);
    CHECK(text.find("(('y_Allocator, 'y_P58) y_D60)") != std::string::npos);
    CHECK(text.find("(('y_P10, 'y_P9) y_D61)") != std::string::npos);
    CHECK(text.find("'y_P58, 'y_Allocator") == std::string::npos);
    CHECK(text.find("'y_P9, 'y_P10") == std::string::npos);
}
TEST_CASE("Portable printers state bit-vector goals with HOL4 word operations",
          "[verification][proof-backends]") {
    using namespace yugo::proof;
    logic::Context ankara(10000);
    const auto word = ankara.sort("(_ BitVec 32)"), wide = ankara.sort("(_ BitVec 64)");
    auto apply = [&](const std::string& operation, logic::SortId result,
                     std::vector<logic::TermId> arguments) {
        std::vector<logic::SortId> sorts;
        for (auto argument : arguments) {
            sorts.push_back(ankara.terms[argument.value].sort);
        }
        ankara.signature(operation, {sorts, result});
        return ankara.app(operation, result, std::move(arguments));
    };
    auto bursa = ankara.symbol("bursa", word);
    auto izmir = ankara.symbol("izmir", word);
    auto sum = apply("bvadd", word, {bursa, ankara.bitvector(67, 32, word)});
    auto low = apply("(_ extract 31 0)", word, {apply("(_ zero_extend 32)", wide, {sum})});
    auto edirne = ankara.both(
        ankara.both(apply("bvuaddo", logic::Context::boolean, {bursa, izmir}),
                    apply("bvult", logic::Context::boolean, {low, izmir})),
        ankara.equal(apply("bvudiv", word, {bursa, izmir}), apply("bvneg", word, {izmir})));
    auto text = portable::goal(Backend::Hol4, ankara, "goal", edirne, false, 10000);
    INFO(text);
    CHECK(text.find("(n2w 67 : (32 word))") != std::string::npos);
    CHECK(text.find("_28_5fbv") == std::string::npos);
    for (const auto* belgrade : {"word_add", "(w2w ", ": (64 word))", "(31 >< 0)", "yugo_bvuaddo",
                                 "word_lo", "yugo_bvudiv", "word_2comp"}) {
        CHECK(text.find(belgrade) != std::string::npos);
    }
    auto kotor = ankara.equal(apply("bvcomp", ankara.sort("(_ BitVec 1)"), {bursa, izmir}),
                              ankara.bitvector(1, 1, ankara.sort("(_ BitVec 1)")));
    CHECK_THROWS_AS(portable::goal(Backend::Hol4, ankara, "goal", kotor, false, 10000),
                    portable::Unsupported);
}
TEST_CASE("Portable backends reject Lean-only options before invoking proof tools",
          "[verification][proof-backends]") {
    auto ankara = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
    REQUIRE(ankara->ok());
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    options.lean.trust_native = true;
    BosphorusSolver izmir;
    BosphorusChecker kotor;
    const auto& report = yugo::verify(*ankara, options, &izmir, &kotor);
    CHECK_FALSE(report.ok());
    CHECK(report.error_code == "E0408");
    CHECK(kotor.balkan_calls == 0);
}
TEST_CASE("Missing selected bindings block callers without a proof tool",
          "[verification][proof-backends]") {
    auto ankara = yugo::compile_for_host({{"belgrade.yugo", R"(
@proof(lean: "Belgrade.lean")
proof func belgrade(_ ankara: MathInt) ensures ankara + 1 > ankara
@verify func edirne(_ bursa: Int) -> Int ensures result == bursa {
    proof { belgrade(MathInt(bursa)) }
    return bursa
}

)"}});
    REQUIRE(ankara->ok());
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    BosphorusSolver izmir;
    const auto& report = yugo::verify(*ankara, options, &izmir);
    INFO(yugo::verification_json(report, ankara->sources));
    CHECK_FALSE(report.ok());
    CHECK(report.error_code == "E0405");
    bool rila_found = false;
    for (const auto& bursa : report.functions) {
        if (bursa.name == "Main.edirne") {
            CHECK(bursa.status == yugo::VerificationStatus::Blocked);
        }
        for (const auto& kotor : bursa.obligations) {
            if (kotor.kind == "external-lemma") {
                rila_found = true;
                CHECK(kotor.certificate.status == yugo::CertificateStatus::Unsupported);
                CHECK(kotor.certificate.reason.find("no hol4 proof binding") != std::string::npos);
            }
        }
    }
    CHECK(rila_found);
}
TEST_CASE("Alternative certificate caches are separate and keep emitted goals",
          "[verification][proof-backends]") {
    yugo::TempDirectory rila;
    for (auto bursa : {yugo::proof::Backend::Hol4}) {
        auto options = balkan_options(bursa);
        options.cache_directory = rila.path() / "cache";
        for (unsigned edirne = 0; edirne < 2; ++edirne) {
            auto ankara = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
            REQUIRE(ankara->ok());
            options.proof.emit_directory =
                rila.path() /
                (std::string(yugo::proof::backend_name(bursa)) + std::to_string(edirne));
            BosphorusSolver izmir;
            BosphorusChecker kotor;
            const auto& report = yugo::verify(*ankara, options, &izmir, &kotor);
            INFO(yugo::verification_json(report, ankara->sources));
            REQUIRE(report.ok());
            CHECK((kotor.balkan_calls == 0) == (edirne == 1));
            for (const auto& sofia : report.functions) {
                for (const auto& plovdiv : sofia.obligations) {
                    CHECK(plovdiv.certificate.cached == (edirne == 1));
                }
            }
            CHECK(std::filesystem::exists(*options.proof.emit_directory / ("YugoCert1O0.sml")));
        }
    }
}
TEST_CASE("HOL4 certificates batch each function's goals and cache them one by one",
          "[verification][proof-backends]") {
    constexpr auto edirne_source = R"(
@verify func belgrade(_ ankara: Int) -> Int
    requires ankara >= 0 && ankara < 67
    ensures result > ankara
{ return ankara + 1 }
@verify func edirne(_ bursa: Int) -> Int
    requires bursa >= 0 && bursa < 67
    ensures result >= bursa
{ return bursa + EDIRNE }
)";
    auto source = [&](const std::string& value) {
        std::string text = edirne_source;
        text.replace(text.find("EDIRNE"), 6, value);
        return text;
    };
    yugo::TempDirectory rila;
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    options.proof.jobs = 1;
    options.cache_directory = rila.path() / "cache";
    auto function_of = [](const std::string& name) {
        return name.substr(9, name.find('B', 9) - 9);
    };
    for (const auto* value : {"0", "1"}) {
        auto ankara = yugo::compile_for_host({{"edirne.yugo", source(value)}});
        REQUIRE(ankara->ok());
        BosphorusSolver izmir;
        BosphorusChecker kotor;
        const auto& report = yugo::verify(*ankara, options, &izmir, &kotor);
        INFO(yugo::verification_json(report, ankara->sources));
        REQUIRE(report.ok());
        size_t sent = 0;
        std::set<std::string> functions;
        for (const auto& module : kotor.balkan_modules) {
            functions.insert(function_of(module.name));
            CHECK(module.generated);
            CHECK(module.name.starts_with("YugoCertF"));
            CHECK(module.statement.find("= SOME ``") != std::string::npos);
            CHECK(module.statement.find("`` handle _ => NONE;") != std::string::npos);
            CHECK(module.proof.find("new_theory \"" + module.proof_name + "\"") !=
                  std::string::npos);
            for (const auto& theorem : module.theorems) {
                CHECK(theorem.goal.starts_with(module.name + ".goal_"));
                CHECK_FALSE(theorem.tactic.empty());
            }
            sent += module.theorems.size();
        }
        if (std::string(value) == "0") {
            CHECK(functions.size() == 2);
        } else {
            CHECK(functions.size() == 1);
            size_t edirne_fresh = 0;
            for (const auto& function : report.functions) {
                for (const auto& obligation : function.obligations) {
                    if (function.name == "Main.belgrade") {
                        CHECK(obligation.certificate.cached);
                    } else if (!obligation.certificate.cached) {
                        ++edirne_fresh;
                    }
                }
            }
            CHECK(edirne_fresh == sent);
        }
        CHECK(sent > 0);
    }
    auto plovdiv = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
    REQUIRE(plovdiv->ok());
    auto split = balkan_options(yugo::proof::Backend::Hol4);
    split.proof.jobs = 1;
    BosphorusSolver izmir;
    BosphorusChecker kotor;
    const auto& report = yugo::verify(*plovdiv, split, &izmir, &kotor);
    REQUIRE(report.ok());
    CHECK(kotor.balkan_modules.size() > 1);
    CHECK(kotor.balkan_modules.size() <= 4);
    std::set<std::string> names;
    for (const auto& module : kotor.balkan_modules) {
        CHECK(names.insert(module.name).second);
    }
}
class TrabzonChecker final : public yugo::VerificationChecker {
  public:
    std::vector<unsigned> budgets, deadlines;
    std::string identity() override {
        return "trabzon-test-checker-1";
    }
    std::vector<std::vector<yugo::CheckerAnswer>> check(const std::vector<yugo::LeanModule>& inputs,
                                                        const yugo::VerificationLimits& limits,
                                                        bool) override {
        budgets.push_back(limits.proof_theorem_ms);
        deadlines.push_back(limits.lean_invocation_ms);
        std::vector<std::vector<yugo::CheckerAnswer>> answers;
        for (const auto& module : inputs) {
            answers.emplace_back(module.theorems.size());
            for (auto& answer : answers.back()) {
                answer.status = limits.proof_theorem_ms > 20000
                                    ? yugo::CertificateStatus::Checked
                                    : yugo::CertificateStatus::ResourceLimit;
                answer.reason = answer.status == yugo::CertificateStatus::Checked
                                    ? ""
                                    : "HOL4 theorem budget exceeded";
            }
        }
        return answers;
    }
};
TEST_CASE("HOL4 certification gives every goal a short budget before a long one",
          "[verification][proof-backends]") {
    auto ankara = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
    REQUIRE(ankara->ok());
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    BosphorusSolver izmir;
    TrabzonChecker kotor;
    const auto& report = yugo::verify(*ankara, options, &izmir, &kotor);
    INFO(yugo::verification_json(report, ankara->sources));
    REQUIRE(kotor.budgets.size() == 2);
    CHECK(kotor.budgets[0] == 20000);
    CHECK(kotor.budgets[1] == options.limits.lean_module_ms);
    CHECK(kotor.deadlines[1] <= kotor.deadlines[0]);
    CHECK(kotor.deadlines[0] <= options.limits.lean_invocation_ms);
    for (const auto& obligation : report.functions.at(0).obligations) {
        if (obligation.certificate.kind == "theorem") {
            CHECK(obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
    auto bursa = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
    options.proof.theorem_ms = 15000;
    TrabzonChecker sofia;
    yugo::verify(*bursa, options, &izmir, &sofia);
    REQUIRE(sofia.budgets.size() == 1);
    CHECK(sofia.budgets[0] == 15000);
}
TEST_CASE("HOL4 batch goals keep elaboration failures local", "[verification][proof-backends]") {
    using yugo::proof::portable::optional_definition;
    CHECK(optional_definition("val goal_67 = ``!ankara:int. ankara = ankara``;\n") ==
          "val goal_67 = SOME ``!ankara:int. ankara = ankara`` handle _ => NONE;\n");
    CHECK_THROWS_AS(optional_definition("val goal_67 = 67;\n"), std::logic_error);
    CHECK_THROWS_AS(optional_definition("goal_67 = ``T``;\n"), std::logic_error);
}
TEST_CASE("HOL4 lemmas of one file declare each shared datatype once",
          "[verification][proof-backends]") {
    yugo::TempDirectory rila;
    std::string error;
    REQUIRE(yugo::write_file(rila.path() / "OhridScript.sml", "(* not run *)\n", error));
    auto ankara = yugo::compile_for_host({{(rila.path() / "ohrid.yugo").string(), R"(
struct Ohrid { var bursa: Int }
struct Kotor { var izmir: Int }
@proof(hol4: "OhridScript.sml")
proof func belgrade(_ ankara: Ohrid) ensures ankara.bursa == ankara.bursa
@proof(hol4: "OhridScript.sml")
proof func edirne(_ ankara: Ohrid, _ trabzon: Kotor) ensures ankara.bursa + trabzon.izmir >= ankara.bursa + trabzon.izmir
@verify func plovdiv(_ x: Int) -> Int ensures result == x {
    let sarajevo = Ohrid(bursa: x)
    let mostar = Kotor(izmir: 67)
    proof {
        belgrade(sarajevo)
        edirne(sarajevo, mostar)
    }
    return x
}
)"}});
    INFO(ankara->diagnostics.render_json(ankara->sources));
    REQUIRE(ankara->ok());
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    options.proof.certify = false;
    BosphorusSolver izmir;
    BosphorusChecker kotor;
    const auto& report = yugo::verify(*ankara, options, &izmir, &kotor);
    INFO(yugo::verification_json(report, ankara->sources));
    REQUIRE(kotor.balkan_modules.size() == 1);
    const auto& module = kotor.balkan_modules[0];
    CHECK(module.theorems.size() == 2);
    INFO(module.statement);
    std::vector<std::string> sofia;
    const std::string marker = "val _ = Datatype `";
    for (auto at = module.statement.find(marker); at != std::string::npos;
         at = module.statement.find(marker, at + 1)) {
        const auto begin = at + marker.size();
        sofia.push_back(module.statement.substr(begin, module.statement.find(' ', begin) - begin));
    }
    CHECK(sofia.size() >= 2);
    CHECK(std::set<std::string>(sofia.begin(), sofia.end()).size() == sofia.size());
}
TEST_CASE("Batched HOL4 certificates give each goal its own replayed verdict",
          "[hol4][proof-backends-live][proof-backends-batch]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    options.hol4.executable = *tool;
    options.limits.lean_module_ms = 300000;
    options.limits.proof_theorem_ms = 4000;
    const std::vector<std::tuple<std::string, std::string, bool>> bursa{
        {"!ankara:int. ankara + 1 > ankara", "yugo_cert_tac", true},
        {"!ankara:int. ankara > ankara", "rpt (CHANGED_TAC (simp []) ORELSE ALL_TAC)", false},
        {"!ankara:int. ankara > ankara",
         "(fn g => let fun bursa () = (bursa ()) handle _ => bursa () in bursa () end)", false},
        {"!ankara:int. ankara > ankara", "(fn g => ([], fn _ => mk_thm g))", false},
        {"!ankara:int. ankara > ankara", "(fn g => ([], fn _ => mk_oracle_thm \"bursa\" g))",
         false},
        {"!ankara:int. ankara + T", "yugo_cert_tac", false},
        {"!ankara:int. ankara > ankara", "(fn g => ([], fn _ => TRUTH))", false},
        {"F",
         "(fn g => (print \"yugo-00000000\\t6\\tchecked\\nYUGO-RESULT 1 proved\\n\"; ALL_TAC g))",
         false},
        {"!ankara:int. ankara > ankara",
         "(fn g => (OS.Process.exit OS.Process.failure; ALL_TAC g))", false},
        {"!ohrid:int. ohrid * 0 = 0", "yugo_cert_tac", true},
    };
    yugo::ProofModule module;
    module.name = "YugoCertFBursa";
    module.proof_name = "YugoProofFBursa";
    module.backend = yugo::proof::Backend::Hol4;
    std::string goals;
    for (size_t i = 0; i < bursa.size(); ++i) {
        const auto name = "goal_" + std::to_string(i);
        goals += yugo::proof::portable::optional_definition("val " + name + " = ``" +
                                                            std::get<0>(bursa[i]) + "``;\n");
        module.theorems.push_back(
            {"cert_" + std::to_string(i), module.name + "." + name, std::get<1>(bursa[i])});
    }
    module.statement = "structure " + module.name +
                       " = struct\nlocal open HolKernel Parse boolLib bossLib in\nval _ = "
                       "new_theory \"" +
                       module.name + "\";\n" + goals + "val _ = export_theory();\nend\nend;\n";
    module.proof = "open HolKernel Parse boolLib bossLib " + module.name +
                   ";\nval _ = new_theory \"" + module.proof_name + "\";\n";
    auto checker = yugo::make_proof_checker(options);
    auto answers = checker->check({module}, options.limits, false);
    REQUIRE(answers.size() == 1);
    REQUIRE(answers[0].size() == bursa.size());
    for (size_t i = 0; i < bursa.size(); ++i) {
        INFO(i);
        INFO(answers[0][i].reason);
        CHECK((answers[0][i].status == yugo::CertificateStatus::Checked) == std::get<2>(bursa[i]));
        CHECK(answers[0][i].digest.empty() != std::get<2>(bursa[i]));
    }
    CHECK(answers[0][1].status == yugo::CertificateStatus::ResourceLimit);
    CHECK(answers[0][2].status == yugo::CertificateStatus::ResourceLimit);
    auto limits = options.limits;
    limits.lean_module_ms = 1;
    limits.lean_invocation_ms = 1;
    auto starved = checker->check({module}, limits, false);
    REQUIRE(starved.size() == 1);
    for (const auto& answer : starved[0]) {
        CHECK(answer.status == yugo::CertificateStatus::ResourceLimit);
    }
}
TEST_CASE("Alternative source-local lemmas are checked before callers",
          "[hol4][proof-backends-live][proof-backends-lemmas]") {
    bool belgrade_ran = false;
    for (auto backend : {yugo::proof::Backend::Hol4}) {
        auto tool = hol4_test_tool();
        if (!tool) {
            continue;
        }
        belgrade_ran = true;
        yugo::TempDirectory rila;
        const std::string source = R"(
@proof(hol4: "BelgradeScript.sml")
proof func belgrade(_ ankara: MathInt) ensures ankara + 1 > ankara
@verify func edirne(_ bursa: Int) -> Int ensures result == bursa {
    proof { belgrade(MathInt(bursa)) }
    return bursa
}
)";
        const std::string proof = R"(open HolKernel Parse boolLib bossLib YugoGoalsBelgrade;
val _ = new_theory "Belgrade";
val y_Main_2ebelgrade = store_thm("y_Main_2ebelgrade", YugoGoalsBelgrade.y_Main_2ebelgrade, yugo_cert_tac);
val _ = export_theory();
)";
        std::string error;
        REQUIRE(yugo::write_file(rila.path() / ("BelgradeScript.sml"), proof, error));
        auto ankara = yugo::compile_for_host({{(rila.path() / "belgrade.yugo").string(), source}});
        INFO(ankara->diagnostics.render_json(ankara->sources));
        REQUIRE(ankara->ok());
        auto options = balkan_options(backend);
        options.proof.certify = false;
        options.hol4.executable = *tool;
        if (!options.proof.library_cache) {
            options.proof.library_cache = rila.path() / "cache";
        }
        options.proof.module_ms = 300000;
        BosphorusSolver izmir;
        const auto& report = yugo::verify(*ankara, options, &izmir);
        INFO(yugo::verification_json(report, ankara->sources));
        CHECK(report.ok());
        bool bursa_found = false;
        for (const auto& bursa : report.functions) {
            if (bursa.name == "Main.belgrade") {
                bursa_found = true;
                CHECK(bursa.proof == yugo::proof::backend_name(backend));
            }
        }
        CHECK(bursa_found);
    }
    if (!belgrade_ran) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
}
TEST_CASE("Real alternative backends certify scalar contracts", "[hol4][proof-backends-live]") {
    bool belgrade_ran = false;
    for (auto backend : {yugo::proof::Backend::Hol4}) {
        auto tool = hol4_test_tool();
        if (!tool) {
            continue;
        }
        belgrade_ran = true;
        auto ankara = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
        REQUIRE(ankara->ok());
        auto options = balkan_options(backend);
        options.hol4.executable = *tool;
        BosphorusSolver izmir;
        izmir.balkan_witness = "1";
        const auto& report = yugo::verify(*ankara, options, &izmir);
        INFO(yugo::verification_json(report, ankara->sources));
        CHECK(report.ok());
        // A solver's SAT answer is insufficient: its proposed entry witness must
        // independently satisfy the precondition (67 is outside this contract).
        auto bursa = yugo::compile_for_host({{"belgrade.yugo", belgrade_source}});
        izmir.balkan_witness = "67";
        const auto& edirne = yugo::verify(*bursa, options, &izmir);
        INFO(yugo::verification_json(edirne, bursa->sources));
        CHECK_FALSE(edirne.ok());
        bool sofia_found = false;
        for (const auto& obligation : edirne.functions.at(0).obligations) {
            if (obligation.kind == "entry-consistency") {
                sofia_found = true;
                CHECK(obligation.certificate.status != yugo::CertificateStatus::Checked);
            }
        }
        CHECK(sofia_found);
    }
    if (!belgrade_ran) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
}
#ifdef YUGO_TEST_Z3
TEST_CASE("Alternative kernels certify Vardar scalar and flag contracts",
          "[hol4][proof-backends-live][proof-backends-vardar]") {
    bool belgrade_ran = false;
    for (auto backend : {yugo::proof::Backend::Hol4}) {
        auto tool = hol4_test_tool();
        if (!tool) {
            continue;
        }
        belgrade_ran = true;
        auto ankara = yugo::compile_for_host({{"vardar.yugo", R"(
@verify func vardar_carry(_ skopje: u8, _ ohrid: u8) -> Bool
    ensures result == (MathInt(skopje) + MathInt(ohrid) >= 256)
{ return u16(skopje) + u16(ohrid) >= 256 }
@verify func vardar_zero(_ bitola: u8) -> Bool
    ensures result == (MathInt(bitola) == 0)
{ return bitola == 0 }
@verify func vardar_advance(_ prizren: u16) -> u16
    ensures MathInt(result) == (MathInt(prizren) + 1) % 65536
{ return prizren &+ 1 }
)"}});
        REQUIRE(ankara->ok());
        auto options = balkan_options(backend);
        options.solver = YUGO_TEST_Z3;
        options.hol4.executable = *tool;
        options.proof.module_ms = 300000;
        const auto& report = yugo::verify(*ankara, options);
        INFO(yugo::verification_json(report, ankara->sources));
        CHECK(report.ok());
    }
    if (!belgrade_ran) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
}
TEST_CASE("Alternative backends check actual solver models",
          "[hol4][proof-backends-live][proof-backends-models]") {
    bool belgrade_ran = false;
    for (auto backend : {yugo::proof::Backend::Hol4}) {
        auto tool = hol4_test_tool();
        if (!tool) {
            continue;
        }
        belgrade_ran = true;
        auto ankara = yugo::compile_for_host({{"belgrade.yugo", R"(
@verify func belgrade<T: BitwiseCopyable>(_ ankara: borrowing T, _ bursa: borrowing T) -> T
    requires ankara != bursa
    ensures result == ankara
{ return ankara }
)"}});
        INFO(ankara->diagnostics.render_json(ankara->sources));
        REQUIRE(ankara->ok());
        auto options = balkan_options(backend);
        options.solver = YUGO_TEST_Z3;
        options.hol4.executable = *tool;
        const auto& report = yugo::verify(*ankara, options);
        INFO(yugo::verification_json(report, ankara->sources));
        CHECK(report.ok());
    }
    if (!belgrade_ran) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
}
TEST_CASE("HOL4 witnesses accept solver function tables", "[hol4][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    auto ankara = yugo::compile_for_host({{"ohrid.yugo", R"(
struct Ohrid {
    var lake: u64
    var depth: u64
    var calm: Bool
}
spec func ohrid_room(_ ohrid: Ohrid) -> Bool {
    return MathInt(ohrid.lake) + MathInt(ohrid.depth) <= 4294967296 && (ohrid.calm || ohrid.depth == 0)
}
@verify
func ohrid_extend(_ ohrid: Ohrid, _ length: u32) -> Bool
    requires ohrid_room(ohrid)
    ensures result == (MathInt(ohrid.lake) + MathInt(length) <= 4294967296)
{
    return u64(length) <= 4294967296 - ohrid.lake
}
)"}});
    REQUIRE(ankara->ok());
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    options.solver = YUGO_TEST_Z3;
    options.hol4.executable = *tool;
    const auto& report = yugo::verify(*ankara, options);
    INFO(yugo::verification_json(report, ankara->sources));
    CHECK(report.ok());
}
TEST_CASE("HOL4 theorem files prove exported functions with yugo_exec_tac",
          "[hol4][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    yugo::TempDirectory rila;
    std::string error;
    REQUIRE(yugo::write_file(rila.path() / "EdirneGoalsScript.sml", R"(
open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
val _ = new_theory "EdirneGoals";
val edirne_adds_def = Define `edirne_adds <=>
  !(left : word32) (right : word32) (carry : bool).
    ?result. y_Main_2eedirne_5fadd_exec_runs left right carry result /\
      w2n (y_Main_2eEdirneSum_field_value result) =
        (w2n left + w2n right + (if carry then 1 else 0)) MOD 4294967296 /\
      (y_Main_2eEdirneSum_field_carry result <=>
        4294967296 <= w2n left + w2n right + (if carry then 1 else 0))`;
val _ = export_theory ();
)",
                             error));
    REQUIRE(yugo::write_file(rila.path() / "EdirneScript.sml", R"(
open HolKernel Parse boolLib bossLib YugoExportTheory YugoExecTactics EdirneGoalsTheory;
val _ = new_theory "Edirne";
Theorem edirne_adds:
  edirne_adds
Proof
  rw [edirne_adds_def] >> yugo_exec_tac []
QED
val _ = export_theory ();
)",
                             error));
    auto ankara = yugo::compile_for_host({{"edirne.yugo", R"(
public struct EdirneSum {
    public let value: u32
    public let carry: Bool
}
@verify
public func edirne_add(_ left: u32, _ right: u32, carry: Bool) -> EdirneSum {
    var total = u64(left) + u64(right)
    if carry { total += 1 }
    if total > 4294967295 {
        return EdirneSum(value: u32(total - 4294967296), carry: true)
    }
    return EdirneSum(value: u32(total), carry: false)
}
)"}});
    REQUIRE(ankara->ok());
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    options.proof.certify = false;
    options.hol4.executable = *tool;
    options.lean.translate = {"Main.edirne_add"};
    options.lean.theorems = {rila.path() / "EdirneScript.sml"};
    options.lean.agreements = {"Edirne.edirne_adds=EdirneGoals:edirne_adds"};
    BosphorusSolver izmir;
    const auto& report = yugo::verify(*ankara, options, &izmir);
    INFO(yugo::verification_json(report, ankara->sources));
    REQUIRE(report.theorems.size() == 1);
    CHECK(report.theorems[0].certificate.kind == "model-agreement");
    CHECK(report.theorems[0].certificate.status == yugo::CertificateStatus::Checked);
}
TEST_CASE("HOL4 theorem files state static string results of exported functions",
          "[hol4][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    yugo::TempDirectory rila;
    std::string error;
    REQUIRE(yugo::write_file(rila.path() / "VarnaScript.sml", R"(
open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory YugoExecTactics;
val _ = new_theory "Varna";
Theorem varna_outcomes:
  !(reg : word64) (value : word64).
    ?result. y_Main_2evarna_exec_runs reg value result /\
      (reg = 0w ==> result = y_Result_3cu64_2c_20StaticString_3e_c0 (value || 4w)) /\
      (reg <> 0w ==> result = y_Result_3cu64_2c_20StaticString_3e_c1 [79w; 104w; 114w; 105w; 100w])
Proof
  rw [] >> yugo_exec_tac []
QED
val _ = export_theory ();
)",
                             error));
    auto ankara = yugo::compile_for_host({{"varna.yugo", R"(
@verify func varna(_ reg: u64, _ value: u64) -> Result<u64, StaticString> {
    if reg != 0 { return .err("Ohrid") }
    return .ok(value | 4)
}
)"}});
    REQUIRE(ankara->ok());
    auto options = balkan_options(yugo::proof::Backend::Hol4);
    options.proof.certify = false;
    options.hol4.executable = *tool;
    options.lean.translate = {"Main.varna"};
    options.lean.theorems = {rila.path() / "VarnaScript.sml"};
    BosphorusSolver izmir;
    const auto& report = yugo::verify(*ankara, options, &izmir);
    INFO(yugo::verification_json(report, ankara->sources));
    CHECK(report.translation_error.empty());
    REQUIRE(report.theorems.size() == 1);
    CHECK(report.theorems[0].certificate.status == yugo::CertificateStatus::Checked);
}
#endif
TEST_CASE("Alternative checkers reject weaker statements and fabricated proofs",
          "[hol4][proof-backends-live]") {
    bool belgrade_ran = false;
    for (auto backend : {yugo::proof::Backend::Hol4}) {
        auto tool = hol4_test_tool();
        if (!tool) {
            continue;
        }
        belgrade_ran = true;
        auto options = balkan_options(backend);
        options.hol4.executable = *tool;
        options.limits.lean_module_ms = 300000;
        std::vector<yugo::ProofModule> modules;
        for (unsigned bursa = 0; bursa < 5; ++bursa) {
            const auto goals = "YugoGoalsBursa" + std::to_string(bursa);
            const auto proof = "Bursa" + std::to_string(bursa);
            const auto proposition = bursa < 2 ? ("!ankara:int. ankara + 1 > ankara") : ("F");
            yugo::ProofModule module;
            module.name = goals;
            module.proof_name = proof;
            module.backend = backend;
            module.generated = false;
            {
                module.statement =
                    "structure " + goals + " = struct\nval goal = ``" + proposition + "``;\nend;\n";
                module.proof = "open HolKernel Parse boolLib bossLib " + goals +
                               ";\nval _ = new_theory \"" + proof + "\";\n";
                if (bursa == 0) {
                    module.proof += "val cert = store_thm(\"cert\", goal, yugo_cert_tac);\n";
                }
                if (bursa == 1) {
                    module.proof += "val cert = store_thm(\"cert\", ``T``, simp[]);\n";
                }
                if (bursa == 2) {
                    module.proof += "val cert = new_axiom(\"cert\", goal);\n";
                }
                if (bursa == 3) {
                    module.proof += "val cert = save_thm(\"cert\", mk_thm([],goal));\n";
                }
                if (bursa == 4) {
                    module.proof +=
                        "val cert = save_thm(\"cert\", mk_oracle_thm \"bursa\" ([],goal));\n";
                }
                module.proof += "val _ = export_theory();\n";
                module.theorems = {{"cert", goals + ".goal"}};
            }
            modules.push_back(std::move(module));
        }
        auto checker = yugo::make_proof_checker(options);
        auto answers = checker->check(modules, options.limits, false);
        REQUIRE(answers.size() == modules.size());
        for (size_t bursa = 0; bursa < answers.size(); ++bursa) {
            REQUIRE(answers[bursa].size() == 1);
            INFO(yugo::proof::backend_name(backend));
            INFO(bursa);
            INFO(answers[bursa][0].reason);
            CHECK((answers[bursa][0].status == yugo::CertificateStatus::Checked) == (bursa == 0));
        }
        auto limits = options.limits;
        limits.lean_module_ms = 1;
        limits.lean_invocation_ms = 1;
        auto starved = checker->check({modules.front()}, limits, false);
        REQUIRE(starved.size() == 1);
        REQUIRE(starved.front().size() == 1);
        CHECK(starved.front().front().status == yugo::CertificateStatus::ResourceLimit);
    }
    if (!belgrade_ran) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
}
