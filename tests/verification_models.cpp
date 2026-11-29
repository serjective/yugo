#include "../src/verify/artifacts.h"
#include "collection_support.h"
#include "hol4_support.h"
#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/sha256.h"
#include "yugo/support.h"
#include "yugo/verify.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <random>
#include <regex>
#include <tuple>

namespace {
std::unique_ptr<yugo::Compilation> ohrid_compile(std::string balkan_source) {
    return yugo::compile_for_host({{"ohrid.yugo", std::move(balkan_source)}});
}

class StrugaSolver final : public yugo::VerificationSolver {
  public:
    std::vector<std::string> balkan_scripts;
    std::string identity() override {
        return "struga-test-solver-1";
    }
    std::vector<yugo::SolverAnswer> solve(const std::vector<yugo::SolverQuery>& balkan_queries,
                                          const yugo::VerificationLimits&) override {
        for (const auto& balkan_query : balkan_queries) {
            balkan_scripts.push_back(balkan_query.script);
        }
        std::vector<yugo::SolverAnswer> balkan_answers(balkan_queries.size());
        for (auto& balkan_answer : balkan_answers) {
            balkan_answer.status = yugo::VerificationStatus::Proved;
        }
        return balkan_answers;
    }
};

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

bool explains(const yugo::FunctionVerification& balkan_function, std::string_view balkan_text) {
    for (const auto& balkan_obligation : balkan_function.obligations) {
        if ((balkan_obligation.goal + " " + balkan_obligation.reason).find(balkan_text) !=
            std::string::npos) {
            return true;
        }
    }
    return false;
}
}

TEST_CASE("verification checks calls through callable bounds against callable contracts",
          "[verification][callables]") {
    auto ohrid = ohrid_compile(R"(
@verify func plovdiv<F: Call<(Int) -> Int>>(_ f: borrowing F) -> Int { return f(7) }
)");
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, {}, &struga);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(function_named(balkan_report, "Main.plovdiv").status == yugo::VerificationStatus::Proved);
    std::string balkan_text;
    for (const auto& balkan_script : struga.balkan_scripts) {
        balkan_text += balkan_script;
    }
    CHECK(
        std::regex_search(balkan_text, std::regex(R"(\(declare-fun pre\d+ \( P\d+ Int\) Bool\))")));
    CHECK(std::regex_search(balkan_text,
                            std::regex(R"(\(declare-fun post\d+ \( P\d+ Int Int\) Bool\))")));
#ifdef YUGO_TEST_Z3
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    const auto& balkan_live = yugo::verify(*ohrid, balkan_options);
    CHECK(function_named(balkan_live, "Main.plovdiv").status == yugo::VerificationStatus::Unproven);
    auto contracted = ohrid_compile(R"(
@verify func plovdiv<F: Call<(Int) -> Int>>(_ f: borrowing F) -> Int
    requires f.requires(7)
    ensures f.ensures(7, result)
{ return f(7) }
)");
    REQUIRE(contracted->ok());
    const auto& balkan_contracted = yugo::verify(*contracted, balkan_options);
    INFO(yugo::verification_json(balkan_contracted, contracted->sources));
    CHECK(balkan_contracted.ok());
#endif
}

TEST_CASE("verification collects requirement contracts for witnesses and defaults",
          "[verification][generic-logic]") {
    auto ohrid = ohrid_compile(R"(
protocol Bitola {
    func height(_ balkan_value: Int) -> Int
        ensures result >= balkan_value
    func twice(_ balkan_value: Int) -> Int
        ensures result >= balkan_value
    { return balkan_value }
}
struct Prilep: Bitola {
    let base: Int
    @verify func height(_ balkan_value: Int) -> Int { return balkan_value }
}
struct Resen: Bitola {
    let base: Int
    func height(_ balkan_value: Int) -> Int { return balkan_value }
}
)");
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    const auto& p = ohrid->proofs;
    auto named = [&](const char* balkan_name) -> const yugo::proof::Function& {
        auto found = p.names.find(balkan_name);
        REQUIRE(found != p.names.end());
        return p.functions[found->second.value];
    };
    const auto& height = named("Main.Bitola.height");
    CHECK(height.requirement);
    CHECK(height.postconditions.size() == 1);
    const auto& prilep = named("Main.Prilep.height");
    CHECK(prilep.inherits == p.names.at("Main.Bitola.height"));
    CHECK(prilep.postconditions == height.postconditions);
    CHECK(named("Main.Bitola.twice#default").inherits == p.names.at("Main.Bitola.twice"));
    CHECK_FALSE(p.names.contains("Main.Resen.height"));
}

namespace {
constexpr auto edirne_generic = R"(
@verify func wrap<T: BitwiseCopyable>(_ balkan_value: T) -> Optional<T>
    ensures result == .some(balkan_value)
{ return .some(balkan_value) }
@verify func nothing<T: BitwiseCopyable>(_ balkan_value: T) -> Optional<T>
    ensures result == .none
{ return .none }
@verify func length<T: BitwiseCopyable>(_ balkan_values: ReadSpan<T>) -> Int
    ensures MathInt(result) == snapshot(balkan_values).count
{ return balkan_values.count }
@verify func edirne(_ balkan_value: Int) -> Optional<Int>
    ensures result == .some(balkan_value)
{ return wrap(balkan_value) }
@verify func izmir(_ balkan_value: u8) -> Optional<u8>
    ensures result == .none
{ return nothing(balkan_value) }
@verify func bursa(_ balkan_values: ReadSpan<u16>) -> Int
    ensures MathInt(result) == snapshot(balkan_values).count
{ return length(balkan_values) }
)";
}

TEST_CASE("verification instantiates generic callee contracts at the call's types",
          "[verification][generic-logic]") {
    auto ohrid = ohrid_compile(edirne_generic);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, {}, &struga);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    for (const auto& balkan_function : balkan_report.functions) {
        CHECK(balkan_function.status == yugo::VerificationStatus::Proved);
    }
    CHECK(balkan_report.ok());
#ifdef YUGO_TEST_Z3
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    auto live = ohrid_compile(edirne_generic);
    REQUIRE(live->ok());
    const auto& balkan_live = yugo::verify(*live, balkan_options);
    INFO(yugo::verification_json(balkan_live, live->sources));
    CHECK(balkan_live.ok());
    for (const auto& [balkan_from, balkan_to] :
         {std::pair{"    ensures result == .some(balkan_value)\n{ return wrap",
                    "    ensures result == .some(balkan_value + 1)\n{ return wrap"},
          std::pair{"    ensures result == .none\n{ return nothing",
                    "    ensures result == .some(balkan_value)\n{ return nothing"}}) {
        std::string balkan_source = edirne_generic;
        auto at = balkan_source.find(balkan_from);
        REQUIRE(at != std::string::npos);
        balkan_source.replace(at, std::string(balkan_from).size(), balkan_to);
        auto mutant = ohrid_compile(balkan_source);
        REQUIRE(mutant->ok());
        const auto& balkan_mutant = yugo::verify(*mutant, balkan_options);
        INFO(yugo::verification_json(balkan_mutant, mutant->sources));
        CHECK_FALSE(balkan_mutant.ok());
        bool balkan_unproven = false;
        for (const auto& balkan_function : balkan_mutant.functions) {
            CHECK(balkan_function.status != yugo::VerificationStatus::ToolError);
            balkan_unproven |= balkan_function.status == yugo::VerificationStatus::Unproven;
        }
        CHECK(balkan_unproven);
    }
#endif
}

namespace {
std::string scripts_of(const std::string& balkan_source) {
    auto ohrid = ohrid_compile(balkan_source);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, {}, &struga);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    for (const auto& balkan_function : balkan_report.functions) {
        CHECK(balkan_function.status == yugo::VerificationStatus::Proved);
    }
    std::string balkan_text;
    for (const auto& balkan_script : struga.balkan_scripts) {
        balkan_text += balkan_script + "\n";
    }
    return balkan_text;
}
bool fuel_applied(const std::string& balkan_scripts, unsigned amount) {
    std::map<std::string, unsigned> balkan_levels;
    static const std::regex zero(R"(\(define-fun (t\d+) \(\) Fuel fuel_zero\))");
    static const std::regex succ(R"(\(define-fun (t\d+) \(\) Fuel \(fuel_succ (t\d+)\)\))");
    for (std::sregex_iterator it(balkan_scripts.begin(), balkan_scripts.end(), zero), end;
         it != end; ++it) {
        balkan_levels[(*it)[1]] = 0;
    }
    for (bool changed = true; changed;) {
        changed = false;
        for (std::sregex_iterator it(balkan_scripts.begin(), balkan_scripts.end(), succ), end;
             it != end; ++it) {
            auto inner = balkan_levels.find((*it)[2]);
            if (inner != balkan_levels.end() && !balkan_levels.contains((*it)[1])) {
                balkan_levels[(*it)[1]] = inner->second + 1;
                changed = true;
            }
        }
    }
    for (const auto& [balkan_name, balkan_level] : balkan_levels) {
        if (balkan_level == amount &&
            std::regex_search(balkan_scripts, std::regex("\\(spec\\d+ " + balkan_name + " "))) {
            return true;
        }
    }
    return false;
}
std::string diagnostics_of(const std::string& balkan_source) {
    auto ohrid = ohrid_compile(balkan_source);
    CHECK_FALSE(ohrid->ok());
    return ohrid->diagnostics.render_text(ohrid->sources);
}
}

TEST_CASE("verification pins the text of queries without specifications",
          "[verification][quantifiers]") {
    auto ohrid = ohrid_compile(R"(@verify
func kotor_count(_ values: ReadSpan<Int>, _ limit: Int) -> Int
    requires values.count <= 67 && limit >= 0 && limit <= 67
    requires forall (i: Int) { !(0 <= i && i < values.count) || (values[i] >= 0 && values[i] <= limit) }
    ensures result >= 0 && result <= values.count
{
    var total = 0
    var index = 0
    while index < values.count
        invariant 0 <= index && index <= values.count
        invariant 0 <= total && total <= index
        invariant forall (j: Int) { !(0 <= j && j < values.count) || values[j] <= limit }
        decreases MathInt(values.count - index)
    {
        if values[index] > 0 { total += 1 }
        index += 1
    }
    return total
}
)");
    REQUIRE(ohrid->ok());
    yugo::TempDirectory sofia;
    yugo::VerificationOptions balkan_options;
    balkan_options.export_directory = sofia.path() / "export";
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, balkan_options, &struga);
    CHECK(balkan_report.ok());
    std::vector<std::string> balkan_files;
    for (const auto& entry : std::filesystem::directory_iterator(sofia.path() / "export")) {
        std::string balkan_error;
        auto balkan_text = yugo::read_file(entry.path(), balkan_error);
        REQUIRE(balkan_text);
        balkan_files.push_back(*balkan_text);
    }
    std::sort(balkan_files.begin(), balkan_files.end());
    std::string balkan_joined;
    for (size_t i = 0; i < balkan_files.size(); ++i) {
        balkan_joined += (i ? std::string("\n\0\n", 3) : std::string()) + balkan_files[i];
    }
    CHECK(balkan_files.size() == 36);
    CHECK(yugo::sha256_hex(balkan_joined) ==
          "2043ac704379f9e911b449e19cb37f5d9a313fb22f7ca10a112bc57e6f3d0281");
}

TEST_CASE("verification triggers specification definitions only on applications",
          "[verification][quantifiers]") {
    auto plain = scripts_of(R"(
spec func ohrid_twice(_ x: MathInt, _ y: MathInt) -> MathInt { return x + y + y }
@verify func struga(_ balkan_value: Int) -> Int
    requires balkan_value >= 0 && balkan_value < 67
    ensures MathInt(result) == ohrid_twice(MathInt(balkan_value), 0)
{ return balkan_value }
)");
    CHECK(std::regex_search(plain, std::regex(R"(\(forall \(\(s\d+ Int\) \(s\d+ Int\)\) \(! )")));
    CHECK(std::regex_search(
        plain, std::regex(R"(:pattern \(\(spec\d+ s\d+ s\d+\)\) :qid spec\d+\.def\))")));
    CHECK(plain.find("Fuel") == std::string::npos);
    auto recursive = scripts_of(R"(
spec func bitola(_ n: MathInt) -> MathInt decreases n {
    if n <= 0 { return 1 }
    return 2 * bitola(n - 1)
}
@verify func struga(_ balkan_value: Int) -> Int
    requires balkan_value >= 1 && balkan_value < 67
    ensures MathInt(result) <= bitola(MathInt(balkan_value))
{ return 1 }
)");
    CHECK(recursive.find(
              "(declare-datatypes () ((Fuel (fuel_zero) (fuel_succ (fuel_pred Fuel)))))") !=
          std::string::npos);
    CHECK(std::regex_search(recursive, std::regex(R"(\(declare-fun spec\d+ \( Fuel Int\) Int\))")));
    CHECK(std::regex_search(
        recursive,
        std::regex(R"(:pattern \(\(spec\d+ \(fuel_succ f\d+\) s\d+\)\) :qid spec\d+\.def\))")));
    CHECK(std::regex_search(
        recursive, std::regex(R"(:pattern \(\(spec\d+ f\d+ s\d+\)\) :qid spec\d+\.fuel\))")));
    CHECK(fuel_applied(recursive, 1));
    auto fueled = scripts_of(R"(
@fuel(3)
spec func bitola(_ n: MathInt) -> MathInt decreases n {
    if n <= 0 { return 1 }
    return 2 * bitola(n - 1)
}
@verify func struga(_ balkan_value: Int) -> Int
    requires balkan_value >= 1 && balkan_value < 67
    ensures MathInt(result) <= bitola(MathInt(balkan_value))
{ return 1 }
)");
    CHECK(fuel_applied(fueled, 3));
    CHECK_FALSE(fuel_applied(fueled, 1));
    auto opaque = scripts_of(R"(
@opaque
spec func prilep(_ x: MathInt) -> MathInt { return x + 67 }
proof func ohrid(_ x: MathInt)
    ensures prilep(x) == x + 67
{
    assert(prilep(x) == prilep(x))
    reveal(prilep)
}
)");
    CHECK(std::regex_search(opaque, std::regex(R"(\(declare-fun hidden\d+ \( Int\) Int\))")));
    CHECK(std::regex_search(
        opaque, std::regex(R"(:pattern \(\(hidden\d+ s\d+\)\) :qid spec\d+\.reveal\))")));
    CHECK(opaque.find("Fuel") == std::string::npos);
    auto concealed = scripts_of(R"(
@opaque
spec func prilep(_ x: MathInt) -> MathInt { return x + 67 }
proof func ohrid(_ x: MathInt)
    ensures prilep(x) == prilep(x)
{}
)");
    CHECK(concealed.find("hidden") != std::string::npos);
    CHECK(concealed.find(".def") == std::string::npos);
    CHECK(concealed.find(".reveal") == std::string::npos);
}

TEST_CASE("verification rejects misplaced triggers and unfolding hints",
          "[verification][quantifiers][diagnostics]") {
    const std::pair<const char*, const char*> balkan_cases[] = {
        {"spec func ohrid(_ x: MathInt) -> MathInt { return x }\n"
         "proof func struga(_ x: MathInt) ensures trigger(ohrid(x)) == x {}",
         "error[E0410]: trigger(e) marks a term inside a quantifier"},
        {"spec func ohrid(_ x: MathInt) -> MathInt { return x }\n"
         "proof func struga(_ y: MathInt) ensures forall (i: Int) { trigger(i + 1) > i } {}",
         "error[E0410]: a trigger term is a spec function call"},
        {"spec func ohrid(_ x: MathInt, _ y: MathInt) -> MathInt { return x }\n"
         "proof func struga(_ y: MathInt) ensures forall (i: Int, j: Int) { "
         "trigger(ohrid(MathInt(i), 0)) == MathInt(i) || j == j } {}",
         "error[E0410]: the trigger terms must mention every quantified variable, including 'j'"},
        {"@fuel(65) spec func ohrid(_ x: MathInt) -> MathInt { return x }",
         "error[E0411]: use @fuel(N) with N from 0 to 64"},
        {"@opaque @fuel(2) spec func ohrid(_ x: MathInt) -> MathInt { return x }",
         "error[E0411]: @opaque and @fuel conflict"},
        {"@fuel(2) spec func ohrid(_ x: MathInt) -> MathInt { return x + 67 }",
         "error[E0411]: @fuel applies only to recursive spec functions; use @opaque"},
        {"@opaque @verify func ohrid(_ x: Int) -> Int { return x }",
         "error[E0411]: @opaque applies only to spec functions"},
        {"spec func ohrid(_ x: MathInt) -> MathInt { return x }\n"
         "proof func struga(_ x: MathInt) ensures ohrid(x) == x { reveal(struga) }",
         "error[E0411]: reveal names a spec function"},
        {"spec func ohrid(_ x: MathInt) -> MathInt { return x }\n"
         "proof func struga(_ x: MathInt) ensures ohrid(x) == x { reveal(ohrid, 99) }",
         "error[E0411]: reveal fuel must be a literal from 0 to 64"},
    };
    for (const auto& [balkan_source, balkan_message] : balkan_cases) {
        INFO(balkan_source);
        auto balkan_text = diagnostics_of(balkan_source);
        INFO(balkan_text);
        CHECK(balkan_text.find(balkan_message) != std::string::npos);
    }
    auto mutual = ohrid_compile(R"(
@fuel(2)
spec func ohrid(_ n: MathInt) -> MathInt decreases n, 0 {
    if n <= 0 { return 0 }
    return struga(n - 1)
}
spec func struga(_ n: MathInt) -> MathInt decreases n, 1 { return ohrid(n) + 1 }
)");
    INFO(mutual->diagnostics.render_text(mutual->sources));
    CHECK(mutual->ok());
}

TEST_CASE("verification mutations of unfolding hints fail without crashing the host",
          "[verification][quantifiers]") {
    const std::string balkan_source =
        "@fuel(2) spec func pow2(_ n: MathInt) -> MathInt decreases n { if n <= 0 { return 1 } "
        "return 2 * pow2(n - 1) }\n@opaque spec func prilep(_ x: MathInt) -> MathInt { return x "
        "+ 67 }\nproof func ohrid(_ k: MathInt) requires forall (i: Int) { "
        "trigger(prilep(MathInt(i))) >= 0 } ensures prilep(k) == k + 67 { reveal(prilep); "
        "reveal(pow2, 3) }\n";
    std::mt19937 struga(1967);
    for (unsigned edirne = 0; edirne < 200; ++edirne) {
        auto balkan_mutated = balkan_source;
        balkan_mutated[struga() % balkan_mutated.size()] = "{}()<=>;@?&0123456789"[struga() % 21];
        auto ohrid = ohrid_compile(balkan_mutated);
        if (ohrid->ok()) {
            StrugaSolver balkan_solver;
            (void)yugo::verify(*ohrid, {}, &balkan_solver);
        }
    }
    using Corruption = void (*)(yugo::proof::Program&);
    const Corruption balkan_corruptions[] = {
        [](yugo::proof::Program& p) { p.triggers.begin()->second.binders = 65; },
        [](yugo::proof::Program& p) { p.triggers.begin()->second.terms.clear(); },
        [](yugo::proof::Program& p) {
            p.triggers.begin()->second.terms.push_back(yugo::proof::ExprId{UINT32_MAX});
        },
        [](yugo::proof::Program& p) {
            auto balkan_entry = *p.triggers.begin();
            p.triggers.erase(p.triggers.begin());
            p.triggers[balkan_entry.first + 1000000] = balkan_entry.second;
        },
        [](yugo::proof::Program& p) {
            for (auto& balkan_statement : p.statements) {
                if (balkan_statement.kind == yugo::proof::StmtKind::Reveal) {
                    balkan_statement.fuel = 65;
                }
            }
        },
        [](yugo::proof::Program& p) {
            for (auto& balkan_statement : p.statements) {
                if (balkan_statement.kind == yugo::proof::StmtKind::Reveal) {
                    balkan_statement.function = yugo::proof::FunctionId{UINT32_MAX};
                }
            }
        },
        [](yugo::proof::Program& p) {
            for (auto& balkan_function : p.functions) {
                if (balkan_function.mode == yugo::proof::Mode::Proof) {
                    balkan_function.opaque = true;
                }
            }
        },
        [](yugo::proof::Program& p) {
            for (auto& balkan_function : p.functions) {
                if (balkan_function.mode == yugo::proof::Mode::Specification) {
                    balkan_function.fuel = 65;
                }
            }
        },
    };
    for (auto balkan_corruption : balkan_corruptions) {
        auto ohrid = ohrid_compile(balkan_source);
        REQUIRE(ohrid->ok());
        REQUIRE_FALSE(ohrid->proofs.triggers.empty());
        balkan_corruption(ohrid->proofs);
        StrugaSolver balkan_solver;
        CHECK_FALSE(yugo::verify(*ohrid, {}, &balkan_solver).ok());
        CHECK(balkan_solver.balkan_scripts.empty());
    }
}

#ifdef YUGO_TEST_Z3
namespace {
const yugo::VerificationReport& vardar_live(yugo::Compilation& balkan_compilation) {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    return yugo::verify(balkan_compilation, balkan_options);
}
}

TEST_CASE("verification unfolds recursive specifications at literals and on request",
          "[verification][quantifiers]") {
    constexpr auto bitola_specs = R"(
spec func pow2(_ n: MathInt) -> MathInt decreases n {
    if n <= 0 { return 1 }
    return 2 * pow2(n - 1)
}
spec func shr(_ b: MathInt, _ n: MathInt) -> MathInt decreases n {
    if n <= 0 { return b }
    return shr(b / 2, n - 1)
}
)";
    auto literal = ohrid_compile(std::string(bitola_specs) + R"(
proof func ohrid(_ b: u8)
    ensures pow2(8) == 256 && shr(MathInt(b), 8) == 0
{
    reveal(shr, 9)
}
)");
    REQUIRE(literal->ok());
    const auto& balkan_literal = vardar_live(*literal);
    INFO(yugo::verification_json(balkan_literal, literal->sources));
    CHECK(balkan_literal.ok());
    auto needs_two = [&](const char* hint) {
        auto ohrid = ohrid_compile(std::string(bitola_specs) +
                                   "proof func ohrid(_ n: MathInt)\n"
                                   "    requires n >= 2\n"
                                   "    ensures pow2(n) == 4 * pow2(n - 2)\n"
                                   "{ " +
                                   hint + " }\n");
        REQUIRE(ohrid->ok());
        const auto& balkan_report = vardar_live(*ohrid);
        INFO(yugo::verification_json(balkan_report, ohrid->sources));
        return balkan_report.ok();
    };
    CHECK(needs_two("reveal(pow2, 2)"));
    auto wrong = ohrid_compile(std::string(bitola_specs) + R"(
proof func ohrid(_ n: MathInt)
    requires n >= 2
    ensures pow2(n) == 3 * pow2(n - 2)
{ reveal(pow2, 4) }
)");
    REQUIRE(wrong->ok());
    CHECK_FALSE(vardar_live(*wrong).ok());
    constexpr auto prilep = R"(
@opaque
spec func prilep(_ x: MathInt) -> MathInt { return x + 67 }
proof func ohrid(_ x: MathInt)
    ensures prilep(x) == x + 67
{ HINT }
)";
    auto opaque = [&](const char* hint) {
        std::string balkan_source = prilep;
        balkan_source.replace(balkan_source.find("HINT"), 4, hint);
        auto ohrid = ohrid_compile(balkan_source);
        REQUIRE(ohrid->ok());
        const auto& balkan_report = vardar_live(*ohrid);
        INFO(yugo::verification_json(balkan_report, ohrid->sources));
        return balkan_report.ok();
    };
    CHECK(opaque("reveal(prilep)"));
    CHECK_FALSE(opaque(""));
    CHECK(opaque("ghost let skopje = prilep(x)\n    reveal(prilep)\n    assert(skopje == x + 67)"));
    auto lemma = ohrid_compile(
        std::string(prilep).replace(std::string(prilep).find("HINT"), 4, "reveal(prilep)") +
        R"(
proof func kumanovo(_ y: MathInt)
    ensures prilep(y) - y == 67
{ ohrid(y) }
)");
    REQUIRE(lemma->ok());
    const auto& balkan_lemma = vardar_live(*lemma);
    INFO(yugo::verification_json(balkan_lemma, lemma->sources));
    CHECK(balkan_lemma.ok());
}

TEST_CASE("verification proves loops over recursive specifications within the budget",
          "[verification][quantifiers]") {
    constexpr auto edirne = R"(
spec func pow2(_ n: MathInt) -> MathInt decreases n {
    if n <= 0 { return 1 }
    return BASE * pow2(n - 1)
}
@verify func edirne() -> u32
    ensures MathInt(result) == pow2(8)
{
    var power: u32 = 1
    for cycle in 0..<8
        invariant MathInt(power) == pow2(MathInt(cycle))
    {
        HINT
        power = power * 2
    }
    return power
}
)";
    auto doubling = [&](const char* base, const char* hint) {
        std::string balkan_source = edirne;
        balkan_source.replace(balkan_source.find("BASE"), 4, base);
        balkan_source.replace(balkan_source.find("HINT"), 4, hint);
        auto ohrid = ohrid_compile(balkan_source);
        REQUIRE(ohrid->ok());
        const auto& balkan_report = vardar_live(*ohrid);
        INFO(yugo::verification_json(balkan_report, ohrid->sources));
        return balkan_report.ok();
    };
    CHECK(doubling("2", ""));
    CHECK(doubling("2", "proof {\n            reveal(pow2, 8)\n"
                        "            assert(pow2(MathInt(cycle)) <= 128)\n        }"));
    CHECK_FALSE(doubling("3", ""));
}

TEST_CASE("verification user triggers guide quantified facts", "[verification][quantifiers]") {
    constexpr auto skopje = R"(
spec func ohrid(_ x: MathInt) -> MathInt { return x * x }
proof func struga(_ k: MathInt)
    requires forall (i: Int) { trigger(ohrid(MathInt(i))) >= 0 }
    requires k >= 0 && k < 67
    ensures ohrid(k) >= 0
{}
)";
    auto ohrid = ohrid_compile(skopje);
    REQUIRE(ohrid->ok());
    const auto& balkan_report = vardar_live(*ohrid);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    auto scripts = scripts_of(skopje);
    CHECK(std::regex_search(scripts, std::regex(R"(:pattern \(\(spec\d+ \(?)")));
    CHECK(std::regex_search(scripts, std::regex(R"(:qid q\d+\))")));
}
#endif

namespace {
constexpr auto kotor_count = R"(
spec func count_of<T>(_ s: Seq<T>, _ x: T, _ n: MathInt) -> MathInt
    decreases n
{
    if n <= 0 || n > s.count { return 0 }
    if s[n - 1] == x { return count_of(s, x, n - 1) + 1 }
    return count_of(s, x, n - 1)
}
proof func count_bounded<T>(_ s: Seq<T>, _ x: T, _ n: MathInt)
    requires 0 <= n && n <= s.count
    ensures 0 <= count_of(s, x, n) && count_of(s, x, n) <= n
    decreases n
{
    if n > 0 { count_bounded(s, x, n - 1) }
}
@verify func kotor(_ balkan_values: ReadSpan<Int>, _ balkan_target: Int) -> Int
    ensures MathInt(result) == count_of(snapshot(balkan_values), balkan_target,
                                        MathInt(balkan_values.count))
{
    var balkan_total = 0
    var balkan_index = 0
    while balkan_index < balkan_values.count
        invariant 0 <= balkan_index && balkan_index <= balkan_values.count
        invariant MathInt(balkan_total) ==
            count_of(snapshot(balkan_values), balkan_target, MathInt(balkan_index))
        invariant 0 <= balkan_total && balkan_total <= balkan_index
        decreases MathInt(balkan_values.count) - MathInt(balkan_index)
    {
        proof { count_bounded(snapshot(balkan_values), balkan_target, MathInt(balkan_index)) }
        if balkan_values[balkan_index] == balkan_target { balkan_total += 1 }
        balkan_index += 1
    }
    return balkan_total
}
)";
[[maybe_unused]] constexpr auto bitola_protocol = R"(
protocol Bitola {
    func height() -> Int
        ensures result >= 0
    func double_height() -> Int
        ensures result >= 0
    {
        let balkan_height = self.height()
        if balkan_height > 1000 { return 0 }
        return balkan_height + balkan_height
    }
}
struct Prilep: Bitola {
    let base: Int
    @verify func height() -> Int { return 67 }
}
struct Kicevo: Bitola {
    let base: Int
    @verify func height() -> Int { return -1 }
}
struct Resen: Bitola {
    let base: Int
    func height() -> Int { return 3 }
}
@verify func ohrid<T: Bitola>(_ balkan_value: borrowing T) -> Int
    ensures result >= 0
{ return balkan_value.double_height() }
@verify func struga() -> Int ensures result >= 0 { return ohrid(Prilep(base: 1)) }
@verify func debar() -> Int ensures result >= 0 { return ohrid(Kicevo(base: 1)) }
@verify func tetovo() -> Int ensures result >= 0 { return ohrid(Resen(base: 1)) }
@verify func gostivar() -> Int ensures result >= 0 { return Prilep(base: 1).height() }
)";
}

TEST_CASE("verification instantiates generic specifications per type argument",
          "[verification][generic-logic]") {
    auto scripts = scripts_of(kotor_count);
    CHECK(std::regex_search(scripts, std::regex(R"(\(declare-sort P\d+ 0\))")));
    CHECK(std::regex_search(
        scripts, std::regex(R"(\(declare-fun spec\d+_0 \( Fuel S\d+ P\d+ Int\) Int\))")));
    CHECK(std::regex_search(scripts,
                            std::regex(R"(\(declare-fun spec\d+_0 \( Fuel S\d+ Int Int\) Int\))")));
    CHECK(std::regex_search(scripts, std::regex(R"(:qid spec\d+_0\.def\))")));
}

TEST_CASE("verification rejects ill-formed generic logic and witness contracts",
          "[verification][generic-logic][diagnostics]") {
    const std::pair<const char*, const char*> balkan_cases[] = {
        {"spec func ohrid<T>(_ n: MathInt) -> MathInt { return n }\n"
         "proof func struga() ensures ohrid(1) == 1 {}",
         "error[E0412]: cannot infer 'T' for 'Main.ohrid'; it must occur in a parameter type"},
        {"spec func ohrid<T>(_ x: T) -> T { return x }\n"
         "proof func struga() ensures ohrid(1) == 1 {}",
         "error[E0412]: 'T' must be a native value type; MathInt and Seq are not supported"},
        {"spec func ohrid<T>(_ x: T, _ y: T) -> Bool { return x == y }\n"
         "proof func struga(_ a: Int, _ b: Bool) ensures ohrid(a, b) {}",
         "error[E0412]: 'T' cannot be both 'i64' and 'Bool'"},
        {"spec func ohrid<T: Copyable>(_ x: T) -> T { return x }",
         "error[E0412]: logical type parameters accept"},
        {"spec func ohrid<const N: Int>(_ x: MathInt) -> MathInt { return x }",
         "error[E0412]: size parameters of logical functions are not supported yet"},
        {"spec func ohrid<Int>(_ x: Int) -> Int { return x }",
         "error[E0412]: logical type parameter 'Int' conflicts with a type"},
        {"spec func wrap<T>(_ x: T) -> Optional<T> { return .some(x) }\n"
         "spec func ohrid<T>(_ x: T, _ n: MathInt) -> MathInt decreases n {\n"
         "    if n <= 0 { return 0 }\n    return ohrid(wrap(x), n - 1)\n}",
         "error[E0412]: polymorphic recursion: 'Main.ohrid' is called at 'Optional<T>'"},
        {"@lean(\"Struga.lean\")\nproof func struga<T>(_ x: T) ensures x == x",
         "error[E0404]: a Lean-proved lemma cannot be generic yet"},
        {"protocol Bitola {\n    func height() -> Int\n        ensures result >= 0\n}\n"
         "struct Prilep: Bitola {\n    let base: Int\n    @verify func height() -> Int\n"
         "        ensures result == 67\n    { return 67 }\n}",
         "error[E0413]: this method implements 'Main.Bitola.height', whose contract it inherits"},
    };
    for (const auto& [balkan_source, balkan_message] : balkan_cases) {
        INFO(balkan_source);
        auto balkan_text = diagnostics_of(balkan_source);
        INFO(balkan_text);
        CHECK(balkan_text.find(balkan_message) != std::string::npos);
    }
    auto ohrid = ohrid_compile(R"(
spec func struga<T>(_ x: T, _ n: MathInt) -> MathInt decreases n {
    if n <= 0 { return 0 }
    return struga(x, n - 1) + 1
}
)");
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    CHECK(ohrid->ok());
}

TEST_CASE("verification contract hashes cover the requirement contracts of bounds",
          "[verification][generic-logic]") {
    auto hashes = [](const char* balkan_bound) {
        auto ohrid = ohrid_compile(std::string(R"(
protocol Bitola {
    func height() -> Int
        ensures result >= )") + balkan_bound +
                                   R"(
}
@verify func ohrid<T: Bitola>(_ balkan_value: borrowing T) -> Int { return balkan_value.height() }
@verify func struga(_ balkan_value: Int) -> Int { return balkan_value }
)");
        REQUIRE(ohrid->ok());
        return yugo::proof::contract_hashes(*ohrid);
    };
    auto zero = hashes("0"), one = hashes("1");
    CHECK(zero.at("Main.ohrid") != one.at("Main.ohrid"));
    CHECK(zero.at("Main.Bitola.height") != one.at("Main.Bitola.height"));
    CHECK(zero.at("Main.struga") == one.at("Main.struga"));
}

namespace {
yugo::proof::Expression& generic_call(yugo::proof::Program& p) {
    for (auto& balkan_expression : p.expressions) {
        if (balkan_expression.kind == yugo::proof::ExprKind::Call &&
            !balkan_expression.type_arguments.empty()) {
            return balkan_expression;
        }
    }
    throw std::logic_error("no generic call");
}
}

TEST_CASE("verification rejects malformed generic logical IR before any query",
          "[verification][generic-logic]") {
    using Corruption = void (*)(yugo::Compilation&);
    const Corruption balkan_corruptions[] = {
        [](yugo::Compilation& c) { generic_call(c.proofs).type_arguments.clear(); },
        [](yugo::Compilation& c) {
            generic_call(c.proofs).type_arguments[0] = yugo::sem::builtin(yugo::mir::Builtin::Bool);
        },
        [](yugo::Compilation& c) {
            generic_call(c.proofs).type_arguments[0] = yugo::sem::builtin(yugo::mir::Builtin::Void);
        },
        [](yugo::Compilation& c) {
            for (auto& balkan_function : c.proofs.functions) {
                if (balkan_function.mode == yugo::proof::Mode::Executable) {
                    balkan_function.generics = c.proofs.functions[1].generics;
                }
            }
        },
        [](yugo::Compilation& c) {
            for (auto& balkan_function : c.proofs.functions) {
                if (balkan_function.mode == yugo::proof::Mode::Executable) {
                    balkan_function.inherits = yugo::proof::FunctionId{1};
                }
            }
        },
    };
    for (size_t i = 0; i < std::size(balkan_corruptions); ++i) {
        INFO("corruption " << i);
        auto balkan_corruption = balkan_corruptions[i];
        auto ohrid = ohrid_compile(kotor_count);
        REQUIRE(ohrid->ok());
        REQUIRE_FALSE(ohrid->proofs.functions[1].generics.empty());
        balkan_corruption(*ohrid);
        StrugaSolver balkan_solver;
        CHECK_FALSE(yugo::verify(*ohrid, {}, &balkan_solver).ok());
        CHECK(balkan_solver.balkan_scripts.empty());
    }
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification proves generic specifications at opaque and concrete types",
          "[verification][generic-logic]") {
    auto ohrid = ohrid_compile(kotor_count);
    REQUIRE(ohrid->ok());
    const auto& balkan_report = vardar_live(*ohrid);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    std::string balkan_source = kotor_count;
    balkan_source.replace(balkan_source.find("return 0 }"), 10, "return 1 }");
    auto mutant = ohrid_compile(balkan_source);
    REQUIRE(mutant->ok());
    const auto& balkan_mutant = vardar_live(*mutant);
    INFO(yugo::verification_json(balkan_mutant, mutant->sources));
    CHECK(function_named(balkan_mutant, "Main.count_bounded").status !=
          yugo::VerificationStatus::Proved);
    CHECK_FALSE(balkan_mutant.ok());
    auto struga = ohrid_compile(R"(
spec func same<T>(_ x: T, _ y: T) -> Bool { return x == y }
proof func debar(_ balkan_value: u8) ensures same(balkan_value, 67) == (balkan_value == 67) {}
)");
    REQUIRE(struga->ok());
    const auto& balkan_literal = vardar_live(*struga);
    INFO(yugo::verification_json(balkan_literal, struga->sources));
    CHECK(balkan_literal.ok());
}

TEST_CASE("verification checks witnesses against requirement contracts",
          "[verification][generic-logic]") {
    auto ohrid = ohrid_compile(bitola_protocol);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    const auto& balkan_report = vardar_live(*ohrid);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    using yugo::VerificationStatus;
    auto status = [&](const char* balkan_name) {
        return function_named(balkan_report, balkan_name).status;
    };
    CHECK(status("Main.Bitola.height") == VerificationStatus::Proved);
    CHECK(status("Main.Bitola.double_height#default") == VerificationStatus::Proved);
    CHECK(status("Main.Prilep.height") == VerificationStatus::Proved);
    CHECK(status("Main.Kicevo.height") == VerificationStatus::Unproven);
    CHECK(status("Main.ohrid") == VerificationStatus::Proved);
    CHECK(status("Main.struga") == VerificationStatus::Proved);
    CHECK(status("Main.debar") == VerificationStatus::Blocked);
    CHECK(status("Main.tetovo") == VerificationStatus::Unsupported);
    CHECK(explains(function_named(balkan_report, "Main.tetovo"),
                   "'Main.Resen.height' must be @verify to be used as 'Main.Bitola.height'"));
    CHECK(status("Main.gostivar") == VerificationStatus::Proved);
}

TEST_CASE("verification checks witnesses of generic requirements with their own parameters",
          "[verification][generic-logic]") {
    auto ohrid = ohrid_compile(R"(
protocol Olcu {
    func total<const N: Int>(_ balkan_values: [Int; N]) -> Int
        ensures result == N
    func keep<T: BitwiseCopyable>(_ balkan_value: T, _ balkan_other: T) -> [T; 2]
        ensures result[0] == balkan_value
}
struct Arsin: Olcu {
    @verify func total<const M: Int>(_ balkan_values: [Int; M]) -> Int { return M }
    @verify func keep<U: BitwiseCopyable>(_ balkan_value: U, _ balkan_other: U) -> [U; 2] {
        return [balkan_value, balkan_other]
    }
}
struct Yanlis: Olcu {
    @verify func total<const M: Int>(_ balkan_values: [Int; M]) -> Int { return 0 }
    @verify func keep<U: BitwiseCopyable>(_ balkan_value: U, _ balkan_other: U) -> [U; 2] {
        return [balkan_other, balkan_value]
    }
}
@verify func edirne<O: Olcu>(_ balkan_olcu: borrowing O) -> Int
    ensures result == 3
{ return balkan_olcu.total([1, 2, 3]) }
@verify func bursa() -> Int
    ensures result == 2
{ return Arsin().total([5, 6]) }
@verify func konya() -> Int
    ensures result == 4
{ let balkan_pair = Arsin().keep(4, 5); return balkan_pair[0] }
)");
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    const auto& balkan_report = vardar_live(*ohrid);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    using yugo::VerificationStatus;
    auto status = [&](const char* balkan_name) {
        return function_named(balkan_report, balkan_name).status;
    };
    CHECK(status("Main.Olcu.total") == VerificationStatus::Proved);
    CHECK(status("Main.Arsin.total") == VerificationStatus::Proved);
    CHECK(status("Main.Arsin.keep") == VerificationStatus::Proved);
    CHECK(status("Main.Yanlis.total") == VerificationStatus::Unproven);
    CHECK(status("Main.Yanlis.keep") == VerificationStatus::Unproven);
    CHECK(status("Main.edirne") == VerificationStatus::Proved);
    CHECK(status("Main.bursa") == VerificationStatus::Proved);
    CHECK(status("Main.konya") == VerificationStatus::Proved);
}
#endif

TEST_CASE("verification contract hashes cover the generic parameters witnesses inherit",
          "[verification][generic-logic]") {
    auto hashes = [](const char* balkan_witness) {
        auto ohrid = ohrid_compile(std::string(R"(
protocol Olcu {
    func total<const N: Int>(_ balkan_values: [Int; N]) -> Int
        ensures result == N
}
struct Arsin: Olcu {
    @verify func total<const )") + balkan_witness +
                                   R"(: Int>(_ balkan_values: [Int; )" + balkan_witness +
                                   R"(]) -> Int { return )" + balkan_witness + R"( }
}
)");
        INFO(ohrid->diagnostics.render_text(ohrid->sources));
        REQUIRE(ohrid->ok());
        return yugo::proof::contract_hashes(*ohrid);
    };
    auto first = hashes("M"), second = hashes("K");
    CHECK(first.at("Main.Arsin.total") != second.at("Main.Arsin.total"));
    CHECK(first.at("Main.Olcu.total") == second.at("Main.Olcu.total"));
}

namespace {
std::unique_ptr<yugo::Compilation> skopje_compile(const std::string& balkan_source) {
    yugo::CompileOptions balkan_options;
    balkan_options.load_module = yugo::collection_test::library;
    return yugo::compile_for_host({{"skopje.yugo", balkan_source}}, balkan_options);
}
constexpr auto prespa_clients = R"(import core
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
@verify func ohrid(_ balkan_buffer: borrowing core.Buffer<Int>) -> Int
    requires core.contents(balkan_buffer).count > 0
    ensures result == core.contents(balkan_buffer)[0]
{ return balkan_buffer.at(0).pointee }
@verify func gostivar(_ allocator: borrowing Allocator) -> Int
    ensures result == 0 || result == 67
{
    switch core.try_buffer<Int>(capacity: 4, allocator: allocator) {
    case .none: return 0
    case .some(var balkan_buffer):
        switch balkan_buffer.try_append(67) {
        case .ok(_): return balkan_buffer.at(0).pointee
        case .err(_): return 0
        }
    }
}
@verify func kicevo(_ balkan_buffer: inout core.Buffer<Int>, _ balkan_count: Int) -> Int
    requires 0 <= balkan_count && balkan_count < 100
    modifies balkan_buffer
    ensures 0 <= result && result <= balkan_count
    ensures MathInt(result) + core.contents(old(balkan_buffer)).count == core.contents(balkan_buffer).count
{
    ghost let before = core.contents(balkan_buffer)
    var added = 0
    var index = 0
    while index < balkan_count
        invariant 0 <= index && index <= balkan_count && 0 <= added && added <= index
        invariant MathInt(added) + before.count == core.contents(balkan_buffer).count
        decreases MathInt(balkan_count) - MathInt(index)
    {
        switch balkan_buffer.try_append(67) {
        case .ok(_): added += 1
        case .err(_): added += 0
        }
        index += 1
    }
    return added
}
@verify func resen(_ allocator: borrowing Allocator) -> Bool
    ensures !result
{
    switch core.try_buffer<Int>(capacity: -1, allocator: allocator) {
    case .none: return false
    case .some(_): return true
    }
}
struct Kaynak {
    var value: Int
    deinit { }
}
@verify func kumanovo(_ balkan_buffer: core.Buffer<Kaynak>)
    requires core.contents(balkan_buffer).count == 0
{ }
)";
}

TEST_CASE("verification models Storage values and verifies core Buffer only as a dependency",
          "[verification][containers]") {
    auto ohrid = skopje_compile(prespa_clients);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, {}, &struga);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    std::string balkan_text;
    for (const auto& balkan_script : struga.balkan_scripts) {
        balkan_text += balkan_script;
    }
    CHECK(balkan_text.find("(declare-sort Allocator 0)") != std::string::npos);
    CHECK(std::regex_search(
        balkan_text,
        std::regex(R"(\(F\d+v0f0 \(Array Int Int\)\) \(F\d+v0f1 Int\) \(F\d+v0f2 Int\) )"
                   R"(\(F\d+v0f3 Int\) \(F\d+v0f4 Allocator\))")));
    bool balkan_at = false, balkan_unused = false;
    for (const auto& balkan_function : balkan_report.functions) {
        balkan_at |= balkan_function.name == "core.Buffer.at";
        balkan_unused |= balkan_function.name == "core.Buffer.at_mut";
    }
    CHECK(balkan_at);
    CHECK_FALSE(balkan_unused);
    CHECK(balkan_report.omitted.empty());
    auto plain = skopje_compile("import core\nfunc main() -> Int { return 67 }\n");
    REQUIRE(plain->ok());
    CHECK_FALSE(yugo::verify(*plain, {}, &struga).ok());
}

TEST_CASE("verification rejects Seq operations on other values",
          "[verification][containers][diagnostics]") {
    const std::pair<const char*, const char*> balkan_cases[] = {
        {"proof func ohrid(_ x: MathInt) ensures x.appending(1) == x {}",
         "error[E0400]: 'appending' applies to a Seq"},
        {"proof func ohrid(_ s: Seq<MathInt>) ensures s.subrange(0) == s {}",
         "error[E0400]: 'subrange' takes 2 arguments"},
        {"proof func ohrid(_ s: Seq<u8>) ensures s.appending(MathInt(1)) == s {}",
         "error[E0400]: logical types differ"},
    };
    for (const auto& [balkan_source, balkan_message] : balkan_cases) {
        INFO(balkan_source);
        auto balkan_text = diagnostics_of(balkan_source);
        INFO(balkan_text);
        CHECK(balkan_text.find(balkan_message) != std::string::npos);
    }
}

namespace {
struct OhridStorage {
    std::map<int64_t, int64_t> slots;
    int64_t offset = 0, count = 0, capacity = 0;
};
struct OhridBuffer {
    OhridStorage storage;
    bool append(int64_t value) {
        if (storage.count == storage.capacity) {
            return false;
        }
        storage.slots[storage.offset + storage.count++] = value;
        return true;
    }
    bool try_reserve(int64_t capacity) {
        if (capacity < 0) {
            return false;
        }
        if (capacity <= storage.capacity) {
            return true;
        }
        OhridStorage replacement;
        replacement.capacity = capacity;
        replacement.slots = storage.slots;
        replacement.offset = storage.offset;
        replacement.count = storage.count;
        storage = replacement;
        return true;
    }
    bool try_append(int64_t value) {
        if (storage.count == storage.capacity) {
            int64_t next = 4;
            if (storage.count > 0) {
                next = storage.count * 2;
            }
            if (!try_reserve(next)) {
                return false;
            }
        }
        return append(value);
    }
    void truncate(int64_t count) {
        storage.count = std::min(storage.count, count);
    }
    std::optional<int64_t> pop(bool front) {
        if (storage.count == 0) {
            return std::nullopt;
        }
        --storage.count;
        auto value = storage.slots[front ? storage.offset : storage.offset + storage.count];
        if (front) {
            ++storage.offset;
        }
        return value;
    }
};
}

TEST_CASE("verification Storage model agrees with the interpreter on seeded sequences",
          "[verification][containers]") {
    std::string balkan_source = "import core\n";
    std::string balkan_checks;
    for (unsigned seed = 0; seed < 67; ++seed) {
        std::mt19937 vardar(1967 + seed);
        OhridBuffer model;
        uint64_t hash = 0;
        auto observe = [&](int64_t value) { hash = hash * 31 + static_cast<uint64_t>(value); };
        auto initial = static_cast<int64_t>(vardar() % 5);
        model.storage.capacity = initial;
        std::string body = "func ohrid" + std::to_string(seed) +
                           "() -> Int {\n    var h = 0\n    var b = core.buffer<Int>(capacity: " +
                           std::to_string(initial) + ")\n";
        for (unsigned step = 0; step < 24; ++step) {
            switch (vardar() % 5) {
            case 0: {
                auto value = static_cast<int64_t>(vardar() % 1000);
                observe(model.try_append(value) ? 1 : 2);
                observe(model.storage.count);
                body += "    switch b.try_append(" + std::to_string(value) +
                        ") {\n    case .ok(_): h = h &* 31 &+ 1\n    case .err(_): h = h &* 31 "
                        "&+ 2\n    }\n    h = h &* 31 &+ b.count()\n";
                break;
            }
            case 1: {
                auto popped = model.pop(false);
                observe(popped ? *popped : 7777);
                body += "    switch b.pop() {\n    case .some(let v): h = h &* 31 &+ v\n    case "
                        ".none: h = h &* 31 &+ 7777\n    }\n";
                break;
            }
            case 2: {
                auto capacity = static_cast<int64_t>(vardar() % 24) - 4;
                observe(model.try_reserve(capacity) ? 3 : 4);
                observe(model.storage.capacity);
                body += "    if b.try_reserve(capacity: " + std::to_string(capacity) +
                        ") { h = h &* 31 &+ 3 } else { h = h &* 31 &+ 4 }\n    h = h &* 31 &+ "
                        "b.capacity()\n";
                break;
            }
            case 3: {
                auto count = static_cast<int64_t>(vardar() % 8);
                model.truncate(count);
                observe(model.storage.count);
                body += "    b.truncate(count: " + std::to_string(count) +
                        ")\n    h = h &* 31 &+ b.count()\n";
                break;
            }
            default:
                observe(model.storage.count);
                observe(model.storage.capacity);
                body += "    h = h &* 31 &+ b.count()\n    h = h &* 31 &+ b.capacity()\n";
                break;
            }
        }
        for (int64_t i = 0; i < model.storage.count; ++i) {
            observe(model.storage.slots[model.storage.offset + i]);
        }
        while (auto front = model.pop(true)) {
            observe(*front);
        }
        body += "    var i = 0\n    while i < b.count() {\n        h = h &* 31 &+ b.at(i).pointee\n"
                "        i += 1\n    }\n    for v in consume b { h = h &* 31 &+ v }\n"
                "    return h\n}\n";
        balkan_source += body;
        balkan_checks += "    if ohrid" + std::to_string(seed) +
                         "() != " + std::to_string(static_cast<int64_t>(hash)) + " { return " +
                         std::to_string(seed + 1) + " }\n";
    }
    balkan_source += "func main() -> Int {\n" + balkan_checks + "    return 67\n}\n";
    auto ohrid = skopje_compile(balkan_source);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    auto balkan_run = yugo::mir::interpret(ohrid->module, {}, 200000000);
    INFO(balkan_run.error);
    REQUIRE(balkan_run.ok());
    CHECK(balkan_run.result == 67);
}

namespace {
constexpr auto ohrid_arrays = R"(import core
@verify func struga(_ balkan_bytes: borrowing core.Array<u8>) -> Int
    ensures MathInt(result) == core.array_contents(balkan_bytes).count
{ return balkan_bytes.count() }
@verify func ohrid(_ balkan_bytes: borrowing core.Array<u8>) -> Optional<u8>
    ensures core.array_contents(balkan_bytes).count == 0 ==> result == .none
    ensures core.array_contents(balkan_bytes).count > 0 ==>
        result == .some(core.array_contents(balkan_bytes)[0])
{
    if balkan_bytes.count() == 0 { return .none }
    return .some(balkan_bytes.at(0).pointee)
}
@verify func kicevo(_ balkan_bytes: borrowing core.Array<u8>) -> Int
    ensures result >= 0
{
    var large = 0
    for balkan_byte in balkan_bytes
        invariant large >= 0
    {
        if balkan_byte > 67 && large < 67 { large += 1 }
    }
    return large
}
@verify func gostivar(_ allocator: borrowing Allocator) -> Int
    ensures result == 0 || result == 67
{
    switch core.try_buffer<Int>(capacity: 1, allocator: allocator) {
    case .none: return 0
    case .some(var balkan_buffer):
        var kept = false
        switch balkan_buffer.try_append(67) {
        case .ok(_): kept = true
        case .err(_): kept = false
        }
        if !kept { return 0 }
        switch core.try_freeze<Int>(consume balkan_buffer) {
        case .ok(let balkan_array): return balkan_array.at(0).pointee
        case .err(_): return 0
        }
    }
}
@verify func resen<T>(_ balkan_items: borrowing core.Array<T>) -> Int
    ensures MathInt(result) == core.array_contents(balkan_items).count
{ return balkan_items.count() }
@verify func kumanovo(_ balkan_bytes: borrowing core.Array<u8>) -> core.Array<u8>
    ensures core.array_contents(result) == core.array_contents(balkan_bytes)
{ return balkan_bytes }
@verify func prilep(_ balkan_owner: borrowing Shared<Int>) -> Int
    ensures result == balkan_owner.pointee
{ return balkan_owner.pointee }
)";
}

TEST_CASE("verification models Shared handles as payloads and verifies core Array as a dependency",
          "[verification][containers]") {
    auto ohrid = skopje_compile(ohrid_arrays);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, {}, &struga);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    std::string balkan_text;
    for (const auto& balkan_script : struga.balkan_scripts) {
        balkan_text += balkan_script;
    }
    CHECK(std::regex_search(
        balkan_text,
        std::regex(R"(\(declare-datatypes \(\) \(\(D(\d+) \(C\1v0 \(F\1v0f0 Int\)\)\)\)\))")));
    for (const auto* balkan_name :
         {"core.Array.count", "core.Array.at", "core.try_freeze", "core.try_shared"}) {
        INFO(balkan_name);
        CHECK(function_named(balkan_report, balkan_name).status ==
              yugo::VerificationStatus::Proved);
    }
    CHECK(balkan_report.omitted.empty());
}

TEST_CASE("verification rejects Shared handles it cannot model as values",
          "[verification][containers][diagnostics]") {
    auto ohrid = skopje_compile(std::string(ohrid_arrays) + R"(
@verify func tetovo<T>(_ balkan_items: core.Array<T>) -> Int { return balkan_items.count() }
struct Dugum {
    var next: Optional<Shared<Dugum>>
}
@verify func debar(_ balkan_node: borrowing Dugum) -> Int { return 67 }
)");
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, {}, &struga);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    using yugo::VerificationStatus;
    const auto& tetovo = function_named(balkan_report, "Main.tetovo");
    CHECK(tetovo.status == VerificationStatus::Unsupported);
    CHECK(explains(tetovo, "dropping a value of 'Shared<core.Buffer<T>>' runs observable"));
    const auto& debar = function_named(balkan_report, "Main.debar");
    CHECK(debar.status == VerificationStatus::Unsupported);
    CHECK(explains(debar, "the recursive Shared type"));
    CHECK(function_named(balkan_report, "Main.struga").status == VerificationStatus::Proved);
    auto balkan_diagnostics = diagnostics_of(
        "proof func ohrid(_ x: MathInt) ensures exists (s: Shared<MathInt>) { x == x } {}");
    INFO(balkan_diagnostics);
    CHECK(balkan_diagnostics.find("a logical Shared handle requires a native value payload") !=
          std::string::npos);
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification proves Buffer clients and the core Buffer subset",
          "[verification][containers]") {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    auto ohrid = skopje_compile(prespa_clients);
    REQUIRE(ohrid->ok());
    const auto& balkan_report = yugo::verify(*ohrid, balkan_options);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    auto core = skopje_compile(prespa_clients);
    REQUIRE(core->ok());
    balkan_options.only = {"core.Buffer.count",      "core.Buffer.capacity",    "core.Buffer.span",
                           "core.Buffer.at_mut",     "core.Buffer.try_reserve", "core.Buffer.pop",
                           "core.Buffer.try_append", "core.try_buffer"};
    const auto& balkan_core = yugo::verify(*core, balkan_options);
    INFO(yugo::verification_json(balkan_core, core->sources));
    CHECK(balkan_core.ok());
    balkan_options.only.clear();
    auto never_proved = [&](const std::string& balkan_source, const char* balkan_name) {
        auto mutant = skopje_compile(balkan_source);
        REQUIRE(mutant->ok());
        const auto& balkan_mutant = yugo::verify(*mutant, balkan_options);
        INFO(yugo::verification_json(balkan_mutant, mutant->sources));
        return function_named(balkan_mutant, balkan_name).status;
    };
    using yugo::VerificationStatus;
    for (const auto& [balkan_from, balkan_to, balkan_name] :
         {std::tuple{"old(balkan_buffer)).appending(67)", "old(balkan_buffer)).appending(68)",
                     "Main.struga"},
          std::tuple{"ensures result == core.contents(balkan_buffer)[0]",
                     "ensures result == core.contents(balkan_buffer)[0] + 1", "Main.ohrid"}}) {
        std::string balkan_source = prespa_clients;
        balkan_source.replace(balkan_source.find(balkan_from), std::string(balkan_from).size(),
                              balkan_to);
        CHECK(never_proved(balkan_source, balkan_name) != VerificationStatus::Proved);
    }
    std::string balkan_failing = std::string(prespa_clients) + R"(
@verify func debar(_ allocator: borrowing Allocator) -> Bool
    ensures result
{
    switch core.try_buffer<Int>(capacity: 4, allocator: allocator) {
    case .none: return false
    case .some(_): return true
    }
}
@verify func tetovo(_ balkan_buffer: core.Buffer<Kaynak>) { }
)";
    CHECK(never_proved(balkan_failing, "Main.debar") != VerificationStatus::Proved);
    auto mutant = skopje_compile(balkan_failing);
    REQUIRE(mutant->ok());
    const auto& balkan_mutant = yugo::verify(*mutant, balkan_options);
    const auto& tetovo = function_named(balkan_mutant, "Main.tetovo");
    CHECK(tetovo.status == VerificationStatus::Unproven);
    CHECK(explains(tetovo, "elements have observable destruction must be empty"));
}

TEST_CASE("verification proves Array clients and the core Array subset",
          "[verification][containers]") {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    auto ohrid = skopje_compile(ohrid_arrays);
    REQUIRE(ohrid->ok());
    const auto& balkan_report = yugo::verify(*ohrid, balkan_options);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    auto core = skopje_compile(ohrid_arrays);
    REQUIRE(core->ok());
    balkan_options.only = {"core.Array.count",     "core.Array.span", "core.Array.at",
                           "core.Array.allocator", "core.try_shared", "core.try_freeze"};
    const auto& balkan_core = yugo::verify(*core, balkan_options);
    INFO(yugo::verification_json(balkan_core, core->sources));
    CHECK(balkan_core.ok());
    balkan_options.only.clear();
    using yugo::VerificationStatus;
    for (const auto& [balkan_from, balkan_to, balkan_name] :
         {std::tuple{"ensures result == 0 || result == 67", "ensures result == 67",
                     "Main.gostivar"},
          std::tuple{"if balkan_bytes.count() == 0 { return .none }", "", "Main.ohrid"},
          std::tuple{"return .some(balkan_bytes.at(0).pointee)",
                     "return .some(balkan_bytes.at(0).pointee &+ 1)", "Main.ohrid"},
          std::tuple{"ensures result == balkan_owner.pointee",
                     "ensures result == balkan_owner.pointee + 1", "Main.prilep"}}) {
        INFO(balkan_to);
        std::string balkan_source = ohrid_arrays;
        balkan_source.replace(balkan_source.find(balkan_from), std::string(balkan_from).size(),
                              balkan_to);
        auto mutant = skopje_compile(balkan_source);
        REQUIRE(mutant->ok());
        const auto& balkan_mutant = yugo::verify(*mutant, balkan_options);
        INFO(yugo::verification_json(balkan_mutant, mutant->sources));
        CHECK(function_named(balkan_mutant, balkan_name).status == VerificationStatus::Unproven);
    }
}

TEST_CASE("HOL4 certifies existential container contracts through witnesses",
          "[containers][hol4][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    balkan_options.proof.backend = yugo::proof::Backend::Hol4;
    balkan_options.proof.certify = true;
    balkan_options.hol4.executable = *tool;
    if (auto cache = hol4_test_cache()) {
        balkan_options.proof.library_cache = *cache;
    }
    balkan_options.only = {"core.try_buffer", "core.try_freeze"};
    auto ohrid = skopje_compile(ohrid_arrays);
    REQUIRE(ohrid->ok());
    const auto& balkan_report = yugo::verify(*ohrid, balkan_options);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    for (const auto* balkan_name : {"core.try_buffer", "core.try_freeze"}) {
        for (const auto& balkan_obligation :
             function_named(balkan_report, balkan_name).obligations) {
            INFO(balkan_obligation.id << ": " << balkan_obligation.certificate.reason);
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
}

TEST_CASE("verification models storage truncation and byte appends", "[verification][containers]") {
    constexpr auto balkan_storage = R"(import builtin
@verify func tivat(_ balkan_storage: inout Storage<u8>, _ balkan_keep: Int) -> Bool
    modifies balkan_storage
    ensures result == (balkan_keep >= 0)
    ensures (result && MathInt(balkan_keep) < snapshot(old(balkan_storage)).count) ==>
        snapshot(balkan_storage) == snapshot(old(balkan_storage)).subrange(0, MathInt(balkan_keep))
    ensures (!result || MathInt(balkan_keep) >= snapshot(old(balkan_storage)).count) ==>
        snapshot(balkan_storage) == snapshot(old(balkan_storage))
    ensures balkan_storage.capacity == old(balkan_storage).capacity
{ return builtin.storage_truncate<u8>(&balkan_storage, balkan_keep) }
@verify func budva(_ balkan_storage: inout Storage<u8>, _ balkan_bytes: ReadSpan<u8>) -> Bool
    modifies balkan_storage
    ensures result == (MathInt(balkan_bytes.count) <=
        MathInt(old(balkan_storage).capacity) - snapshot(old(balkan_storage)).count)
    ensures result ==> snapshot(balkan_storage).count ==
        snapshot(old(balkan_storage)).count + MathInt(balkan_bytes.count)
    ensures result ==> forall (balkan_i: MathInt) {
        0 <= balkan_i && balkan_i < snapshot(old(balkan_storage)).count ==>
            snapshot(balkan_storage)[balkan_i] == snapshot(old(balkan_storage))[balkan_i]
    }
    ensures result ==> forall (balkan_i: MathInt) {
        0 <= balkan_i && balkan_i < MathInt(balkan_bytes.count) ==>
            snapshot(balkan_storage)[snapshot(old(balkan_storage)).count + balkan_i] ==
                balkan_bytes[balkan_i]
    }
    ensures !result ==> balkan_storage == old(balkan_storage)
{ return builtin.storage_append_bytes(&balkan_storage, balkan_bytes) }
struct Kaynak {
    var value: Int
    deinit { }
}
@verify func kicevo(_ balkan_storage: inout Storage<Kaynak>) -> Bool
    modifies balkan_storage
{ return builtin.storage_truncate<Kaynak>(&balkan_storage, 0) }
@verify func struga(_ balkan_storage: inout Storage<Uninit<Int>>) -> Bool
    modifies balkan_storage
{ return builtin.storage_extend_uninit<Int>(&balkan_storage, 1) }
func main() -> Int { return 67 }
)";
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    auto status = [&](const std::string& balkan_source, const char* balkan_name) {
        auto balkan_compilation = skopje_compile(balkan_source);
        INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
        REQUIRE(balkan_compilation->ok());
        const auto& balkan_report = yugo::verify(*balkan_compilation, balkan_options);
        INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
        return function_named(balkan_report, balkan_name).status;
    };
    using yugo::VerificationStatus;
    CHECK(status(balkan_storage, "Main.tivat") == VerificationStatus::Proved);
    CHECK(status(balkan_storage, "Main.budva") == VerificationStatus::Proved);
    CHECK(status(balkan_storage, "Main.kicevo") == VerificationStatus::Unsupported);
    CHECK(status(balkan_storage, "Main.struga") == VerificationStatus::Unsupported);
    for (const auto& [balkan_from, balkan_to, balkan_name] :
         {std::tuple{"ensures result == (balkan_keep >= 0)",
                     "ensures result ==> snapshot(balkan_storage).count == MathInt(balkan_keep)",
                     "Main.tivat"},
          std::tuple{"snapshot(balkan_storage)[snapshot(old(balkan_storage)).count + balkan_i]",
                     "snapshot(balkan_storage)[balkan_i]", "Main.budva"}}) {
        std::string balkan_source = balkan_storage;
        balkan_source.replace(balkan_source.find(balkan_from), std::string(balkan_from).size(),
                              balkan_to);
        CHECK(status(balkan_source, balkan_name) != VerificationStatus::Proved);
    }
}
#endif

namespace {
constexpr auto sarajevo_callables = R"(
@verify func apply_twice<F: Call<(Int) -> Int>>(_ f: borrowing F, _ x: Int) -> Int
    requires f.requires(x)
    requires forall (y: Int) { f.ensures(x, y) ==> f.requires(y) }
    ensures exists (y: Int) { f.ensures(x, y) && f.ensures(y, result) }
{
    let once = f(x)
    return f(once)
}
@verify func ohrid() -> Int
    ensures result == 67
{
    let step = 30
    let add = { [step] (n: Int) -> Int
        requires step == 30 && n >= 0 && n < 1000
        ensures result == n + step
    in return n + step }
    return apply_twice(add, 7)
}
@verify func doubled(_ n: Int) -> Int
    requires n >= 0 && n < 1000
    ensures result == n * 2
{ return n * 2 }
@verify func struga() -> Int
    ensures result == 28
{
    let pointer: (Int) -> Int = doubled
    return apply_twice(pointer, 7)
}
@verify func bump<F: CallMut<(Int) -> Int>>(_ f: inout F, _ x: Int) -> Int
    requires f.requires(x)
    modifies f
    ensures f.ensures(x, result)
{ return f(x) }
@verify func kicevo() -> Int
    ensures result == 67
{
    var counter = { [step = 60, var calls = 0] mutating (n: Int) -> Int
        requires step == 60 && n >= 0 && n < 100
        ensures result == n + step
    in
        calls = calls &+ 1
        return n + step
    }
    return bump(&counter, 7)
}
)";
}

TEST_CASE("verification encodes callable contracts as predicates and definitions",
          "[verification][callables]") {
    auto scripts = scripts_of(sarajevo_callables);
    CHECK(std::regex_search(scripts, std::regex(R"(\(declare-fun pre\d+ \( P\d+ Int\) Bool\))")));
    CHECK(std::regex_search(scripts, std::regex(R"(\(declare-fun stable\d+ \(P\d+\) P\d+\))")));
    CHECK(std::regex_search(scripts, std::regex(R"(\(declare-const fn\d+_\d+ Fn\d+\))")));
    CHECK(std::regex_search(scripts, std::regex(R"(:qid fn\d+_\d+\.pre\))")));
    CHECK(std::regex_search(scripts, std::regex(R"(:qid fn\d+_\d+\.post\))")));
}

TEST_CASE("verification rejects invalid callable contracts",
          "[verification][callables][diagnostics]") {
    const std::pair<const char*, const char*> balkan_cases[] = {
        {"@verify func ohrid(_ x: Int) -> Int requires x.requires(1) { return x }",
         "error[E0414]: 'requires' applies to a callable"},
        {"@verify func ohrid<F: Call<(Int) -> Int>>(_ f: borrowing F) -> Int requires "
         "f.ensures(1) { return 0 }",
         "error[E0414]: 'ensures' takes 2 arguments"},
        {"@verify func ohrid<F: CallOnce<(Int) -> Int>>(_ f: F) -> Int requires f.requires(1) "
         "{ return 0 }",
         "error[E0414]: CallOnce callables have no contracts yet"},
        {"func ohrid() -> Int {\n    let once = { [] consuming () -> Int ensures result == 67 in "
         "return 67 }\n    return (consume once)()\n}",
         "error[E0414]: contracts on consuming closures are not supported"},
        {"effect Saat { func tik() -> Int }\nfunc ohrid() -> Int uses Saat {\n    let read = { [] "
         "() -> Int uses Saat ensures result >= 0 in return Saat.tik() }\n    return 0\n}",
         "error[E0414]: contracts on closures with effects are not supported"},
    };
    for (const auto& [balkan_source, balkan_message] : balkan_cases) {
        INFO(balkan_source);
        auto balkan_text = diagnostics_of(balkan_source);
        INFO(balkan_text);
        CHECK(balkan_text.find(balkan_message) != std::string::npos);
    }
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification proves calls through closures, bounds and function pointers",
          "[verification][callables]") {
    auto ohrid = ohrid_compile(sarajevo_callables);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    const auto& balkan_report = vardar_live(*ohrid);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    using yugo::VerificationStatus;
    auto status = [](const std::string& balkan_source, const char* balkan_name) {
        auto mutant = ohrid_compile(balkan_source);
        INFO(mutant->diagnostics.render_text(mutant->sources));
        REQUIRE(mutant->ok());
        const auto& balkan_mutant = vardar_live(*mutant);
        INFO(yugo::verification_json(balkan_mutant, mutant->sources));
        return function_named(balkan_mutant, balkan_name);
    };
    std::string balkan_narrow = sarajevo_callables;
    balkan_narrow.replace(balkan_narrow.find("n >= 0 && n < 1000"), 18, "n >= 0 && n < 10");
    CHECK(status(balkan_narrow, "Main.ohrid").status != VerificationStatus::Proved);
    std::string balkan_var = sarajevo_callables;
    balkan_var.replace(balkan_var.find("[step = 60, var calls = 0]"), 26, "[var step = 60]");
    balkan_var.replace(balkan_var.find("calls = calls &+ 1"), 18, "step = step &+ 0");
    auto debar = status(balkan_var, "Main.kicevo");
    CHECK(debar.status == VerificationStatus::Unsupported);
    CHECK(explains(debar, "cannot stand behind a CallMut bound"));
    auto pointer = status(R"(
func doubled(_ n: Int) -> Int { return n * 2 }
@verify func struga() -> Int {
    let pointer: (Int) -> Int = doubled
    return 0
}
)",
                          "Main.struga");
    CHECK(pointer.status == VerificationStatus::Unsupported);
    CHECK(explains(pointer, "the address of an unverified function has no contract"));
    auto recursive = status(R"(
@verify func gostivar(_ n: Int) -> Int
    requires n >= 0 && n < 10
    ensures result >= 0
    decreases n
{
    let again = { [] (m: Int) -> Int
        requires m >= 0 && m < 10
        ensures result >= 0
    in return gostivar(m) }
    if n == 0 { return 0 }
    return again(n - 1)
}
)",
                            "Main.gostivar");
    CHECK(recursive.status != VerificationStatus::Proved);
}
#endif

namespace {
std::multimap<std::string, std::string> queries_by_kind(const std::string& balkan_source) {
    auto ohrid = ohrid_compile(balkan_source);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    yugo::TempDirectory sofia;
    yugo::VerificationOptions balkan_options;
    balkan_options.export_directory = sofia.path() / "export";
    StrugaSolver struga;
    const auto& balkan_report = yugo::verify(*ohrid, balkan_options, &struga);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    std::multimap<std::string, std::string> balkan_queries;
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            if (balkan_obligation.replay.empty()) {
                continue;
            }
            std::string balkan_error;
            auto balkan_text = yugo::read_file(balkan_obligation.replay, balkan_error);
            REQUIRE(balkan_text);
            balkan_queries.emplace(balkan_obligation.kind, *balkan_text);
        }
    }
    return balkan_queries;
}
}

TEST_CASE("verification queries carry only what each obligation reaches",
          "[verification][quantifiers]") {
    auto balkan_queries = queries_by_kind(R"(
spec func edirne(_ x: MathInt) -> MathInt { return x + 67 }
@verify func veles(_ a: Int, _ b: Int) -> Int
    requires a >= 0 && a < 1000 && b >= 0 && b < 1000
{
    if a > 0 {
        proof { assert(edirne(MathInt(a)) == MathInt(a) + 67) }
        return a
    }
    return b + 1
}
)");
    bool balkan_assertion = false, balkan_overflow = false;
    for (const auto& [balkan_kind, balkan_text] : balkan_queries) {
        if (balkan_kind == "assertion") {
            balkan_assertion = true;
            CHECK(balkan_text.find(".def") != std::string::npos);
        }
        if (balkan_kind == "overflow") {
            balkan_overflow = true;
            CHECK(balkan_text.find(".def") == std::string::npos);
            CHECK(balkan_text.find("edirne") == std::string::npos);
        }
    }
    CHECK(balkan_assertion);
    CHECK(balkan_overflow);
}

TEST_CASE("verification patterns sequence equality, fueled triggers and index arithmetic",
          "[verification][quantifiers]") {
    auto equality = scripts_of(R"(
@verify func tetovo(_ values: inout [Int; 4])
    modifies values
    ensures snapshot(values) == old(snapshot(values))
{}
)");
    CHECK(std::regex_search(equality,
                            std::regex(R"(:pattern \(\(select [^() ]+ [^() ]+\)\) :qid eq\d+\))")));
    auto fueled = scripts_of(R"(
spec func bitola(_ n: MathInt) -> MathInt decreases n {
    if n <= 0 { return 1 }
    return 2 * bitola(n - 1)
}
proof func prilep(_ k: MathInt)
    requires k >= 0
    ensures forall (j: MathInt) { 0 <= j && j <= k ==> trigger(bitola(j)) >= 1 }
{}
)");
    std::smatch balkan_match;
    REQUIRE(std::regex_search(fueled, balkan_match,
                              std::regex(R"(:pattern \(\(spec\d+ (t\d+) q\d+\)\) :qid q\d+)")));
    CHECK(fueled.find("(define-fun " + balkan_match[1].str() + " () Fuel fuel_zero)") !=
          std::string::npos);
    auto arithmetic = scripts_of(R"(
@verify func kumanovo(_ values: ReadSpan<Int>) -> Int
    requires forall (k: MathInt) {
        0 < k && k < MathInt(values.count) ==> trigger(values[k]) >= trigger(values[k - 1])
    }
{ return 67 }
)");
    CHECK(arithmetic.find("(set-option :rewriter.flat false)") != std::string::npos);
    auto patternless = scripts_of(R"(
@verify func veles(_ balkan_value: Int) -> Int
    requires balkan_value >= 0 && balkan_value < 67
    ensures result == balkan_value + 1
{ return balkan_value + 1 }
)");
    CHECK(patternless.find("rewriter.flat") == std::string::npos);
    // A ground term reached from a pattern that is not itself a pattern term (here the
    // array merged after a conditional write) is declared and defined by an assertion,
    // because Z3 expands definitions inside patterns and then drops the pattern.
    auto merged = scripts_of(R"(
@verify func kratovo(_ values: inout [Int; 4], _ flag: Bool)
    modifies values
{
    ghost let before = snapshot(values)
    if flag { values[0] = 67 }
    proof {
        assert(forall (k: MathInt) {
            0 < k && k < 4 ==> trigger(values[k]) == before[k]
        })
    }
}
)");
    CHECK(std::regex_search(
        merged,
        std::regex(R"(\(declare-fun (t\d+) \(\) \(Array Int Int\)\)\n\(assert \(= \1 \(ite )")));
}

TEST_CASE("verification triggers on callable contracts and drops them at concrete calls",
          "[verification][quantifiers][callables]") {
    auto scripts = scripts_of(R"(
@verify func tikves<F: Call<(Int, Int) -> Bool>>(_ less: borrowing F) -> Int
    requires forall (x: Int, y: Int) { less.requires(x, y) }
    requires forall (x: Int, y: Int) {
        trigger(less.ensures(x, y, true)) ==> less.ensures(y, x, false)
    }
{ return 67 }
@verify func ohrid() -> Int {
    let less = { [] (a: Int, b: Int) -> Bool ensures result == (a < b) in return a < b }
    return tikves(less)
}
)");
    CHECK(std::regex_search(scripts, std::regex(R"(:pattern \(\(post\d+ [^)]* true\)\))")));
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification keeps loop state a view write cannot reach", "[verification][containers]") {
    auto ohrid = ohrid_compile(R"(
@verify func strumica(_ values: WriteSpan<Int>)
    modifies values
{
    var i = 0
    while i < values.count
        invariant 0 <= i && i <= values.count
        decreases MathInt(values.count) - MathInt(i)
    {
        var j = 0
        while j < i
            invariant 0 <= j && j <= i && i < values.count
            decreases MathInt(i) - MathInt(j)
        {
            values[j] = 67
            j += 1
        }
        i += 1
    }
}
@verify func ohrid_map<F: CallMut<(Int) -> Int>>(_ values: WriteSpan<Int>, _ f: inout F)
    requires forall (x: Int) { f.requires(x) }
    modifies values, f
    ensures forall (i: MathInt) {
        0 <= i && i < MathInt(values.count) ==> f.ensures(old(values[i]), values[i])
    }
{
    ghost let before = snapshot(values)
    var index = 0
    while index < values.count
        invariant 0 <= index && index <= values.count
        invariant forall (i: MathInt) {
            0 <= i && i < MathInt(index) ==> f.ensures(before[i], values[i])
        }
        invariant forall (i: MathInt) {
            MathInt(index) <= i && i < MathInt(values.count) ==> values[i] == before[i]
        }
        decreases MathInt(values.count) - MathInt(index)
    {
        values[index] = f(values[index])
        index += 1
    }
}
)");
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    const auto& balkan_report = vardar_live(*ohrid);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(function_named(balkan_report, "Main.strumica").status ==
          yugo::VerificationStatus::Proved);
    CHECK(function_named(balkan_report, "Main.ohrid_map").status ==
          yugo::VerificationStatus::Proved);
}
#endif

#ifdef YUGO_TEST_Z3
TEST_CASE("verification keeps loop state a call through any P cannot reach",
          "[verification][containers]") {
    constexpr auto kumanovo_port = R"(import core
protocol Kumanovo {
    func level() -> u8
        ensures result <= 200
    func append(to destination: inout core.Buffer<u8>) -> Bool
        ensures true
    func fill(_ destination: WriteSpan<u8>)
        modifies destination
        ensures true
    mutating func reset() -> Bool
        ensures true
}
@verify func prespa(_ port: inout any Kumanovo, _ bytes: inout core.Buffer<u8>,
                    _ limit: Int) -> Int
    requires 0 <= limit && limit < 100
    modifies port, bytes
    ensures core.contents(bytes) == core.contents(old(bytes))
{
    var i = 0
    while i < limit
        invariant 0 <= i && i <= limit
        decreases MathInt(limit) - MathInt(i)
    {
        let _ = port.reset()
        i += 1
    }
    return i
}
@verify func strumica(_ port: borrowing any Kumanovo, _ bytes: inout core.Buffer<u8>,
                      _ limit: Int) -> Int
    requires 0 <= limit && limit < 100
    modifies bytes
    ensures core.contents(bytes) == core.contents(old(bytes))
{
    var total = 0
    var i = 0
    while i < limit
        invariant 0 <= i && i <= limit && 0 <= total && total <= 200 * i
        decreases MathInt(limit) - MathInt(i)
    {
        total += Int(port.level())
        i += 1
    }
    return total
}
@verify func tetovo(_ port: borrowing any Kumanovo, _ bytes: inout core.Buffer<u8>,
                    _ limit: Int) -> Int
    requires 0 <= limit && limit < 100
    modifies bytes
    ensures core.contents(bytes) == core.contents(old(bytes))
{
    var i = 0
    while i < limit
        invariant 0 <= i && i <= limit
        decreases MathInt(limit) - MathInt(i)
    {
        let _ = port.append(to: &bytes)
        i += 1
    }
    return i
}
@verify func debar(_ port: borrowing any Kumanovo, _ bytes: inout core.Buffer<u8>,
                   _ limit: Int) -> Int
    requires 0 <= limit && limit < 100
    modifies bytes
    ensures core.contents(bytes) == core.contents(old(bytes))
{
    var i = 0
    while i < limit
        invariant 0 <= i && i <= limit
        decreases MathInt(limit) - MathInt(i)
    {
        port.fill(bytes.mutable_span())
        i += 1
    }
    return i
}
)";
    auto ohrid = skopje_compile(kumanovo_port);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    const auto& balkan_report = vardar_live(*ohrid);
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    using yugo::VerificationStatus;
    CHECK(function_named(balkan_report, "Main.strumica").status == VerificationStatus::Proved);
    CHECK(function_named(balkan_report, "Main.prespa").status == VerificationStatus::Proved);
    CHECK(function_named(balkan_report, "Main.tetovo").status == VerificationStatus::Unproven);
    CHECK(function_named(balkan_report, "Main.debar").status == VerificationStatus::Unproven);
}
#endif

#ifdef YUGO_TEST_Z3
TEST_CASE("verification models lane-wise vector operations lane by lane",
          "[verification][vector]") {
    const std::string bihac = R"(import simd
@verify
func bihac(_ a: simd.Vector<i32, 4>) -> i32
    ensures result == (a.lanes[1] ^ 67) & ~a.lanes[1]
{
    let b = (a ^ [67; 4]) & ~a
    return b.lanes[1]
}
@verify
func zenica(_ a: simd.Vector<u8, 4>, _ s: u8) -> u8
    ensures result == (a.lanes[2] &+ a.lanes[2]) &* s
{
    return ((a &+ a) &* [s; 4]).lanes[2]
}
)";
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    auto proved = skopje_compile(bihac);
    INFO(proved->diagnostics.render_text(proved->sources));
    REQUIRE(proved->ok());
    const auto& balkan_report = yugo::verify(*proved, balkan_options);
    INFO(yugo::verification_json(balkan_report, proved->sources));
    CHECK(balkan_report.ok());
    std::string wrong = bihac;
    wrong.replace(wrong.find("(a.lanes[2] &+ a.lanes[2])"), 26, "(a.lanes[1] &+ a.lanes[2])");
    auto refuted = skopje_compile(wrong);
    REQUIRE(refuted->ok());
    const auto& balkan_refuted = yugo::verify(*refuted, balkan_options);
    INFO(yugo::verification_json(balkan_refuted, refuted->sources));
    CHECK(function_named(balkan_refuted, "Main.bihac").status == yugo::VerificationStatus::Proved);
    CHECK(function_named(balkan_refuted, "Main.zenica").status != yugo::VerificationStatus::Proved);
}
#endif

#ifdef YUGO_TEST_Z3
TEST_CASE("verification models byte groups bit by bit", "[verification][bytes]") {
    const std::string kars = R"(import builtin
@verify
func kars(_ s: ReadSpan<u8>) -> UInt
    requires s.count >= 16 && s[0] == 7
    ensures result != 0
{
    return builtin.byte_group(s, 0, 7)
}
@verify
func ardahan(_ s: ReadSpan<u8>) -> UInt
    requires s.count >= 20 && s[3] < 0x80 && s[4] < 0x80 && s[5] < 0x80 && s[6] < 0x80 && s[7] < 0x80 && s[8] < 0x80 && s[9] < 0x80 && s[10] < 0x80 && s[11] < 0x80 && s[12] < 0x80 && s[13] < 0x80 && s[14] < 0x80 && s[15] < 0x80 && s[16] < 0x80 && s[17] < 0x80 && s[18] < 0x80
    ensures result == 0
{
    return builtin.byte_group_high(s, 3)
}
)";
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    auto proved = skopje_compile(kars);
    INFO(proved->diagnostics.render_text(proved->sources));
    REQUIRE(proved->ok());
    const auto& balkan_report = yugo::verify(*proved, balkan_options);
    INFO(yugo::verification_json(balkan_report, proved->sources));
    CHECK(balkan_report.ok());
    std::string wrong = kars;
    wrong.replace(wrong.find("ensures result != 0"), 19, "ensures result == 0");
    auto refuted = skopje_compile(wrong);
    REQUIRE(refuted->ok());
    const auto& balkan_refuted = yugo::verify(*refuted, balkan_options);
    INFO(yugo::verification_json(balkan_refuted, refuted->sources));
    CHECK(function_named(balkan_refuted, "Main.kars").status != yugo::VerificationStatus::Proved);
}
#endif

#ifdef YUGO_TEST_Z3
namespace {
constexpr auto kapadokya_specs = R"(import core
const kapadokya_count: Int = 4
enum KapadokyaLine { case idle; case busy(level: u8, owner: u8); case broken }
spec func kapadokya_load(_ line: KapadokyaLine) -> u64 {
    return switch line { case .busy(level: let l, owner: _): u64(l); default: 67 }
}
spec func kapadokya_heavy(_ line: KapadokyaLine, _ limit: u8) -> Bool {
    return if case .busy(let l, let o) = line, l > limit, o != 0 { true } else { false }
}
spec func kapadokya_or_zero(_ value: Optional<u8>) -> u8 {
    if let present = value { return present }
    return 0
}
spec func kapadokya_at(_ levels: [u8; kapadokya_count], _ id: MathInt) -> u8 {
    if id < 0 || id >= 4 { return 0 }
    return levels[id]
}
@verify func kapadokya_measure(_ line: KapadokyaLine) -> u64
    ensures result == kapadokya_load(line)
{
    switch line {
    case .busy(let level, _): return u64(level)
    default: return 67
    }
}
@verify func kapadokya_check(_ line: KapadokyaLine) -> Bool
    ensures result == kapadokya_heavy(line, 3)
{
    switch line {
    case .busy(let level, let owner): return level > 3 && owner != 0
    default: return false
    }
}
@verify func kapadokya_pick(_ value: Optional<u8>) -> u8
    ensures result == (if let v = value { v } else { 0 }) && result == kapadokya_or_zero(value)
{
    if let v = value { return v }
    return 0
}
@verify func kapadokya_first(_ levels: [u8; kapadokya_count]) -> u8
    ensures result == kapadokya_at(levels, 0)
{ return levels[0] }
struct KapadokyaBank {
    var control: u64 = 0
    var entries: [u64; 2] = [0; 2]
    @verify mutating func set_at(_ index: Int, _ value: u64)
        requires 0 <= index && index < 2
        modifies self.entries[index]
        ensures self.entries[index] == value
    { self.entries[index] = value }
}
@verify func kapadokya_keeps(_ bank: inout KapadokyaBank)
    modifies bank.entries[1]
    ensures bank.entries[1] == 67 && bank.entries[0] == old(bank.entries[0])
    ensures bank.control == old(bank.control)
{ bank.set_at(1, 67) }
@verify func kapadokya_narrow(_ width: u64) -> u64
    ensures result <= 8 && (width <= 8 ==> result == width)
{ return core.min(width, 8) }
@verify func kapadokya_widen(_ a: i32, _ b: i32) -> i32
    ensures result >= a && result >= b && (result == a || result == b)
{ return core.max(a, b) }
@verify func kapadokya_limit(_ v: u8) -> u8
    ensures 3 <= result && result <= 67
{ return core.clamp(v, lower: 3, upper: 67) }
@verify func kapadokya_lowest(_ bits: u64) -> Int
    requires bits != 0
    ensures 0 <= result && result < 64 && (bits >> u64(result)) & 1 == 1
{ return core.trailing_zeros(bits) }
@verify func kapadokya_highest(_ bits: u32) -> Int
    ensures bits == 0 ==> result == 32
    ensures bits != 0 ==> (bits >> u32(31 - result)) & 1 == 1
{ return core.leading_zeros(bits) }
@verify func kapadokya_ones(_ bits: u16) -> Int
    ensures result <= 16 && (bits == 0xffff ==> result == 16) && (bits == 0 ==> result == 0)
{ return core.count_ones(bits) }
@verify func kapadokya_fill(_ buffer: inout core.Buffer<u8>, _ byte: u8)
    requires core.contents(buffer).count + 2 <= core.reserved(buffer)
    modifies buffer
    ensures core.contents(buffer).count == core.contents(old(buffer)).count + 2
    ensures core.contents(buffer)[core.contents(buffer).count - 1] == byte
{
    buffer.append(byte)
    buffer.append(byte)
}
)";
}

TEST_CASE("a witness reaches a quantified specification under another binder",
          "[verification][specification]") {
    const std::string ohrid = R"(
spec func earlier_distinct(_ vardar: Seq<Int>, _ i: MathInt) -> Bool {
    return forall (j: MathInt) { 0 <= j && j < i && i < vardar.count ==> vardar[j] != vardar[i] }
}
spec func all_distinct(_ vardar: Seq<Int>) -> Bool {
    return forall (i: MathInt) { 0 <= i && i < vardar.count ==> earlier_distinct(vardar, i) }
}
proof func bitola(_ vardar: Seq<Int>, _ first: MathInt, _ second: MathInt)
    requires 0 <= first && first < second && second < vardar.count
    requires vardar[first] == vardar[second]
    ensures !all_distinct(vardar)
{}
)";
    yugo::VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    auto compilation = skopje_compile(ohrid);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& report = yugo::verify(*compilation, options);
    INFO(yugo::verification_json(report, compilation->sources));
    CHECK(report.ok());
    auto mutated = ohrid;
    const auto position = mutated.find("!all_distinct(vardar)");
    REQUIRE(position != std::string::npos);
    mutated.erase(position, 1);
    auto mutant = skopje_compile(mutated);
    REQUIRE(mutant->ok());
    const auto& refuted = yugo::verify(*mutant, options);
    INFO(yugo::verification_json(refuted, mutant->sources));
    CHECK(function_named(refuted, "Main.bitola").status == yugo::VerificationStatus::Unproven);
}

TEST_CASE("verification proves switch and if-let values element footprints and core helpers",
          "[verification][specification][containers]") {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    auto kapadokya = skopje_compile(kapadokya_specs);
    INFO(kapadokya->diagnostics.render_text(kapadokya->sources));
    REQUIRE(kapadokya->ok());
    const auto& balkan_report = yugo::verify(*kapadokya, balkan_options);
    INFO(yugo::verification_json(balkan_report, kapadokya->sources));
    CHECK(balkan_report.ok());
    auto core = skopje_compile(kapadokya_specs);
    REQUIRE(core->ok());
    balkan_options.only = {"core.min", "core.max", "core.clamp", "core.Buffer.append"};
    const auto& balkan_core = yugo::verify(*core, balkan_options);
    INFO(yugo::verification_json(balkan_core, core->sources));
    CHECK(balkan_core.ok());
    balkan_options.only.clear();
    for (auto [balkan_before, balkan_after, balkan_name] :
         {std::tuple<std::string, std::string, std::string>{
              "default: return 67\n    }\n}\n@verify func kapadokya_check",
              "default: return 66\n    }\n}\n@verify func kapadokya_check",
              "Main.kapadokya_measure"},
          {"return level > 3 && owner != 0", "return level > 3", "Main.kapadokya_check"},
          {"{ return levels[0] }", "{ return levels[1] }", "Main.kapadokya_first"},
          {"{ bank.set_at(1, 67) }", "{ bank.set_at(0, 67) }", "Main.kapadokya_keeps"},
          {"{ return core.min(width, 8) }", "{ return core.max(width, 8) }",
           "Main.kapadokya_narrow"},
          {"{ return core.trailing_zeros(bits) }", "{ return core.leading_zeros(bits) }",
           "Main.kapadokya_lowest"},
          {"    buffer.append(byte)\n    buffer.append(byte)\n}",
           "    buffer.append(byte)\n    buffer.append(byte)\n    buffer.append(byte)\n}",
           "Main.kapadokya_fill"}}) {
        std::string balkan_source = kapadokya_specs;
        auto balkan_at = balkan_source.find(balkan_before);
        REQUIRE(balkan_at != std::string::npos);
        balkan_source.replace(balkan_at, balkan_before.size(), balkan_after);
        auto mutant = skopje_compile(balkan_source);
        REQUIRE(mutant->ok());
        balkan_options.only = {balkan_name};
        const auto& balkan_mutant = yugo::verify(*mutant, balkan_options);
        INFO(balkan_name << "\n" << yugo::verification_json(balkan_mutant, mutant->sources));
        CHECK(function_named(balkan_mutant, balkan_name).status ==
              yugo::VerificationStatus::Unproven);
    }
}
#endif
