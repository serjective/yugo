#include "../src/verify/artifacts.h"
#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/verify.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <random>
#include <sstream>

namespace {
std::unique_ptr<yugo::Compilation> sarajevo_compile(std::string balkan_source) {
    return yugo::compile_for_host({{"sarajevo.yugo", std::move(balkan_source)}});
}
std::string izmir_errors(const yugo::Compilation& balkan_compilation) {
    return balkan_compilation.diagnostics.render_json(balkan_compilation.sources);
}
}

TEST_CASE("verification specifications are typed and ghost code is erased",
          "[verification][frontend]") {
    auto sarajevo = sarajevo_compile(R"(
spec func bosphorus(_ x: MathInt) -> MathInt { return x + 1 }
proof func mostar(_ x: MathInt)
    ensures bosphorus(x) > x
{ assert(bosphorus(x) == x + 1) }
@verify
func belgrade(_ balkan_value: inout Int)
    requires 0 <= balkan_value && balkan_value < 67
    modifies balkan_value
    ensures MathInt(balkan_value) == MathInt(old(balkan_value)) + 1
{
    ghost let ankara: MathInt = MathInt(balkan_value)
    proof { mostar(ankara) }
    balkan_value += 1
    proof { assert(MathInt(balkan_value) == ankara + 1) }
}
)");
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    CHECK(sarajevo->proofs.functions.size() == 4);
    CHECK(sarajevo->semantics.functions.size() == 2);
    CHECK(sarajevo->proofs.bodies.at(1).checkpoints.size() == 3);
    CHECK(yugo::proof::validate(sarajevo->proofs, sarajevo->semantics.types, sarajevo->diagnostics));
}

TEST_CASE("verification logical errors do not need a solver", "[verification][diagnostics]") {
    for (const auto* balkan_source :
         {"@verify func izmir(_ x: Int) requires x { return }",
          "func izmir() { proof { assert(true) } }",
          "@verify func izmir(_ x: inout Int) { proof { x = 67 } }",
          "spec func izmir(_ x: MathInt) -> MathInt { var sofia = x; return sofia }",
          "proof func izmir() ensures false",
          "@verify func izmir() { ghost let sofia = 67; print(sofia) }",
          "@verify(\"unchecked\") func izmir() {}"}) {
        auto izmir = sarajevo_compile(balkan_source);
        INFO(balkan_source);
        CHECK_FALSE(izmir->ok());
    }
}

TEST_CASE("specification syntax rejects what has no logical value", "[verification][diagnostics]") {
    for (const auto& [ohrid_source, ohrid_message] :
         std::vector<std::pair<std::string, std::string>>{
             {"const ohrid_scale: f64 = 6.7\nspec func ohrid() -> Bool { return ohrid_scale == "
              "ohrid_scale }",
              "only Bool and integer constants"},
             {"spec func ohrid(_ values: WriteSpan<u8>) -> Bool { return true }",
              "WriteSpan has no logical meaning"},
             {"spec func ohrid() -> ReadSpan<u8> { return ohrid() }",
              "logical parameter type only"},
             {"struct Struga { var a: u8\n var b: u8 }\nspec func ohrid() -> Struga { return "
              "Struga(b: 1, a: 2) }",
              "expected field 'a' here"},
             {"struct Struga { var a: u8\n invariant a > 1 }\nspec func ohrid() -> Struga { "
              "return Struga(a: 2) }",
              "type invariant"},
             {"spec func ohrid(_ x: Int?) -> Int { return switch x { case .some(let y) where y > "
              "0: y; default: 0 } }",
              "without 'where'"},
             {"enum Ohrid { case kotor; case bar(u8) }\nspec func ohrid(_ x: Ohrid) -> u8 { return "
              "switch x { case .bar(let v): v } }",
              "must cover every enum case"},
             {"spec func ohrid(_ x: u8?) -> u8 { return if var y = x { y } else { 67 } }",
              "logical pattern bindings are immutable"},
             {"spec func ohrid<T>(_ a: T, _ b: T) -> Bool { return a < b }",
              "invalid logical binary operands"},
             {"@verify func ohrid(_ s: WriteSpan<u8>)\n    modifies s[0]\n{}",
              "a modifies element must be of a fixed array"}}) {
        auto sarajevo = sarajevo_compile(ohrid_source);
        INFO(ohrid_source);
        CHECK_FALSE(sarajevo->ok());
        CHECK(izmir_errors(*sarajevo).find(ohrid_message) != std::string::npos);
    }
}
TEST_CASE("specification conversions keep the executable label rules",
          "[verification][diagnostics]") {
    for (auto [balkan_source, balkan_code] :
         {std::pair{"spec func izmir(_ v: u64) -> u32 { return u32(exactly: v) }", "E0291"},
          std::pair{"spec func izmir(_ v: u64) -> MathInt { return MathInt(truncating: v) }",
                    "E0291"},
          std::pair{"spec func izmir(_ v: u32) -> Char { return Char(truncating: v) }", "E0400"}}) {
        auto izmir = sarajevo_compile(balkan_source);
        INFO(balkan_source);
        REQUIRE_FALSE(izmir->ok());
        CHECK(izmir->diagnostics.all()[0].code == balkan_code);
    }
}

TEST_CASE("verification loop metadata keeps canonical symbolic body points",
          "[verification][frontend]") {
    auto sarajevo = sarajevo_compile(R"(
@verify
func skopje(_ balkan_count: Int) -> Int
    requires 0 <= balkan_count && balkan_count < 67
    ensures result == balkan_count
{
    var edirne = 0
    while edirne < balkan_count
        invariant 0 <= edirne && edirne <= balkan_count
        decreases MathInt(balkan_count) - MathInt(edirne)
    { edirne += 1 }
    return edirne
}
)");
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    const auto& bosphorus = sarajevo->proofs.bodies.at(1).loops.begin()->second;
    CHECK(bool(bosphorus.header));
    CHECK(bool(bosphorus.body));
    CHECK(bool(bosphorus.exit));
    CHECK(bosphorus.invariants.size() == 1);
}

namespace {
class SarajevoSolver final : public yugo::VerificationSolver {
  public:
    yugo::VerificationStatus balkan_answer = yugo::VerificationStatus::Proved;
    size_t balkan_queries = 0;
    bool balkan_malformed = false;
    std::string identity() override {
        return "sarajevo-test-solver-1";
    }
    std::vector<yugo::SolverAnswer> solve(const std::vector<yugo::SolverQuery>& balkan_inputs,
                                          const yugo::VerificationLimits&) override {
        balkan_queries += balkan_inputs.size();
        if (balkan_malformed) {
            return {};
        }
        std::vector<yugo::SolverAnswer> balkan_results(balkan_inputs.size());
        for (auto& balkan_result : balkan_results) {
            balkan_result.status = balkan_answer;
        }
        return balkan_results;
    }
};
constexpr auto mostar_contract = R"(
@verify func mostar(_ balkan_n: Int) -> Int
    requires 0 <= balkan_n && balkan_n < 67
    ensures result == balkan_n + 1
{ return balkan_n + 1 }
@verify func belgrade(_ balkan_n: Int) -> Int
    requires 0 <= balkan_n && balkan_n < 67
    ensures result == balkan_n + 1
{ return mostar(balkan_n) }
)";
}

TEST_CASE("verification solver failures remain distinct and block callers", "[verification]") {
    for (auto balkan_status :
         {yugo::VerificationStatus::Unproven, yugo::VerificationStatus::Unknown,
          yugo::VerificationStatus::ResourceLimit, yugo::VerificationStatus::ToolError}) {
        auto sarajevo = sarajevo_compile(mostar_contract);
        REQUIRE(sarajevo->ok());
        SarajevoSolver izmir;
        izmir.balkan_answer = balkan_status;
        const auto& balkan_report = yugo::verify(*sarajevo, {}, &izmir);
        INFO(yugo::verification_json(balkan_report, sarajevo->sources));
        REQUIRE(balkan_report.functions.size() == 2);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.functions[0].status == balkan_status);
        CHECK(balkan_report.functions[1].status == yugo::VerificationStatus::Blocked);
    }
    auto sarajevo = sarajevo_compile(mostar_contract);
    SarajevoSolver izmir;
    izmir.balkan_malformed = true;
    const auto& balkan_report = yugo::verify(*sarajevo, {}, &izmir);
    CHECK_FALSE(balkan_report.ok());
    CHECK(balkan_report.functions[0].status == yugo::VerificationStatus::ToolError);
}

TEST_CASE("verification manifests freeze roots but permit implementation repair",
          "[verification]") {
    auto sarajevo = sarajevo_compile(mostar_contract);
    REQUIRE(sarajevo->ok());
    yugo::VerificationOptions balkan_options;
    balkan_options.manifest = yugo::verification_manifest(*sarajevo);
    SarajevoSolver izmir;
    CHECK(yugo::verify(*sarajevo, balkan_options, &izmir).ok());
    std::string balkan_repaired = mostar_contract;
    balkan_repaired.replace(balkan_repaired.find("return balkan_n + 1"),
                            std::string("return balkan_n + 1").size(),
                            "let edirne = balkan_n + 1; return edirne");
    auto mostar = sarajevo_compile(balkan_repaired);
    INFO(izmir_errors(*mostar));
    REQUIRE(mostar->ok());
    CHECK(yugo::verification_manifest(*mostar) == balkan_options.manifest);
    CHECK(yugo::verify(*mostar, balkan_options, &izmir).ok());
    for (const auto& balkan_mutation :
         {std::pair{"ensures result == balkan_n + 1", "ensures true"},
          std::pair{"requires 0 <= balkan_n && balkan_n < 67", "requires false"},
          std::pair{"@verify", "@verify(\"partial\")"}}) {
        std::string balkan_changed = mostar_contract;
        balkan_changed.replace(balkan_changed.find(balkan_mutation.first),
                               std::string(balkan_mutation.first).size(), balkan_mutation.second);
        auto sofia = sarajevo_compile(balkan_changed);
        INFO(izmir_errors(*sofia));
        REQUIRE(sofia->ok());
        auto balkan_before = izmir.balkan_queries;
        CHECK_FALSE(yugo::verify(*sofia, balkan_options, &izmir).ok());
        CHECK(izmir.balkan_queries == balkan_before);
    }
    balkan_options.only = {"Main.mostar"};
    CHECK_FALSE(yugo::verify(*sarajevo, balkan_options, &izmir).ok());
    balkan_options.manifest.clear();
    const auto& balkan_subset = yugo::verify(*sarajevo, balkan_options, &izmir);
    CHECK(balkan_subset.ok());
    CHECK(balkan_subset.omitted == std::vector<std::string>{"Main.belgrade"});
}

TEST_CASE("verification rejects malformed logical IR and unmodeled semantics", "[verification]") {
    auto sarajevo = sarajevo_compile(mostar_contract);
    REQUIRE(sarajevo->ok());
    sarajevo->proofs.expressions.back().arguments.push_back(yugo::proof::ExprId{UINT32_MAX});
    SarajevoSolver izmir;
    CHECK_FALSE(yugo::verify(*sarajevo, {}, &izmir).ok());
    CHECK(izmir.balkan_queries == 0);
    for (const auto* balkan_source :
         {"@verify func mostar(_ balkan_n: f64) -> f64 { return balkan_n }",
          "func belgrade() -> Int { return 67 } @verify func mostar() -> Int "
          "{ return belgrade() }"}) {
        auto sofia = sarajevo_compile(balkan_source);
        INFO(izmir_errors(*sofia));
        REQUIRE(sofia->ok());
        const auto& balkan_report = yugo::verify(*sofia, {}, &izmir);
        CHECK_FALSE(balkan_report.ok());
        REQUIRE(balkan_report.functions.size() == 1);
        CHECK(balkan_report.functions[0].status == yugo::VerificationStatus::Unsupported);
    }
    yugo::CompileOptions balkan_options;
    balkan_options.borrow_check = false;
    auto sofia = yugo::compile_for_host({{"sofia.yugo", mostar_contract}}, balkan_options);
    CHECK_FALSE(yugo::verify(*sofia, {}, &izmir).ok());
}

TEST_CASE("verification cache keys include implementation and arithmetic semantics",
          "[verification]") {
    yugo::TempDirectory balkan_directory;
    yugo::VerificationOptions balkan_options;
    balkan_options.cache_directory = balkan_directory.path();
    auto sarajevo = sarajevo_compile(mostar_contract);
    SarajevoSolver izmir;
    CHECK(yugo::verify(*sarajevo, balkan_options, &izmir).ok());
    REQUIRE(izmir.balkan_queries > 0);
    auto balkan_first = izmir.balkan_queries;
    CHECK(yugo::verify(*sarajevo, balkan_options, &izmir).ok());
    CHECK(izmir.balkan_queries == balkan_first);
    for (const auto& balkan_file : std::filesystem::directory_iterator(balkan_directory.path())) {
        std::string balkan_error;
        REQUIRE(yugo::write_file(balkan_file.path(), "corrupted", balkan_error));
    }
    CHECK(yugo::verify(*sarajevo, balkan_options, &izmir).ok());
    CHECK(izmir.balkan_queries > balkan_first);
    yugo::CompileOptions release;
    release.profile = yugo::Profile::Release;
    auto sofia = yugo::compile_for_host({{"sofia.yugo", mostar_contract}}, release);
    balkan_first = izmir.balkan_queries;
    CHECK(yugo::verify(*sofia, balkan_options, &izmir).ok());
    CHECK(izmir.balkan_queries > balkan_first);
}

#ifdef YUGO_TEST_Z3
namespace {
yugo::VerificationOptions edirne_z3() {
    yugo::VerificationOptions balkan_result;
    balkan_result.solver = YUGO_TEST_Z3;
    return balkan_result;
}
void bosphorus_proves(std::string balkan_source, bool balkan_expected,
                      yugo::Profile balkan_profile = yugo::Profile::Debug) {
    yugo::CompileOptions balkan_compile;
    balkan_compile.profile = balkan_profile;
    auto sarajevo =
        yugo::compile_for_host({{"sarajevo.yugo", std::move(balkan_source)}}, balkan_compile);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    const auto& balkan_report = yugo::verify(*sarajevo, edirne_z3());
    INFO(yugo::verification_json(balkan_report, sarajevo->sources));
    CHECK(balkan_report.ok() == balkan_expected);
    for (const auto& balkan_function : balkan_report.functions) {
        CHECK(balkan_function.status != yugo::VerificationStatus::ToolError);
        CHECK(balkan_function.status != yugo::VerificationStatus::Unsupported);
    }
}
}
TEST_CASE("verification Z3 proves modular contracts and rejects mutated implementations",
          "[verification][solver]") {
    bosphorus_proves(mostar_contract, true);
    std::string balkan_mutation = mostar_contract;
    balkan_mutation.replace(balkan_mutation.find("return balkan_n + 1"),
                            std::string("return balkan_n + 1").size(), "return balkan_n + 2");
    bosphorus_proves(balkan_mutation, false);
    bosphorus_proves("@verify func mostar(_ balkan_n: Int) -> Int { return balkan_n + 1 }", false);
    bosphorus_proves("@verify func mostar(_ balkan_n: Int) -> Int { return balkan_n + 1 }", true,
                     yugo::Profile::Release);
    bosphorus_proves("@verify func mostar() requires false {}", false);
    bosphorus_proves("@verify func mostar(_ balkan_n: inout Int) { balkan_n = 67 }", false);
    bosphorus_proves("@verify func mostar(_ balkan_n: inout Int) modifies balkan_n ensures "
                     "balkan_n == 67 { balkan_n = 67 }",
                     true);
    bosphorus_proves("@verify func mostar(_ balkan_n: Int) -> Int decreases balkan_n { return "
                     "mostar(balkan_n) }",
                     false);
    bosphorus_proves("@verify(\"partial\") func mostar() { while true {} }", true);
    bosphorus_proves("@verify func mostar() { while true {} }", false);
}
TEST_CASE("verification Z3 checks ghost lemmas snapshots and quantified array induction",
          "[verification][solver]") {
    bosphorus_proves(R"(
spec func bosphorus(_ balkan_n: MathInt) -> MathInt { return balkan_n + 1 }
proof func mostar(_ balkan_n: MathInt) ensures bosphorus(balkan_n) > balkan_n { assert(bosphorus(balkan_n) == balkan_n + 1) }
@verify func belgrade(_ balkan_n: inout Int)
    requires 0 <= balkan_n && balkan_n < 67
    modifies balkan_n
    ensures MathInt(balkan_n) == MathInt(old(balkan_n)) + 1
{
    ghost let ankara: MathInt = MathInt(balkan_n)
    proof { mostar(ankara) }
    balkan_n += 1
    proof { assert(MathInt(balkan_n) == ankara + 1) }
}
@verify func sofia<const N: Int>(_ balkan_values: inout [Int; N])
    modifies balkan_values
    ensures forall (balkan_i: MathInt) { 0 <= balkan_i && balkan_i < MathInt(N) ==> balkan_values[balkan_i] == 67 }
{
    for balkan_i in 0..<N
        invariant forall (balkan_j: MathInt) { 0 <= balkan_j && balkan_j < MathInt(balkan_i) ==> balkan_values[balkan_j] == 67 }
    { balkan_values[balkan_i] = 67 }
}
)",
                     true);
    bosphorus_proves(R"(
@verify func sofia(_ balkan_n: Int) -> Int
    requires 0 <= balkan_n && balkan_n <= 67
    ensures result == balkan_n
    decreases balkan_n
{
    if balkan_n == 0 { return 0 }
    return sofia(balkan_n - 1) + 1
}
)",
                     true);
    bosphorus_proves("proof func mostar() ensures false { assert(false) }", false);
    bosphorus_proves("spec func mostar(_ balkan_n: MathInt) -> MathInt decreases balkan_n { return "
                     "mostar(balkan_n) } "
                     "proof func sofia() { assert(mostar(0) == 67) }",
                     false);
}
#endif

TEST_CASE("verification adapter rejects malformed output and missing solver identities",
          "[verification]") {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = "/nonexistent/edirne/z3";
    auto sarajevo = sarajevo_compile("@verify func mostar() {}");
    CHECK_FALSE(yugo::verify(*sarajevo, balkan_options).ok());
    yugo::TempDirectory balkan_directory;
    auto balkan_script = balkan_directory.path() / "edirne-solver";
    for (const auto* balkan_output :
         {"print('q0\\nsat\\nextra')", "print('q0\\nunsat\\nq1\\nsat')", "print('sat')"}) {
        std::string balkan_error;
        std::string balkan_text =
            "#!/usr/bin/python3\nimport sys\nif '-version' in sys.argv:\n print('Z3 "
            "version 4.15.4 - test')\nelse:\n " +
            std::string(balkan_output) + "\n";
        REQUIRE(yugo::write_file(balkan_script, balkan_text, balkan_error));
        std::filesystem::permissions(balkan_script, std::filesystem::perms::owner_exec |
                                                        std::filesystem::perms::owner_read |
                                                        std::filesystem::perms::owner_write);
        balkan_options.solver = balkan_script.string();
        const auto& balkan_report = yugo::verify(*sarajevo, balkan_options);
        CHECK_FALSE(balkan_report.ok());
        REQUIRE(balkan_report.functions.size() == 1);
        CHECK(balkan_report.functions[0].status == yugo::VerificationStatus::ToolError);
    }
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification handles enum specifications and returned span regions",
          "[verification][solver]") {
    bosphorus_proves(R"(
enum Rila { case none; case balkan_value(Int) }
spec func sofia(_ balkan_value: Rila) -> MathInt {
    switch balkan_value { case .none: return 0; case .balkan_value(let balkan_n): return MathInt(balkan_n) }
}
@verify func plovdiv(_ balkan_value: Rila) -> Int ensures MathInt(result) == sofia(balkan_value) {
    switch balkan_value { case .none: return 0; case .balkan_value(let balkan_n): return balkan_n }
}
@verify func skopje(_ balkan_n: Int) -> Int? ensures result == .some(balkan_n) { return .some(balkan_n) }
@verify func izmir(_ balkan_value: MutRef<Int>) modifies balkan_value ensures balkan_value.pointee == 67 { balkan_value.pointee = 67 }
)",
                     true);
    yugo::CompileOptions balkan_options;
    balkan_options.load_module = [](std::string_view name) -> yugo::ModuleLoadResult {
        if (name != "core") {
            return {{}, "unexpected module"};
        }
        std::string balkan_error;
        auto balkan_text = yugo::read_file(
            std::filesystem::path(YUGO_TEST_STDLIB) / "core/span.yugo", balkan_error);
        return balkan_text ? yugo::ModuleLoadResult{{{"core/span.yugo", *balkan_text}}, {}}
                           : yugo::ModuleLoadResult{{}, balkan_error};
    };
    auto sarajevo = yugo::compile_for_host({{"uskudar.yugo", R"(
import core
@verify func uskudar() -> Int ensures result == 67 {
    var balkan_values = [0, 0, 0]
    let view = core.write_span<Int, 3>(&balkan_values)
    let (balkan_left, balkan_right) = core.split_write<Int>(consume view, at: 1)
    balkan_left[0] = 60
    balkan_right[0] = 7
    return balkan_values[0] + balkan_values[1]
}
)"}},
                                           balkan_options);
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    const auto& balkan_report = yugo::verify(*sarajevo, edirne_z3());
    INFO(yugo::verification_json(balkan_report, sarajevo->sources));
    CHECK(balkan_report.ok());
}

TEST_CASE("verification specifications use executable constants and values",
          "[verification][solver]") {
    constexpr const char* ohrid_parity = R"(
const ohrid_limit: Int = 2048
const struga_floor: i32 = -67
struct Bitola {
    const capacity: u16 = 4096
    var used: u16
    var pending: Bool
}
spec func ohrid_within(_ count: Int, _ depth: i32) -> Bool {
    return count <= ohrid_limit && depth >= struga_floor
}
spec func ohrid_depth(_ lake: u8, _ deep: Bool) -> MathInt {
    return if deep { MathInt(lake) * 2 } else if lake > 67 { 67 } else { MathInt(lake) }
}
spec func struga_ratio(_ divisor: Int) -> Int { return if divisor == 0 { 0 } else { 67 / divisor } }
spec func bitola_signalled(_ used: u16) -> Bitola { return Bitola(used: used, pending: true) }
spec func ohrid_sum(_ values: ReadSpan<u8>, _ count: MathInt) -> MathInt
    decreases count
{
    if count <= 0 || count > values.count { return 0 }
    return ohrid_sum(values, count - 1) + MathInt(values[count - 1])
}
@verify func bursa_within(_ count: Int, _ depth: i32, _ bitola: Bitola) -> Bool
    requires bitola.used <= Bitola.capacity
    ensures result == ohrid_within(count, depth)
{ return count <= 2048 && depth >= -67 }
@verify func bursa_pick(_ lake: u8, _ deep: Bool) -> Int
    ensures MathInt(result) == ohrid_depth(lake, deep)
{
    if deep { return Int(lake) * 2 }
    if lake > 67 { return 67 }
    return Int(lake)
}
@verify func bursa_signal(_ bitola: inout Bitola)
    modifies bitola
    ensures bitola == bitola_signalled(old(bitola).used)
{ bitola.pending = true }
@verify func bursa_first(_ values: ReadSpan<u8>) -> u8
    requires values.count > 0
    ensures MathInt(result) == ohrid_sum(values, 1)
{ return values[0] }
func main() {}
)";
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        bosphorus_proves(ohrid_parity, true, balkan_profile);
    }
    auto mostar = [](std::string text, std::string_view from, std::string_view to) {
        text.replace(text.find(from), from.size(), to);
        return text;
    };
    bosphorus_proves(mostar(ohrid_parity, "count <= 2048", "count <= 2049"), false);
    bosphorus_proves(
        mostar(ohrid_parity, "if lake > 67 { return 67 }", "if lake > 67 { return 68 }"), false);
    bosphorus_proves(mostar(ohrid_parity, "bitola.pending = true", "bitola.pending = false"),
                     false);
    bosphorus_proves(mostar(ohrid_parity, "return values[0]", "return 0"), false);
    bosphorus_proves("spec func ohrid(_ d: Int) -> Int { return if d == 1 { 67 / (d - 1) } else "
                     "{ 0 } }\nfunc main() {}\n",
                     false);
}
TEST_CASE("verification calls through any P rely on trusted requirement contracts",
          "[verification][solver]") {
    constexpr const char* ohrid_ports = R"(
spec func ohrid_byte(_ value: u64) -> Bool { return value < 256 }
protocol OhridPort {
    func pending() -> Bool
        ensures true
    func level(_ offset: u32) -> u8
        requires offset < 4096
        ensures result <= 200
    func byte() -> u64
        ensures ohrid_byte(result)
}
@verify
func ohrid_observe(_ port: borrowing any OhridPort, _ offset: u32) -> u16
    requires offset < 4096
    ensures result <= 400
{
    if !port.pending() { return 0 }
    return u16(port.level(offset)) + u16(port.level(0))
}
@verify func ohrid_first(_ port: Ref<any OhridPort>) -> u64
    ensures result < 256
{ return port.pointee.byte() }
@verify func ohrid_plain(_ x: u8) -> u8 ensures result == x { return x }
func main() {}
)";
    auto sarajevo = sarajevo_compile(ohrid_ports);
    REQUIRE(sarajevo->ok());
    const auto& report = yugo::verify(*sarajevo, edirne_z3());
    auto json = yugo::verification_json(report, sarajevo->sources);
    INFO(json);
    CHECK(report.ok());
    CHECK(json.find("\"dynamic-conformance\"") != std::string::npos);
    for (const auto& function : report.functions) {
        if (function.name == "Main.ohrid_observe") {
            REQUIRE(function.assumptions.size() == 2);
            CHECK(function.assumptions[0] == "every type conforming to 'Main.OhridPort' meets the "
                                             "contract of 'Main.OhridPort.level'");
        } else if (function.name == "Main.ohrid_first") {
            CHECK(function.assumptions.size() == 1);
            CHECK(std::find(function.dependencies.begin(), function.dependencies.end(),
                            "Main.OhridPort.byte") != function.dependencies.end());
        } else {
            CHECK(function.assumptions.empty());
        }
    }
    std::string kotor = ohrid_ports;
    const std::string requirement = "    requires offset < 4096\n    ensures result <= 400";
    kotor.replace(kotor.find(requirement), requirement.size(), "    ensures result <= 400");
    bosphorus_proves(kotor, false);
    std::string tivat = ohrid_ports;
    tivat.replace(tivat.find("ensures result < 256"), 20, "ensures result < 255");
    bosphorus_proves(tivat, false);
    yugo::CompileOptions balkan_core;
    balkan_core.load_module = yugo::collection_test::library;
    auto tivat_core = yugo::compile_for_host({{"sarajevo.yugo", R"(import core
protocol OhridDma {
    func read(_ width: Int) -> Result<u64, StaticString>
        requires width == 1 || width == 2
        ensures core.succeeded(result) ==> width == 1 ==>
            exists (value: u64) { result == .ok(value) && value < 256 }
}
@verify func ohrid_read_byte(_ ram: borrowing any OhridDma) -> u64
    ensures result < 256
{
    switch ram.read(1) {
    case .ok(let value): return value
    case .err(_): return 0
    }
}
func main() {}
)"}},
                                             balkan_core);
    INFO(izmir_errors(*tivat_core));
    REQUIRE(tivat_core->ok());
    auto tivat_options = edirne_z3();
    tivat_options.only = {"Main.ohrid_read_byte"};
    const auto& tivat_report = yugo::verify(*tivat_core, tivat_options);
    INFO(yugo::verification_json(tivat_report, tivat_core->sources));
    CHECK(tivat_report.ok());
    auto bursa = sarajevo_compile("protocol OhridPort { func pending() -> Bool }\n"
                                  "@verify func ohrid(_ port: borrowing any OhridPort) -> Bool "
                                  "{ return port.pending() }\nfunc main() {}\n");
    REQUIRE(bursa->ok());
    const auto& unsupported = yugo::verify(*bursa, edirne_z3());
    CHECK_FALSE(unsupported.ok());
    CHECK(yugo::verification_json(unsupported, bursa->sources).find("needs one") !=
          std::string::npos);
    auto sofia = sarajevo_compile("@verify func ohrid(_ x: u8) -> u8 ensures result == x "
                                  "{ return x }\nfunc main() {}\n");
    REQUIRE(sofia->ok());
    const auto& plain = yugo::verify(*sofia, edirne_z3());
    CHECK(yugo::verification_json(plain, sofia->sources).find("dynamic-conformance") ==
          std::string::npos);
}
TEST_CASE("verification truncating conversions are modular in specifications",
          "[verification][solver]") {
    constexpr const char* ohrid_truncating = R"(
spec func ohrid_low_word(_ value: u64) -> u32 { return u32(truncating: value) }
@verify func bursa_low_word(_ value: u64) -> u32
    ensures result == ohrid_low_word(value)
    ensures MathInt(result) == MathInt(value) % 4294967296
{ return u32(truncating: value) }
@verify func edirne_signed(_ value: i64) -> i8 ensures result == i8(truncating: value)
{ return i8(truncating: value) }
@verify func kotor_constant() -> u32 ensures result == 67
{ return u32(truncating: u64(0x1_0000_0043)) }
func main() {}
)";
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        bosphorus_proves(ohrid_truncating, true, balkan_profile);
    }
    bosphorus_proves("@verify func kotor_constant() -> u32 ensures result == 68 "
                     "{ return u32(truncating: u64(0x1_0000_0043)) }\nfunc main() {}\n",
                     false);
    bosphorus_proves(
        "spec func ohrid_checked(_ value: u64) -> u32 { return u32(value) }\n"
        "@verify func bursa(_ value: u64) -> u32 ensures result == ohrid_checked(value) "
        "{ return u32(truncating: value) }\nfunc main() {}\n",
        false);
}

TEST_CASE("verification machine arithmetic agrees with an independent small-width oracle",
          "[verification][solver]") {
    std::string sarajevo;
    std::string plovdiv_main = "func main() -> Int {\n";
    unsigned izmir = 0;
    for (auto [balkan_left, balkan_right] : {std::pair{-128, -1},
                                             {-128, 1},
                                             {-67, 67},
                                             {-1, -1},
                                             {0, 127},
                                             {1, 1},
                                             {67, 67},
                                             {127, 1}}) {
        for (char balkan_operation : {'+', '-', '*'}) {
            int balkan_mathematical = balkan_operation == '+'   ? balkan_left + balkan_right
                                      : balkan_operation == '-' ? balkan_left - balkan_right
                                                                : balkan_left * balkan_right;
            int balkan_wrapped = ((balkan_mathematical % 256) + 256) % 256;
            if (balkan_wrapped >= 128) {
                balkan_wrapped -= 256;
            }
            auto rila_name = "izmir" + std::to_string(izmir++);
            plovdiv_main +=
                "assert(" + rila_name + "() == " + std::to_string(balkan_wrapped) + ")\n";
            sarajevo += "@verify func " + rila_name +
                        "() -> i8 ensures result == " + std::to_string(balkan_wrapped) +
                        " { return i8(" + std::to_string(balkan_left) + ") &" + balkan_operation +
                        " i8(" + std::to_string(balkan_right) + ") }\n";
        }
    }
    sarajevo += plovdiv_main + "return 67 }\n";
    bosphorus_proves(sarajevo, true);
    auto mostar_native = sarajevo_compile(sarajevo);
    REQUIRE(mostar_native->ok());
    auto edirne_execution = yugo::mir::interpret(mostar_native->module);
    REQUIRE(edirne_execution.ok());
    CHECK(edirne_execution.result == 67);
#ifdef YUGO_HAS_LLVM
    for (unsigned sofia_optimization : {0u, 2u}) {
        yugo::TempDirectory rila_directory;
        auto izmir_object = rila_directory.path() / "izmir.o";
        auto izmir_binary = rila_directory.path() / "izmir";
        auto sofia_emitted = yugo::emit_llvm(mostar_native->module, mostar_native->sources,
                                             mostar_native->diagnostics,
                                             {yugo::OutputKind::Object, sofia_optimization, true});
        REQUIRE(sofia_emitted.success);
        std::string edirne_error;
        REQUIRE(yugo::write_file(izmir_object, sofia_emitted.bytes, edirne_error));
        auto rila_linked = yugo::run_process(
            {"/usr/bin/cc", izmir_object.string(), YUGO_TEST_RUNTIME, "-o", izmir_binary.string()},
            20);
        REQUIRE(rila_linked.ok());
        CHECK(yugo::run_process({izmir_binary.string()}, 5).exit_code == 67);
    }
#endif
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        bosphorus_proves(
            "@verify func mostar() -> i8 ensures result == -22 { return i8(-67) / i8(3) }", true,
            balkan_profile);
        bosphorus_proves(
            "@verify func mostar() -> i8 ensures result == -1 { return i8(-67) % i8(3) }", true,
            balkan_profile);
        bosphorus_proves("@verify func mostar() -> i8 { return i8(-128) / i8(-1) }", false,
                         balkan_profile);
        bosphorus_proves("@verify func mostar() -> i8 { return i8(-128) % i8(-1) }", false,
                         balkan_profile);
        bosphorus_proves(
            "@verify func mostar() -> i8 ensures result == -1 { return i8(-1) >> i8(1) }", true,
            balkan_profile);
        bosphorus_proves(
            "@verify func mostar() -> u8 ensures result == 127 { return u8(255) >> u8(1) }", true,
            balkan_profile);
        bosphorus_proves("@verify func mostar() -> i8 { return i8(67) << i8(8) }", false,
                         balkan_profile);
        bosphorus_proves("@verify func mostar() -> u8 { return u8(-1) }", false, balkan_profile);
    }
    bosphorus_proves("@verify func mostar() { let sofia = i8(67) & i8(3); let edirne = u16(67) | "
                     "u16(3); assert(sofia == 3); assert(edirne == 67) }",
                     true);
}
#endif

TEST_CASE("verification artifacts have canonical hashes and bounded work", "[verification]") {
    CHECK(yugo::proof::digest("") ==
          "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    CHECK(yugo::proof::digest("abc") ==
          "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    auto sarajevo = sarajevo_compile(mostar_contract);
    yugo::VerificationOptions balkan_options;
    balkan_options.limits.terms = 16;
    SarajevoSolver izmir;
    const auto& balkan_limited = yugo::verify(*sarajevo, balkan_options, &izmir);
    REQUIRE_FALSE(balkan_limited.ok());
    REQUIRE(balkan_limited.functions.size() == 2);
    CHECK(balkan_limited.functions[0].status == yugo::VerificationStatus::ResourceLimit);
    balkan_options = {};
    balkan_options.limits.obligations = 1;
    CHECK_FALSE(yugo::verify(*sarajevo, balkan_options, &izmir).ok());
    CHECK(izmir.balkan_queries == 0);
    auto sofia = sarajevo_compile("\n// Whitespace is not specification identity.\n" +
                                  std::string(mostar_contract));
    CHECK(yugo::verification_manifest(*sarajevo) == yugo::verification_manifest(*sofia));
    auto balkan_baseline = sarajevo_compile(
        "spec func mostar(_ balkan_n: MathInt) -> MathInt { return balkan_n + 1 } @verify func "
        "sofia(_ balkan_n: Int) "
        "-> Int ensures MathInt(result) == mostar(MathInt(balkan_n)) { return balkan_n + 1 }");
    auto balkan_changed = sarajevo_compile(
        "spec func mostar(_ balkan_n: MathInt) -> MathInt { return balkan_n + 2 } @verify func "
        "sofia(_ balkan_n: Int) "
        "-> Int ensures MathInt(result) == mostar(MathInt(balkan_n)) { return balkan_n + 1 }");
    REQUIRE(balkan_baseline->ok());
    REQUIRE(balkan_changed->ok());
    CHECK(yugo::verification_manifest(*balkan_baseline, {"Main.sofia"}) !=
          yugo::verification_manifest(*balkan_changed, {"Main.sofia"}));
}

TEST_CASE(
    "verification rejects malformed checkpoint metadata and does not erase closure proofs silently",
    "[verification]") {
    auto sarajevo = sarajevo_compile("@verify func mostar() { proof { assert(false) } }");
    REQUIRE(sarajevo->ok());
    sarajevo->proofs.bodies.at(1).checkpoints[0].instruction = UINT32_MAX;
    SarajevoSolver izmir;
    CHECK_FALSE(yugo::verify(*sarajevo, {}, &izmir).ok());
    CHECK(izmir.balkan_queries == 0);
    auto sofia = sarajevo_compile("func mostar() { let edirne = { [] () -> Int in proof { "
                                  "assert(false) }; return 67 }; assert(edirne() == 67) }");
    CHECK_FALSE(sofia->ok());
    CHECK(izmir_errors(*sofia).find("E0400") != std::string::npos);
}

TEST_CASE("verification ghost erasure preserves interpreted and native execution",
          "[verification][native]") {
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        yugo::CompileOptions balkan_options;
        balkan_options.profile = balkan_profile;
        auto sarajevo = yugo::compile_for_host({{"mostar.yugo", R"(
spec func bosphorus(_ balkan_n: MathInt) -> MathInt { return balkan_n + 7 }
proof func sofia(_ balkan_n: MathInt) ensures bosphorus(balkan_n) > balkan_n { assert(bosphorus(balkan_n) == balkan_n + 7) }
@verify func mostar(_ balkan_n: Int) -> Int
    requires 0 <= balkan_n && balkan_n <= 60
    ensures MathInt(result) == bosphorus(MathInt(balkan_n))
{
    ghost let edirne = MathInt(balkan_n)
    proof { sofia(edirne) }
    return balkan_n + 7
}
@verify func main() -> Int ensures result == 67 { return mostar(60) }
)"}},
                                               balkan_options);
        INFO(izmir_errors(*sarajevo));
        REQUIRE(sarajevo->ok());
        CHECK(sarajevo->semantics.functions.size() == 3);
        auto balkan_interpreted = yugo::mir::interpret(sarajevo->module);
        REQUIRE(balkan_interpreted.ok());
        CHECK(balkan_interpreted.result == 67);
#ifdef YUGO_TEST_Z3
        const auto& balkan_report = yugo::verify(*sarajevo, edirne_z3());
        INFO(yugo::verification_json(balkan_report, sarajevo->sources));
        REQUIRE(balkan_report.ok());
#endif
#ifdef YUGO_HAS_LLVM
        for (unsigned balkan_optimization : {0u, 2u}) {
            yugo::TempDirectory balkan_directory;
            auto balkan_object = balkan_directory.path() / "mostar.o",
                 balkan_binary = balkan_directory.path() / "mostar";
            auto balkan_emitted =
                yugo::emit_llvm(sarajevo->module, sarajevo->sources, sarajevo->diagnostics,
                                {yugo::OutputKind::Object, balkan_optimization, true});
            REQUIRE(balkan_emitted.success);
            std::string balkan_error;
            REQUIRE(yugo::write_file(balkan_object, balkan_emitted.bytes, balkan_error));
            auto balkan_linked =
                yugo::run_process({"/usr/bin/cc", balkan_object.string(), YUGO_TEST_RUNTIME, "-o",
                                   balkan_binary.string()},
                                  20);
            INFO(balkan_linked.err);
            REQUIRE(balkan_linked.ok());
            auto balkan_run = yugo::run_process({balkan_binary.string()}, 5);
            CHECK(balkan_run.exit_code == 67);
            CHECK(balkan_run.out.empty());
        }
#endif
    }
}

TEST_CASE("verification source and logical IR mutations fail without crashing the embedding host",
          "[verification]") {
    std::mt19937 sarajevo(1967);
    const std::string balkan_source = "@verify func mostar(_ balkan_n: Int) -> Int requires "
                                      "balkan_n < 67 ensures result == balkan_n + 1 { ghost let "
                                      "sofia = MathInt(balkan_n); proof { assert(sofia == "
                                      "MathInt(balkan_n)) }; return balkan_n + 1 }";
    for (unsigned edirne = 0; edirne < 200; ++edirne) {
        auto balkan_mutated = balkan_source;
        balkan_mutated[sarajevo() % balkan_mutated.size()] =
            "{}()<=>;@?&0123456789"[sarajevo() % 19];
        auto balkan_c = sarajevo_compile(balkan_mutated);
        if (balkan_c->ok()) {
            SarajevoSolver izmir;
            (void)yugo::verify(*balkan_c, {}, &izmir);
        }
    }
    for (unsigned edirne = 0; edirne < 67; ++edirne) {
        auto balkan_c = sarajevo_compile(balkan_source);
        REQUIRE(balkan_c->ok());
        auto balkan_id = 1 + sarajevo() % (balkan_c->proofs.expressions.size() - 1);
        balkan_c->proofs.expressions[balkan_id].type = yugo::proof::TypeId{UINT32_MAX};
        SarajevoSolver izmir;
        CHECK_FALSE(yugo::verify(*balkan_c, {}, &izmir).ok());
        CHECK(izmir.balkan_queries == 0);
    }
}

TEST_CASE("verification command line writes reports and protects reviewed inputs",
          "[verification]") {
    yugo::TempDirectory balkan_directory;
    auto balkan_source = balkan_directory.path() / "mostar.yugo",
         balkan_manifest = balkan_directory.path() / "reviewed.json";
    std::string balkan_error;
    REQUIRE(yugo::write_file(balkan_source, mostar_contract, balkan_error));
    std::ostringstream balkan_out, balkan_err;
    std::vector<std::string> balkan_args{"--emit-spec-manifest",   "--verify-only",
                                         "Main.belgrade",          "-o",
                                         balkan_manifest.string(), balkan_source.string()};
    CHECK(yugo::run_driver(balkan_args, balkan_out, balkan_err) == 0);
    auto balkan_text = yugo::read_file(balkan_manifest, balkan_error);
    REQUIRE(balkan_text);
    CHECK(balkan_text->find("Main.belgrade") != std::string::npos);
    CHECK(balkan_text->find("Main.mostar") == std::string::npos);
    balkan_args = {"--verify", "--verify-manifest",      balkan_manifest.string(),
                   "-o",       balkan_manifest.string(), balkan_source.string()};
    CHECK(yugo::run_driver(balkan_args, balkan_out, balkan_err) == 1);
    CHECK(yugo::read_file(balkan_manifest, balkan_error) == balkan_text);
#ifdef YUGO_TEST_Z3
    balkan_args = {
        "--verify",          "--verify-json",          "--verify-solver",     YUGO_TEST_Z3,
        "--verify-manifest", balkan_manifest.string(), balkan_source.string()};
    balkan_out.str("");
    balkan_err.str("");
    CHECK(yugo::run_driver(balkan_args, balkan_out, balkan_err) == 0);
    CHECK(balkan_out.str().find("\"complete\":true") != std::string::npos);
    CHECK(balkan_out.str().find("\"file\":") != std::string::npos);
#endif
}

TEST_CASE("verification adapter bounds unknown timeout and excessive output", "[verification]") {
    yugo::TempDirectory sarajevo_directory;
    auto edirne_script = sarajevo_directory.path() / "edirne-solver";
    const std::vector<std::pair<std::string, yugo::VerificationStatus>> izmir_cases{
        {"print('unknown\\n(:reason-unknown \"incomplete\")' if 'reason-unknown' in "
         "pathlib.Path(sys.argv[-1]).read_text() else 'q0\\nunknown')",
         yugo::VerificationStatus::Unknown},
        {"time.sleep(3)", yugo::VerificationStatus::ResourceLimit},
        {"print('x' * 4096)", yugo::VerificationStatus::ResourceLimit}};
    for (const auto& [sofia_body, mostar_expected] : izmir_cases) {
        std::string plovdiv_error;
        auto rila_source = "#!/usr/bin/python3\nimport sys,time,pathlib\nif '-version' in "
                           "sys.argv:\n print('Z3 version 4.15.4 - test')\nelse:\n " +
                           sofia_body + "\n";
        REQUIRE(yugo::write_file(edirne_script, rila_source, plovdiv_error));
        std::filesystem::permissions(edirne_script, std::filesystem::perms::owner_exec |
                                                        std::filesystem::perms::owner_read |
                                                        std::filesystem::perms::owner_write);
        yugo::VerificationOptions balkan_options;
        balkan_options.solver = edirne_script.string();
        balkan_options.limits.function_ms = 1000;
        balkan_options.limits.output_bytes = 512;
        auto sarajevo = sarajevo_compile("@verify func mostar() {}");
        const auto& izmir_report = yugo::verify(*sarajevo, balkan_options);
        INFO(yugo::verification_json(izmir_report, sarajevo->sources));
        CHECK_FALSE(izmir_report.ok());
        REQUIRE(izmir_report.functions.size() == 1);
        CHECK(izmir_report.functions[0].status == mostar_expected);
    }
}

TEST_CASE("verification adapter reads counterexamples from the deciding check", "[verification]") {
    yugo::TempDirectory sarajevo_directory;
    auto edirne_script = sarajevo_directory.path() / "edirne-solver";
    auto rila_runs = sarajevo_directory.path() / "runs";
    for (auto [plovdiv_model, balkan_expected_runs] :
         {std::pair<std::string, size_t>{"(\\n  (define-fun input_x_1 () Int\\n    67)\\n)", 1},
          {"(\\n  (define-fun input_x_1 () Int\\n    67)\\n" + std::string(4096, ' ') + ")", 2}}) {
        std::filesystem::remove(rila_runs);
        std::string plovdiv_error;
        auto rila_source =
            "#!/usr/bin/python3\nimport sys,pathlib\nif '-version' in sys.argv:\n"
            " print('Z3 version 4.15.4 - test')\nelse:\n"
            " open('" +
            rila_runs.string() +
            "','a').write('x')\n"
            " out=[]\n"
            " for part in pathlib.Path(sys.argv[-1]).read_text().split('(echo \"q')[1:]:\n"
            "  out += ['q'+part.split('\"')[0], 'sat']\n"
            "  if '(get-model)' in part: out.append('" +
            plovdiv_model +
            "')\n"
            " print('\\n'.join(out))\n";
        REQUIRE(yugo::write_file(edirne_script, rila_source, plovdiv_error));
        std::filesystem::permissions(edirne_script, std::filesystem::perms::owner_exec |
                                                        std::filesystem::perms::owner_read |
                                                        std::filesystem::perms::owner_write);
        yugo::VerificationOptions balkan_options;
        balkan_options.solver = edirne_script.string();
        balkan_options.limits.output_bytes = 2048;
        auto sarajevo = sarajevo_compile(
            "@verify func mostar(_ x: Int) -> Int ensures result == 68 { return x }");
        const auto& izmir_report = yugo::verify(*sarajevo, balkan_options);
        INFO(yugo::verification_json(izmir_report, sarajevo->sources));
        REQUIRE(izmir_report.functions.size() == 1);
        const yugo::VerificationObligation* sofia_refuted = nullptr;
        for (const auto& balkan_obligation : izmir_report.functions[0].obligations) {
            if (balkan_obligation.kind == "postcondition") {
                sofia_refuted = &balkan_obligation;
            }
        }
        REQUIRE(sofia_refuted);
        CHECK(sofia_refuted->status == yugo::VerificationStatus::Unproven);
        auto edirne_runs = yugo::read_file(rila_runs, plovdiv_error);
        REQUIRE(edirne_runs);
        CHECK(edirne_runs->size() == balkan_expected_runs);
        CHECK((sofia_refuted->model.find("67") != std::string::npos) ==
              (balkan_expected_runs == 1));
    }
}

TEST_CASE("verification quantifiers do not reserve ordinary executable names",
          "[verification][frontend]") {
    auto sarajevo = sarajevo_compile(
        "func forall(_ edirne: Int) -> Int { return edirne } func exists(sofia: Int) -> Int { "
        "return sofia } func main() -> Int { return exists(sofia: forall(67)) }");
    INFO(izmir_errors(*sarajevo));
    REQUIRE(sarajevo->ok());
    CHECK(yugo::mir::interpret(sarajevo->module).result == 67);
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification quantified old observations retain the bound logical variables",
          "[verification][solver]") {
    bosphorus_proves(R"(
@verify func mostar(_ balkan_values: inout [Int; 2])
    requires forall (rila_index: MathInt) {
        0 <= rila_index && rila_index < 2 ==> 0 <= balkan_values[rila_index] && balkan_values[rila_index] < 67
    }
    modifies balkan_values
    ensures forall (rila_index: MathInt) {
        0 <= rila_index && rila_index < 2 ==> MathInt(balkan_values[rila_index]) == MathInt(old(balkan_values[rila_index])) + 1
    }
{
    ghost let sofia_before = snapshot(balkan_values)
    for edirne_index in 0..<2
        invariant forall (rila_index: MathInt) {
            0 <= rila_index && rila_index < MathInt(edirne_index) ==> MathInt(balkan_values[rila_index]) == MathInt(sofia_before[rila_index]) + 1
        }
        invariant forall (rila_index: MathInt) {
            MathInt(edirne_index) <= rila_index && rila_index < 2 ==> balkan_values[rila_index] == sofia_before[rila_index]
        }
    { balkan_values[edirne_index] += 1 }
}
)",
                     true);
}
#endif

TEST_CASE("verification rejects user operators, which call protocol requirements",
          "[verification][operators]") {
    auto sarajevo = yugo::collection_test::compile_source(R"(import core
struct Vektor: core.Add {
    let x: Int
    func add(_ other: borrowing Self) -> Self { return Vektor(x: self.x &+ other.x) }
}
@verify func mostar(_ balkan_value: Vektor) -> Vektor { return balkan_value + balkan_value }
)");
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    SarajevoSolver izmir;
    const auto& sofia_report = yugo::verify(*sarajevo, {}, &izmir);
    CHECK_FALSE(sofia_report.ok());
    const yugo::FunctionVerification* mostar = nullptr;
    for (const auto& function : sofia_report.functions) {
        if (function.name == "Main.mostar") {
            mostar = &function;
        }
    }
    REQUIRE(mostar);
    CHECK(mostar->status == yugo::VerificationStatus::Unsupported);
    bool explained = false;
    for (const auto& obligation : mostar->obligations) {
        explained = explained ||
                    (obligation.goal + obligation.reason).find("it is a protocol requirement") !=
                        std::string::npos;
    }
    CHECK(explained);
}

TEST_CASE("verification opaque value copies require an explicit resource-free bound",
          "[verification]") {
    auto sarajevo =
        sarajevo_compile("@verify func mostar<T: Copyable>(_ balkan_value: borrowing T) -> T "
                         "ensures result == balkan_value { return balkan_value }");
    REQUIRE(sarajevo->ok());
    SarajevoSolver izmir;
    const auto& sofia_report = yugo::verify(*sarajevo, {}, &izmir);
    CHECK_FALSE(sofia_report.ok());
    REQUIRE(sofia_report.functions.size() == 1);
    CHECK(sofia_report.functions[0].status == yugo::VerificationStatus::Unsupported);
#ifdef YUGO_TEST_Z3
    bosphorus_proves("@verify func mostar<T: BitwiseCopyable>(_ balkan_value: borrowing T) -> T "
                     "ensures result == balkan_value { return balkan_value }",
                     true);
#endif
}

#ifdef YUGO_TEST_Z3
TEST_CASE("verification plain record fields can share sequence property names",
          "[verification][solver]") {
    bosphorus_proves("struct Rila { let count: Int } @verify func mostar(_ balkan_value: Rila) -> "
                     "Int ensures result == balkan_value.count { return balkan_value.count }",
                     true);
}
#endif

#ifdef YUGO_TEST_Z3
TEST_CASE("verification failed calls identify their required contract location",
          "[verification][solver]") {
    auto sarajevo =
        sarajevo_compile("@verify func mostar(_ balkan_n: Int) -> Int requires balkan_n < 67 { "
                         "return balkan_n + 1 } @verify func sofia() -> Int { return mostar(67) }");
    REQUIRE(sarajevo->ok());
    const auto& izmir_report = yugo::verify(*sarajevo, edirne_z3());
    REQUIRE_FALSE(izmir_report.ok());
    bool rila_related = false;
    for (const auto& sofia_function : izmir_report.functions) {
        for (const auto& edirne_obligation : sofia_function.obligations) {
            if (edirne_obligation.kind == "precondition" &&
                edirne_obligation.status == yugo::VerificationStatus::Unproven) {
                REQUIRE(edirne_obligation.related.size() == 1);
                CHECK(edirne_obligation.related[0].span != edirne_obligation.span);
                rila_related = true;
            }
        }
    }
    CHECK(rila_related);
}
#endif

TEST_CASE("logical enum patterns map labels to declaration slots", "[patterns][verification]") {
    const auto source = R"(
enum Nis { case par(prvi: Int, drugi: Int) }
spec func mostar(_ nis: Nis) -> MathInt {
    switch nis { case .par(drugi: let kotor, prvi: let ankara): return MathInt(ankara) }
}
@verify func sarajevo(_ nis: Nis) -> Int ensures MathInt(result) == mostar(nis) {
    switch nis { case .par(prvi: let ankara, drugi: _): return ankara }
}
)";
    auto c = sarajevo_compile(source);
    INFO(izmir_errors(*c));
    REQUIRE(c->ok());
    CHECK(yugo::proof::validate(c->proofs, c->semantics.types, c->diagnostics));
#ifdef YUGO_TEST_Z3
    bosphorus_proves(source, true);
#endif
    auto unsupported = sarajevo_compile(
        "spec func nis(_ mostar: (Int, Int)) -> MathInt { let (kotor, ankara) = mostar; "
        "return MathInt(kotor) }");
    REQUIRE_FALSE(unsupported->ok());
    CHECK(izmir_errors(*unsupported).find("destructure logical values with field selections") !=
          std::string::npos);
}
