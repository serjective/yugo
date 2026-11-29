#include "collection_support.h"
#include "hol4_support.h"
#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/support.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <sstream>
#include <tuple>

namespace {
std::unique_ptr<yugo::Compilation>
vardar_compile(std::string balkan_source, yugo::Profile balkan_profile = yugo::Profile::Debug) {
    yugo::CompileOptions balkan_options;
    balkan_options.profile = balkan_profile;
    balkan_options.load_module = yugo::collection_test::library;
    return yugo::compile_for_host({{"vardar.yugo", std::move(balkan_source)}}, balkan_options);
}
const yugo::FunctionVerification& vardar_function(const yugo::VerificationReport& report,
                                                  std::string_view balkan_name) {
    for (const auto& balkan_function : report.functions) {
        if (balkan_function.name == balkan_name) {
            return balkan_function;
        }
    }
    FAIL("no verification result for " << balkan_name);
    throw std::logic_error("unreachable");
}
const yugo::VerificationObligation& vardar_obligation(const yugo::FunctionVerification& function,
                                                      std::string_view balkan_kind) {
    for (const auto& balkan_obligation : function.obligations) {
        if (balkan_obligation.kind == balkan_kind) {
            return balkan_obligation;
        }
    }
    FAIL("no " << balkan_kind << " obligation in " << function.name);
    throw std::logic_error("unreachable");
}
bool bit_vector_query(const yugo::SolverQuery& query) {
    static const std::regex balkan_input(R"(\(declare-const input_\w+ \(_ BitVec)");
    return std::regex_search(query.script, balkan_input);
}
class OhridSolver final : public yugo::VerificationSolver {
  public:
    bool refutes_bits = false, proves_all = false;
    size_t integer_queries = 0, bit_queries = 0, isolated_bits = 0, batches = 0;
    std::vector<std::string> integer_ids;
    std::string identity() override {
        return "ohrid-test-solver-1";
    }
    std::vector<yugo::SolverAnswer> solve(const std::vector<yugo::SolverQuery>& balkan_queries,
                                          const yugo::VerificationLimits&) override {
        ++batches;
        std::vector<yugo::SolverAnswer> balkan_answers(balkan_queries.size());
        for (size_t i = 0; i < balkan_queries.size(); ++i) {
            const auto& query = balkan_queries[i];
            auto& answer = balkan_answers[i];
            if (bit_vector_query(query)) {
                ++bit_queries;
                isolated_bits += query.isolated;
                answer.status = refutes_bits && !query.consistency
                                    ? yugo::VerificationStatus::Unproven
                                    : yugo::VerificationStatus::Proved;
                if (answer.status == yugo::VerificationStatus::Unproven) {
                    answer.model = "((input_x_1 #x00000043))";
                }
                continue;
            }
            ++integer_queries;
            integer_ids.push_back(query.id);
            const bool bit_level = query.script.find("bv2int") != std::string::npos ||
                                   query.script.find("(mod ") != std::string::npos;
            answer.status = bit_level && !proves_all ? yugo::VerificationStatus::Unknown
                                                     : yugo::VerificationStatus::Proved;
        }
        return balkan_answers;
    }
};
constexpr auto ohrid_bitwise = R"(
@verify func ohrid(_ x: u32) -> Bool ensures result == (x & 1 == 1) { return x & 1 == 1 }
)";
yugo::VerificationOptions ohrid_options(yugo::VerificationEncoding balkan_encoding) {
    yugo::VerificationOptions balkan_options;
    balkan_options.encoding = balkan_encoding;
    return balkan_options;
}
}

TEST_CASE("verification decides bitwise goals in the bit-vector encoding first",
          "[verification][bits]") {
    auto vardar = vardar_compile(ohrid_bitwise);
    REQUIRE(vardar->ok());
    OhridSolver balkan_solver;
    // A copy: verifying the compilation again replaces the report it returns.
    const auto balkan_report =
        yugo::verify(*vardar, ohrid_options(yugo::VerificationEncoding::Auto), &balkan_solver);
    INFO(yugo::verification_json(balkan_report, vardar->sources));
    CHECK(balkan_report.ok());
    const auto& ohrid = vardar_function(balkan_report, "Main.ohrid");
    CHECK(ohrid.bit_vector == "used");
    const auto& postcondition = vardar_obligation(ohrid, "postcondition");
    CHECK(postcondition.status == yugo::VerificationStatus::Proved);
    CHECK(postcondition.encoding == "bits");
    CHECK(balkan_solver.bit_queries > 0);
    CHECK(balkan_solver.isolated_bits == 0);
    OhridSolver kotor_solver;
    const auto& integer_report =
        yugo::verify(*vardar, ohrid_options(yugo::VerificationEncoding::Integer), &kotor_solver);
    CHECK_FALSE(integer_report.ok());
    CHECK(kotor_solver.bit_queries == 0);
    CHECK(vardar_function(integer_report, "Main.ohrid").bit_vector.empty());
    CHECK(vardar_obligation(vardar_function(integer_report, "Main.ohrid"), "postcondition")
              .encoding.empty());
    auto balkan_json = yugo::verification_json(balkan_report, vardar->sources);
    CHECK(balkan_json.find("\"bitVectorEncoding\":\"used\"") != std::string::npos);
    CHECK(balkan_json.find("\"encoding\":\"bits\"") != std::string::npos);
    CHECK(yugo::verification_json(integer_report, vardar->sources).find("\"encoding\"") ==
          std::string::npos);
}

class SkopjeChecker final : public yugo::VerificationChecker {
  public:
    bool accepts_integers = false;
    std::vector<std::string> modules;
    std::string identity() override {
        return "skopje-test-checker-1";
    }
    std::vector<std::vector<yugo::CheckerAnswer>> check(const std::vector<yugo::LeanModule>& inputs,
                                                        const yugo::VerificationLimits&,
                                                        bool) override {
        std::vector<std::vector<yugo::CheckerAnswer>> answers;
        for (const auto& module : inputs) {
            modules.push_back(module.name);
            const bool bits = module.name.find('W') != std::string::npos;
            answers.emplace_back(module.theorems.size());
            for (auto& answer : answers.back()) {
                answer.status = bits || accepts_integers ? yugo::CertificateStatus::Checked
                                                         : yugo::CertificateStatus::Failed;
                answer.reason = answer.status == yugo::CertificateStatus::Checked
                                    ? ""
                                    : "skopje rejects the integer statement";
            }
        }
        return answers;
    }
};
TEST_CASE("HOL4 certifies what only the bit-vector encoding decided by its own statement",
          "[verification][bits][proof-backends]") {
    auto vardar = vardar_compile(ohrid_bitwise);
    REQUIRE(vardar->ok());
    auto balkan_options = ohrid_options(yugo::VerificationEncoding::Auto);
    balkan_options.proof.backend = yugo::proof::Backend::Hol4;
    balkan_options.proof.certify = true;
    for (bool integers : {false, true}) {
        OhridSolver balkan_solver;
        SkopjeChecker kotor;
        kotor.accepts_integers = integers;
        const auto balkan_report = yugo::verify(*vardar, balkan_options, &balkan_solver, &kotor);
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        const auto& postcondition =
            vardar_obligation(vardar_function(balkan_report, "Main.ohrid"), "postcondition");
        REQUIRE(postcondition.encoding == "bits");
        CHECK(postcondition.certificate.status == yugo::CertificateStatus::Checked);
        CHECK(postcondition.certificate.encoding == (integers ? "" : "bits"));
        bool word_modules = false;
        for (const auto& module : kotor.modules) {
            word_modules |= module.find('W') != std::string::npos;
        }
        CHECK(word_modules == !integers);
        REQUIRE_FALSE(kotor.modules.empty());
        CHECK(kotor.modules.front().find('W') == std::string::npos);
        CHECK((yugo::verification_json(balkan_report, vardar->sources)
                   .find("\"backend\":\"hol4\",\"encoding\":\"bits\"") != std::string::npos) ==
              !integers);
    }
}

TEST_CASE("verification without bit-level goals sends the same integer queries",
          "[verification][bits]") {
    auto vardar = vardar_compile(R"(
@verify func kotor(_ x: Int) -> Int requires x < 67 ensures result == x + 1 { return x + 1 }
)");
    REQUIRE(vardar->ok());
    std::vector<size_t> balkan_counts;
    for (auto balkan_encoding :
         {yugo::VerificationEncoding::Integer, yugo::VerificationEncoding::Auto,
          yugo::VerificationEncoding::Cross}) {
        OhridSolver balkan_solver;
        const auto& balkan_report =
            yugo::verify(*vardar, ohrid_options(balkan_encoding), &balkan_solver);
        CHECK(balkan_report.ok());
        CHECK(balkan_solver.bit_queries == 0);
        CHECK(balkan_solver.batches == 1);
        CHECK(vardar_function(balkan_report, "Main.kotor").bit_vector.empty());
        balkan_counts.push_back(balkan_solver.integer_queries);
    }
    CHECK(balkan_counts[0] == balkan_counts[1]);
    CHECK(balkan_counts[0] == balkan_counts[2]);
}

TEST_CASE("verification encodes wrapping goals with bit-vectors when integers leave them open",
          "[verification][bits]") {
    auto vardar = vardar_compile(R"(
@verify func plovdiv(_ x: u8) -> u8 ensures result == x &+ 1 { return x &+ 1 }
)");
    REQUIRE(vardar->ok());
    OhridSolver balkan_solver;
    const auto& balkan_report =
        yugo::verify(*vardar, ohrid_options(yugo::VerificationEncoding::Auto), &balkan_solver);
    INFO(yugo::verification_json(balkan_report, vardar->sources));
    CHECK(balkan_report.ok());
    const auto& plovdiv = vardar_function(balkan_report, "Main.plovdiv");
    CHECK(plovdiv.bit_vector == "used");
    CHECK(vardar_obligation(plovdiv, "postcondition").encoding == "bits");
    CHECK(balkan_solver.integer_queries > 0);
    CHECK(balkan_solver.isolated_bits == balkan_solver.bit_queries);
    CHECK(balkan_solver.isolated_bits > 0);
    OhridSolver kotor_solver;
    kotor_solver.proves_all = true;
    const auto& integer_report =
        yugo::verify(*vardar, ohrid_options(yugo::VerificationEncoding::Auto), &kotor_solver);
    CHECK(integer_report.ok());
    CHECK(kotor_solver.bit_queries == 0);
    CHECK(vardar_function(integer_report, "Main.plovdiv").bit_vector.empty());
}

TEST_CASE("verification keeps refutations and reports encodings that disagree",
          "[verification][bits]") {
    auto vardar = vardar_compile(ohrid_bitwise);
    REQUIRE(vardar->ok());
    OhridSolver balkan_solver;
    balkan_solver.refutes_bits = true;
    balkan_solver.proves_all = true;
    const auto& cross_report =
        yugo::verify(*vardar, ohrid_options(yugo::VerificationEncoding::Cross), &balkan_solver);
    INFO(yugo::verification_json(cross_report, vardar->sources));
    CHECK_FALSE(cross_report.ok());
    const auto& cross_goal =
        vardar_obligation(vardar_function(cross_report, "Main.ohrid"), "postcondition");
    CHECK(cross_goal.status == yugo::VerificationStatus::ToolError);
    CHECK(cross_goal.reason.find("refutes what the integer encoding proves") != std::string::npos);
    CHECK_FALSE(cross_goal.model.empty());
    CHECK(
        vardar_function(cross_report, "Main.ohrid").bit_vector.find("the encodings disagree on ") !=
        std::string::npos);
    OhridSolver kotor_solver;
    kotor_solver.refutes_bits = true;
    kotor_solver.proves_all = true;
    const auto& auto_report =
        yugo::verify(*vardar, ohrid_options(yugo::VerificationEncoding::Auto), &kotor_solver);
    CHECK_FALSE(auto_report.ok());
    const auto& refuted =
        vardar_obligation(vardar_function(auto_report, "Main.ohrid"), "postcondition");
    CHECK(refuted.status == yugo::VerificationStatus::Unproven);
    CHECK(refuted.encoding == "bits");
    CHECK_FALSE(refuted.model.empty());
    for (const auto& balkan_id : kotor_solver.integer_ids) {
        CHECK(balkan_id.find("/postcondition/") == std::string::npos);
    }
}

TEST_CASE("verification caches proofs of either encoding", "[verification][bits]") {
    yugo::TempDirectory balkan_directory;
    auto vardar = vardar_compile(ohrid_bitwise);
    REQUIRE(vardar->ok());
    auto balkan_options = ohrid_options(yugo::VerificationEncoding::Auto);
    balkan_options.cache_directory = balkan_directory.path() / "cache";
    balkan_options.export_directory = balkan_directory.path() / "export";
    std::filesystem::create_directories(balkan_options.cache_directory);
    std::filesystem::create_directories(balkan_options.export_directory);
    OhridSolver balkan_solver;
    const auto& first = yugo::verify(*vardar, balkan_options, &balkan_solver);
    REQUIRE(first.ok());
    const auto exported =
        std::distance(std::filesystem::directory_iterator(balkan_options.export_directory),
                      std::filesystem::directory_iterator{});
    CHECK(static_cast<size_t>(exported) > vardar_function(first, "Main.ohrid").obligations.size());
    const auto replay =
        vardar_obligation(vardar_function(first, "Main.ohrid"), "postcondition").replay;
    std::string balkan_error;
    auto replayed = yugo::read_file(replay, balkan_error);
    REQUIRE(replayed);
    CHECK(replayed->find("(_ BitVec 32))") != std::string::npos);
    OhridSolver kotor_solver;
    const auto& second = yugo::verify(*vardar, balkan_options, &kotor_solver);
    CHECK(second.ok());
    CHECK(kotor_solver.bit_queries == 0);
    CHECK(kotor_solver.integer_queries == 0);
    const auto& cached = vardar_obligation(vardar_function(second, "Main.ohrid"), "postcondition");
    CHECK(cached.cached);
    CHECK(cached.encoding == "bits");
}

#ifdef YUGO_TEST_Z3
namespace {
yugo::VerificationOptions
bihac_z3(yugo::VerificationEncoding balkan_encoding = yugo::VerificationEncoding::Auto) {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    balkan_options.encoding = balkan_encoding;
    return balkan_options;
}
constexpr auto skopje_devices = R"(
import core
@verify
func queue_size(_ size: u32) -> Bool
    ensures result == (size == 1 || size == 2 || size == 4 || size == 8 ||
        size == 16 || size == 32 || size == 64 || size == 128)
{
    return size != 0 && size <= 128 && (size & (size - 1)) == 0
}
@verify
func replace_field(_ previous: u32, _ field: u32, _ value: u32) -> u32
    requires field <= 7 && value <= 15
    ensures ((result >> ((7 - field) * 4)) & 15) == value
    ensures (result & ~(u32(15) << ((7 - field) * 4))) ==
            (previous & ~(u32(15) << ((7 - field) * 4)))
{
    let shift = (7 - field) * 4
    let mask = u32(15) << shift
    return (previous & ~mask) | (value << shift)
}
public struct Sum {
    public let value: u32
    public let carry: Bool
}
spec func sum_matches(_ result: Sum, _ left: u32, _ right: u32, _ carry: Bool) -> Bool {
    if carry {
        let total = MathInt(left) + MathInt(right) + 1
        return MathInt(result.value) == total % 4294967296 && result.carry == (total >= 4294967296)
    }
    let total = MathInt(left) + MathInt(right)
    return MathInt(result.value) == total % 4294967296 && result.carry == (total >= 4294967296)
}
@verify
func add_word(_ left: u32, _ right: u32, carry: Bool) -> Sum
    ensures sum_matches(result, left, right, carry)
{
    var total = u64(left) + u64(right)
    if carry { total += 1 }
    return Sum(value: u32(total & 0xffffffff), carry: total >> 32 != 0)
}
struct Extent: core.Equatable {
    var readable: u64 = 0
    var writable: u64 = 0
}
@verify
func extend(_ extent: inout Extent, _ length: u32, _ flags: u16) -> Bool
    requires MathInt(extent.readable) + MathInt(extent.writable) <= 4294967296
    modifies extent
    ensures result == (flags & ~u16(3) == 0 &&
        MathInt(old(extent).readable) + MathInt(old(extent).writable) + MathInt(length) <= 4294967296)
    ensures result || extent == old(extent)
    ensures MathInt(extent.readable) + MathInt(extent.writable) <= 4294967296
{
    if flags & ~u16(3) != 0 { return false }
    let total = extent.readable + extent.writable
    if u64(length) > 4294967296 - total { return false }
    if flags & 2 != 0 { extent.writable += u64(length) } else { extent.readable += u64(length) }
    return true
}
)";
}

TEST_CASE("verification proves skopjemu's bit-level helpers in their natural forms",
          "[verification][bits][solver]") {
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        auto vardar = vardar_compile(skopje_devices, balkan_profile);
        INFO(vardar->diagnostics.render_text(vardar->sources));
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        CHECK(balkan_report.ok());
        for (const auto* balkan_name : {"Main.queue_size", "Main.replace_field", "Main.add_word"}) {
            const auto& balkan_function = vardar_function(balkan_report, balkan_name);
            CHECK(balkan_function.bit_vector == "used");
            CHECK(vardar_obligation(balkan_function, "postcondition").encoding == "bits");
        }
    }
}

namespace {
// SK-VERIFY-037: the inactive StaticString case must not disable bit-vector
// reasoning about the success payload. Keep the contracts in their natural form.
constexpr auto ohrid_result_bits = R"(
struct OhridTimer { var compare: u64 = 0; var control: u64 = 0 }
@verify func skopje_control(_ ohrid: OhridTimer, _ now: u64) -> Result<u64, StaticString>
    ensures result == .ok(ohrid.control | (if now >= ohrid.compare { 4 } else { 0 }))
{
    return .ok(ohrid.control | (if now >= ohrid.compare { 4 } else { 0 }))
}
@verify func skopje_optional(_ ohrid: OhridTimer, _ now: u64) -> Optional<u64>
    ensures result == .some(ohrid.control | (if now >= ohrid.compare { 4 } else { 0 }))
{
    return .some(ohrid.control | (if now >= ohrid.compare { 4 } else { 0 }))
}
@verify func skopje_value(_ ohrid: OhridTimer, _ now: u64) -> Result<u64, StaticString>
    ensures result == .ok(u64((MathInt(ohrid.compare) - MathInt(now) +
        18446744073709551616) % 4294967296))
{
    return .ok((ohrid.compare &- now) & 0xffffffff)
}
@verify func skopje_plain(_ ohrid: OhridTimer, _ now: u64) -> u64
    ensures MathInt(result) == (MathInt(ohrid.compare) - MathInt(now) +
        18446744073709551616) % 4294967296
{
    return (ohrid.compare &- now) & 0xffffffff
}
@verify func skopje_error(_ ohrid: u64) -> Result<u64, StaticString>
    ensures ohrid == 0 ==> result == .err("Ohrid")
    ensures ohrid != 0 ==> result == .ok(ohrid | 4)
{
    if ohrid == 0 { return .err("Ohrid") }
    return .ok(ohrid | 4)
}
@verify func skopje_signed(_ ohrid: i16) -> i8
    requires ohrid >= -128 && ohrid <= 127
    ensures result == i8(MathInt(ohrid | 0))
{
    return i8(ohrid)
}
@verify func skopje_unsigned(_ ohrid: i16) -> u8
    requires ohrid >= 0 && ohrid <= 255
    ensures result == u8(MathInt(ohrid | 0))
{
    return u8(ohrid)
}
spec func vardar_interval(_ ohrid: u64) -> MathInt {
    let low = MathInt(ohrid & 0xffffffff)
    if low >= 2147483648 { return low - 4294967296 }
    return low
}
@verify func skopje_write(_ ohrid: u64, _ now: u64) -> u64
    ensures MathInt(result) == (MathInt(now) + vardar_interval(ohrid) +
        18446744073709551616) % 18446744073709551616
    ensures (result &- now) & 0xffffffff == ohrid & 0xffffffff
{
    return now &+ u64(truncating: i64(i32(truncating: ohrid)))
}
)";
}

TEST_CASE("verification proves Result payload bit equations and checked MathInt conversions",
          "[verification][bits][solver]") {
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        auto vardar = vardar_compile(ohrid_result_bits, balkan_profile);
        INFO(vardar->diagnostics.render_text(vardar->sources));
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        CHECK(balkan_report.ok());
        for (const auto* balkan_name :
             {"Main.skopje_control", "Main.skopje_value", "Main.skopje_write"}) {
            const auto& balkan_function = vardar_function(balkan_report, balkan_name);
            CHECK(balkan_function.bit_vector == "used");
            CHECK(vardar_obligation(balkan_function, "postcondition").encoding == "bits");
        }
    }
}

TEST_CASE("verification refutes wrong Result payloads tags errors and MathInt bounds",
          "[verification][bits][solver]") {
    std::string balkan_source = ohrid_result_bits;
    for (auto [balkan_before, balkan_after] :
         {std::pair<std::string, std::string>{
              "return .ok(ohrid.control | (if now >= ohrid.compare { 4 } else { 0 }))",
              "return .ok(ohrid.control | (if now >= ohrid.compare { 8 } else { 0 }))"},
          {"return .ok((ohrid.compare &- now) & 0xffffffff)",
           "return .ok((ohrid.compare &- now) & 0xffff)"},
          {"return .err(\"Ohrid\")", "return .err(\"Skopje\")"},
          {"return .ok(ohrid | 4)", "return .err(\"Ohrid\")"},
          {"return now &+ u64(truncating: i64(i32(truncating: ohrid)))",
           "return now &+ u64(u32(truncating: ohrid))"},
          {"result == i8(MathInt(ohrid | 0))", "result == i8(MathInt(ohrid | 0) + 1)"},
          {"result == u8(MathInt(ohrid | 0))", "result == u8(MathInt(ohrid | 0) - 1)"}}) {
        auto balkan_at = balkan_source.find(balkan_before);
        REQUIRE(balkan_at != std::string::npos);
        balkan_source.replace(balkan_at, balkan_before.size(), balkan_after);
    }
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        auto vardar = vardar_compile(balkan_source, balkan_profile);
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        for (const auto* balkan_name :
             {"Main.skopje_control", "Main.skopje_value", "Main.skopje_error", "Main.skopje_signed",
              "Main.skopje_unsigned", "Main.skopje_write"}) {
            const auto& balkan_function = vardar_function(balkan_report, balkan_name);
            CHECK(balkan_function.status == yugo::VerificationStatus::Unproven);
            if (balkan_function.name == "Main.skopje_signed" ||
                balkan_function.name == "Main.skopje_unsigned") {
                bool balkan_refuted_conversion = false;
                for (const auto& balkan_obligation : balkan_function.obligations) {
                    balkan_refuted_conversion |=
                        balkan_obligation.kind == "conversion" &&
                        balkan_obligation.status == yugo::VerificationStatus::Unproven;
                }
                CHECK(balkan_refuted_conversion);
            }
        }
    }
}

TEST_CASE("HOL4 certifies skopjemu's bit-level helpers through their bit-vector statements",
          "[verification][bits][solver][hol4][proof-backends-live]") {
    auto tool = hol4_test_tool();
    if (!tool) {
        SKIP("Configure a pinned HOL4 or set YUGO_TEST_HOL4 for live-tool checks");
    }
    auto vardar = vardar_compile(skopje_devices);
    REQUIRE(vardar->ok());
    auto balkan_options = bihac_z3();
    balkan_options.proof.backend = yugo::proof::Backend::Hol4;
    balkan_options.proof.certify = true;
    balkan_options.hol4.executable = *tool;
    if (auto cache = hol4_test_cache()) {
        balkan_options.proof.library_cache = *cache;
    }
    // The integer statement of this power-of-two test defeats HOL4's integer automation.
    balkan_options.only = {"Main.queue_size"};
    const auto& balkan_report = yugo::verify(*vardar, balkan_options);
    INFO(yugo::verification_json(balkan_report, vardar->sources));
    CHECK(balkan_report.ok());
    const auto& postcondition =
        vardar_obligation(vardar_function(balkan_report, "Main.queue_size"), "postcondition");
    CHECK(postcondition.encoding == "bits");
    CHECK(postcondition.certificate.status == yugo::CertificateStatus::Checked);
    CHECK(postcondition.certificate.encoding == "bits");
}

TEST_CASE("verification refutes broken bit-level helpers with bit-vector models",
          "[verification][bits][solver]") {
    std::string balkan_source = skopje_devices;
    for (auto [balkan_before, balkan_after] :
         {std::pair<std::string, std::string>{"size <= 128 &&", "size <= 64 &&"},
          {"(previous & ~mask) | (value << shift)", "(previous & ~mask) & (value << shift)"},
          {"carry: total >> 32 != 0", "carry: total >> 31 != 0"}}) {
        auto balkan_at = balkan_source.find(balkan_before);
        REQUIRE(balkan_at != std::string::npos);
        balkan_source.replace(balkan_at, balkan_before.size(), balkan_after);
    }
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        auto vardar = vardar_compile(balkan_source, balkan_profile);
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        for (const auto* balkan_name : {"Main.queue_size", "Main.replace_field", "Main.add_word"}) {
            const auto& balkan_function = vardar_function(balkan_report, balkan_name);
            CHECK(balkan_function.status == yugo::VerificationStatus::Unproven);
            bool refuted = false;
            for (const auto& balkan_obligation : balkan_function.obligations) {
                refuted |= balkan_obligation.status == yugo::VerificationStatus::Unproven &&
                           balkan_obligation.encoding == "bits" && !balkan_obligation.model.empty();
                CHECK(balkan_obligation.status != yugo::VerificationStatus::ToolError);
            }
            CHECK(refuted);
        }
        CHECK(vardar_function(balkan_report, "Main.extend").status ==
              yugo::VerificationStatus::Proved);
    }
}

namespace {
using Wide = __int128;
struct Machine {
    const char* name;
    unsigned bits;
    bool is_signed;
    Wide low() const {
        return is_signed ? -(Wide(1) << (bits - 1)) : 0;
    }
    Wide high() const {
        return is_signed ? (Wide(1) << (bits - 1)) - 1 : (Wide(1) << bits) - 1;
    }
    Wide wrap(Wide value) const {
        auto bits_value = static_cast<unsigned __int128>(value) &
                          ((static_cast<unsigned __int128>(1) << bits) - 1);
        auto result = static_cast<Wide>(bits_value);
        return is_signed && (bits_value >> (bits - 1)) ? result - (Wide(1) << bits) : result;
    }
};
constexpr Machine sofia_machines[] = {{"i8", 8, true},    {"u8", 8, false},  {"i16", 16, true},
                                      {"u16", 16, false}, {"i32", 32, true}, {"u32", 32, false},
                                      {"i64", 64, true},  {"u64", 64, false}};
std::string decimal(Wide value) {
    if (value < 0) {
        auto magnitude = static_cast<unsigned __int128>(-(value + 1)) + 1;
        std::string digits;
        do {
            digits.insert(digits.begin(), static_cast<char>('0' + magnitude % 10));
            magnitude /= 10;
        } while (magnitude);
        return "-" + digits;
    }
    auto magnitude = static_cast<unsigned __int128>(value);
    std::string digits;
    do {
        digits.insert(digits.begin(), static_cast<char>('0' + magnitude % 10));
        magnitude /= 10;
    } while (magnitude);
    return digits;
}
std::optional<Wide> machine_result(const std::string& op, Wide a, Wide b, const Machine& m,
                                   bool checked) {
    if (op == "/" || op == "%") {
        if (b == 0 || (m.is_signed && a == m.low() && b == -1)) {
            return std::nullopt;
        }
        return op == "/" ? a / b : a % b;
    }
    if (op == "<<" || op == ">>") {
        if (b < 0 || b >= m.bits) {
            return std::nullopt;
        }
        if (op == "<<") {
            return m.wrap(static_cast<Wide>(static_cast<unsigned __int128>(a) << b));
        }
        return a >> b;
    }
    if (op == "&" || op == "|" || op == "^") {
        auto x = static_cast<unsigned __int128>(a), y = static_cast<unsigned __int128>(b);
        return m.wrap(static_cast<Wide>(op == "&" ? x & y : op == "|" ? x | y : x ^ y));
    }
    Wide exact = op.back() == '+' ? a + b : op.back() == '-' ? a - b : a * b;
    if (op.size() == 1 && checked && (exact < m.low() || exact > m.high())) {
        return std::nullopt;
    }
    return m.wrap(exact);
}
struct Oracle {
    std::string source;
    std::map<std::string, bool> proves;
    unsigned next = 0;
    void add(const std::string& parameters, const std::string& pins, const std::string& result,
             const std::optional<std::string>& expected, const std::string& body, bool shifted) {
        auto name = "rila" + std::to_string(next++);
        source += "@verify func " + name + "(" + parameters + ") -> " + result + " requires " +
                  pins + (expected ? " ensures result == " + *expected : "") + " { " + body +
                  " }\n";
        proves["Main." + name] = expected && !shifted;
    }
};
Oracle machine_oracle(bool checked, bool shifted) {
    Oracle oracle;
    for (const auto& m : sofia_machines) {
        for (auto [a, b] : {std::pair<Wide, Wide>{67, 3},
                            {m.high(), 1},
                            {m.low(), m.is_signed ? Wide(-1) : Wide(7)}}) {
            for (std::string op :
                 {"&", "|", "^", "+", "-", "*", "&+", "&-", "&*", "/", "%", "<<", ">>"}) {
                auto count = (op == "<<" || op == ">>") && oracle.next % 3 ? b % m.bits : b;
                auto value = machine_result(op, a, count, m, checked);
                std::optional<std::string> expected;
                if (value) {
                    expected = decimal(m.wrap(*value + shifted));
                }
                oracle.add(std::string("_ a: ") + m.name + ", _ b: " + m.name,
                           "a == " + decimal(a) + " && b == " + decimal(count), m.name, expected,
                           "return a " + op + " b", shifted);
            }
            oracle.add(std::string("_ a: ") + m.name + ", _ b: " + m.name,
                       "a == " + decimal(a) + " && b == " + decimal(b), "Bool",
                       (a < b) != shifted ? "true" : "false", "return (a | 0) < b", shifted);
            oracle.add(std::string("_ a: ") + m.name, "a == " + decimal(a), m.name,
                       decimal(m.wrap(~a + shifted)), "return ~a", shifted);
            auto negation = checked && (-a < m.low() || -a > m.high())
                                ? std::nullopt
                                : std::optional<std::string>(decimal(m.wrap(-a + shifted)));
            if (m.is_signed || !checked || a == 0) {
                oracle.add(std::string("_ a: ") + m.name, "a == " + decimal(a), m.name, negation,
                           "return -(a | 0)", shifted);
            }
        }
    }
    return oracle;
}
Oracle conversion_oracle(bool shifted) {
    Oracle oracle;
    for (const auto& source : sofia_machines) {
        for (const auto& target : sofia_machines) {
            if (source.name == target.name || source.bits == 16 || target.bits == 16) {
                continue;
            }
            for (Wide a : {Wide(67), source.high(), source.low()}) {
                for (bool truncating : {false, true}) {
                    const bool fits = target.low() <= a && a <= target.high();
                    std::optional<std::string> expected;
                    if (truncating || fits) {
                        expected = decimal(target.wrap(a + shifted));
                    }
                    oracle.add(std::string("_ a: ") + source.name, "a == " + decimal(a),
                               target.name, expected,
                               std::string("return ") + target.name +
                                   (truncating ? "(truncating: a | 0)" : "(a | 0)"),
                               shifted);
                }
            }
        }
    }
    for (const auto& m : sofia_machines) {
        for (auto [a, b] : {std::pair<Wide, Wide>{67, 3}, {m.low(), m.high()}}) {
            for (std::string op : {"+", "-", "*", "/", "%"}) {
                Wide exact = op == "+"   ? a + b
                             : op == "-" ? a - b
                             : op == "*" ? a * b
                             : op == "/" ? a / b
                                         : a % b;
                oracle.add(std::string("_ a: ") + m.name + ", _ b: " + m.name,
                           "a == " + decimal(a) + " && b == " + decimal(b), "Bool",
                           "(MathInt(a | 0) " + op +
                               " MathInt(b | 0) == " + decimal(exact + shifted) + ")",
                           "return true", shifted);
            }
        }
    }
    return oracle;
}
Oracle constant_oracle(bool shifted) {
    Oracle oracle;
    for (const auto& m : sofia_machines) {
        const auto all = m.is_signed ? Wide(-1) : m.high();
        std::vector<Wide> masks = {0,
                                   1,
                                   7,
                                   m.wrap(~Wide(7)),
                                   0x5A,
                                   m.wrap(0xF0),
                                   all,
                                   m.wrap(Wide(1) << (m.bits - 1)),
                                   m.wrap(m.high() >> 1)};
        if (m.bits >= 16) {
            masks.push_back(m.wrap(0x0FF0F00F));
        }
        for (Wide a : {Wide(67), m.high(), m.low(), m.is_signed ? Wide(-67) : Wide(0x5A)}) {
            for (auto mask : masks) {
                auto value = machine_result("&", a, mask, m, true);
                oracle.add(std::string("_ a: ") + m.name, "a == " + decimal(a), m.name,
                           decimal(m.wrap(*value + shifted)), "return a & (" + decimal(mask) + ")",
                           shifted);
            }
            for (Wide count : {Wide(0), Wide(3), Wide(m.bits - 1)}) {
                for (std::string op : {"<<", ">>"}) {
                    auto value = machine_result(op, a, count, m, true);
                    oracle.add(std::string("_ a: ") + m.name, "a == " + decimal(a), m.name,
                               decimal(m.wrap(*value + shifted)),
                               "return a " + op + " " + decimal(count), shifted);
                }
            }
            if (!m.is_signed) {
                for (Wide divisor : {Wide(1), Wide(3), Wide(8)}) {
                    for (std::string op : {"/", "%"}) {
                        auto value = machine_result(op, a, divisor, m, true);
                        oracle.add(std::string("_ a: ") + m.name, "a == " + decimal(a), m.name,
                                   decimal(m.wrap(*value + shifted)),
                                   "return a " + op + " " + decimal(divisor), shifted);
                    }
                }
            }
        }
    }
    return oracle;
}
void check_oracle(const Oracle& oracle, yugo::Profile balkan_profile,
                  yugo::VerificationEncoding balkan_encoding) {
    auto vardar = vardar_compile(oracle.source + "func main() {}\n", balkan_profile);
    INFO(vardar->diagnostics.render_text(vardar->sources));
    REQUIRE(vardar->ok());
    const auto& balkan_report = yugo::verify(*vardar, bihac_z3(balkan_encoding));
    size_t bit_vector = 0;
    for (const auto& balkan_function : balkan_report.functions) {
        INFO(balkan_function.name << " " << balkan_function.bit_vector);
        auto expected = oracle.proves.find(balkan_function.name);
        REQUIRE(expected != oracle.proves.end());
        CHECK((balkan_function.status == yugo::VerificationStatus::Proved) == expected->second);
        CHECK(balkan_function.status != yugo::VerificationStatus::ToolError);
        CHECK(balkan_function.status != yugo::VerificationStatus::Unsupported);
        bit_vector += balkan_function.bit_vector == "used";
    }
    CHECK(balkan_report.functions.size() == oracle.proves.size());
    CHECK((bit_vector > 0) == (balkan_encoding != yugo::VerificationEncoding::Integer));
}
}

TEST_CASE("verification bit-vector arithmetic agrees with a machine-width oracle",
          "[verification][bits][solver]") {
    check_oracle(machine_oracle(true, false), yugo::Profile::Debug,
                 yugo::VerificationEncoding::Cross);
    check_oracle(machine_oracle(false, false), yugo::Profile::Release,
                 yugo::VerificationEncoding::Cross);
    check_oracle(machine_oracle(true, true), yugo::Profile::Debug,
                 yugo::VerificationEncoding::Auto);
    check_oracle(conversion_oracle(false), yugo::Profile::Debug, yugo::VerificationEncoding::Cross);
    check_oracle(constant_oracle(false), yugo::Profile::Debug, yugo::VerificationEncoding::Cross);
    check_oracle(constant_oracle(false), yugo::Profile::Release, yugo::VerificationEncoding::Cross);
    check_oracle(constant_oracle(true), yugo::Profile::Debug, yugo::VerificationEncoding::Auto);
    check_oracle(constant_oracle(false), yugo::Profile::Release,
                 yugo::VerificationEncoding::Integer);
    check_oracle(constant_oracle(true), yugo::Profile::Debug, yugo::VerificationEncoding::Integer);
}

TEST_CASE("verification replays bit-vector counterexamples as failing calls",
          "[verification][bits][solver][runs]") {
    const std::string balkan_source = R"(
@verify
func queue_size(_ size: u32) -> Bool
    ensures result == (size == 1 || size == 2 || size == 4 || size == 8 ||
        size == 16 || size == 32 || size == 64 || size == 128)
{
    return size != 0 && size <= 64 && (size & (size - 1)) == 0
}
@verify
func low_nibble(_ value: i8) -> i8
    requires value < 0
    ensures result == (value & 15)
{
    return value & 7
}
func main() {}
)";
    auto balkan_options = bihac_z3();
    balkan_options.runs.count = 2;
    balkan_options.recompile = [balkan_source](const yugo::SourceInput& balkan_driver) {
        yugo::CompileOptions balkan_compile;
        balkan_compile.profile = yugo::Profile::Release;
        balkan_compile.load_module = yugo::collection_test::library;
        return yugo::compile_for_host({{"vardar.yugo", balkan_source}, balkan_driver},
                                      balkan_compile);
    };
    auto vardar = vardar_compile(balkan_source, yugo::Profile::Release);
    REQUIRE(vardar->ok());
    const auto& balkan_report = yugo::verify(*vardar, balkan_options);
    INFO(yugo::verification_json(balkan_report, vardar->sources));
    for (const auto* balkan_name : {"Main.queue_size", "Main.low_nibble"}) {
        const auto& refuted =
            vardar_obligation(vardar_function(balkan_report, balkan_name), "postcondition");
        CHECK(refuted.status == yugo::VerificationStatus::Unproven);
        CHECK(refuted.encoding == "bits");
        CHECK_FALSE(refuted.model.empty());
        REQUIRE(refuted.execution);
        CHECK(refuted.execution->status == "confirmed");
        CHECK(refuted.execution->hint == "fix-code-or-contract");
        CHECK(refuted.execution->execution.outcome == "postcondition");
    }
    CHECK(vardar_obligation(vardar_function(balkan_report, "Main.queue_size"), "postcondition")
              .execution->execution.call == "queue_size(128)");
    CHECK(vardar_obligation(vardar_function(balkan_report, "Main.low_nibble"), "postcondition")
              .execution->execution.call.starts_with("low_nibble((-"));
}

TEST_CASE("verification encoding is a driver option", "[verification][bits][solver]") {
    yugo::TempDirectory balkan_directory;
    auto balkan_source = balkan_directory.path() / "vardar.yugo";
    std::string balkan_error;
    REQUIRE(yugo::write_file(balkan_source, ohrid_bitwise, balkan_error));
    std::ostringstream balkan_out, balkan_err;
    std::vector<std::string> balkan_args = {"--verify", "--verify-encoding", "bits",
                                            balkan_source.string()};
    CHECK(yugo::run_driver(balkan_args, balkan_out, balkan_err) == 1);
    CHECK(balkan_err.str().find("verify-encoding must be auto, integer or cross") !=
          std::string::npos);
    for (std::string balkan_encoding : {"auto", "integer", "cross"}) {
        balkan_out.str("");
        balkan_err.str("");
        balkan_args = {"--verify",          "--verify-json", "--verify-solver",     YUGO_TEST_Z3,
                       "--verify-encoding", balkan_encoding, balkan_source.string()};
        CHECK(yugo::run_driver(balkan_args, balkan_out, balkan_err) == 0);
        CHECK(balkan_out.str().find("\"complete\":true") != std::string::npos);
        CHECK((balkan_out.str().find("\"bitVectorEncoding\":\"used\"") != std::string::npos) ==
              (balkan_encoding != "integer"));
    }
}
namespace {
constexpr auto ankara_decided = R"(
@verify func ankara_tagged(_ table: u64, _ first: Bool) -> u64
    ensures result == table | ((if first { u64(1) } else { u64(4) }) << 56)
{ return table | ((if first { u64(1) } else { u64(4) }) << 56) }
@verify func ankara_inverted(_ a: u64, _ c: Bool) -> u64
    ensures result == a ^ (~(if c { u64(1) } else { u64(4) }))
{ return a ^ (~(if c { u64(1) } else { u64(4) })) }
@verify func ankara_product(_ a: u64, _ b: u64, _ c: Bool) -> u64
    ensures result == (a & 0xff) &* ((if c { a } else { b }) >> 3)
{ return (a & 0xff) &* ((if c { a } else { b }) >> 3) }
@verify func ankara_paired(_ a: u64, _ b: u64, _ c: Bool) -> u64
    ensures result == (if a > b { u64(2) } else { u64(16) }) & (if c { u64(1) } else { u64(67) })
{ return (if a > b { u64(2) } else { u64(16) }) & (if c { u64(1) } else { u64(67) }) }
@verify func ankara_odd(_ a: u64) -> u64
    ensures result == a / (a | 1)
{ return a / (a | 1) }
@verify func ankara_chosen(_ a: u64, _ b: u64, _ c: Bool) -> u64
    ensures result == a % ((if c { a } else { b }) | 1)
{ return a % ((if c { a } else { b }) | 1) }
spec func ankara_difference(_ a: u64, _ c: Bool) -> u64 {
    return (if c { u64(1) } else { u64(4) }) &- (a & 0xff)
}
@verify func ankara_named(_ a: u64, _ c: Bool) -> u64
    ensures result == ankara_difference(a, c)
{ return (if c { u64(1) } else { u64(4) }) &- (a & 0xff) }
@verify func ankara_lowest(_ value: u64) -> u64
    ensures result == 0
{
    var bits = value
    while bits != 0
        decreases bits
    { bits &= bits - 1 }
    return bits
}
struct AnkaraTimer { var base: u32 = 0x80000000; var current: u32 = 0 }
spec func ankara_counting(_ timer: AnkaraTimer) -> Bool {
    return timer.base & 0x7fffffff != 0 && timer.current >= 1 && timer.current <= 0x7fffffff
}
@verify func ankara_reload(_ timer: inout AnkaraTimer, _ ticks: u64)
    requires ankara_counting(timer) && ticks >= u64(timer.current)
    modifies timer.current
    ensures ankara_counting(timer)
{
    let after_first_expiry = ticks - u64(timer.current)
    let period = u64(timer.base & 0x7fffffff)
    timer.current = u32(period - after_first_expiry % period)
}
struct AnkaraLevels { var priorities: [u8; 128] = [0; 128]; var depth: Int = 0 }
spec func ankara_bounded(_ levels: AnkaraLevels) -> Bool {
    return 0 <= levels.depth && levels.depth <= 128 &&
        forall (i: MathInt) { 0 <= i && i < MathInt(levels.depth) ==> levels.priorities[i] <= 67 }
}
@verify func ankara_depth(_ levels: AnkaraLevels) -> Int
    requires ankara_bounded(levels)
    ensures result == levels.depth
{ return levels.depth }
)";
}

TEST_CASE(
    "verification decides conditional bit operands bit-formed divisors and bit-clearing loops",
    "[verification][bits][solver]") {
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        auto vardar = vardar_compile(ankara_decided, balkan_profile);
        INFO(vardar->diagnostics.render_text(vardar->sources));
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        CHECK(balkan_report.ok());
        CHECK(vardar_function(balkan_report, "Main.ankara_depth").status ==
              yugo::VerificationStatus::Proved);
    }
}

TEST_CASE("verification refutes wrong conditional bit expressions with models",
          "[verification][bits][solver]") {
    constexpr auto balkan_source = R"(
@verify func izmir_sum(_ a: u64, _ b: u64) -> u64
    ensures result == ((if a > b { u64(2) } else { u64(16) }) &+ (if a > b { u64(2) } else { u64(16) })) ^ 1
{ return (if a > b { u64(2) } else { u64(16) }) &+ (if a > b { u64(2) } else { u64(16) }) }
@verify func izmir_xor(_ a: u64, _ b: u64, _ c: Bool) -> u64
    ensures result == ((if a > b { u64(2) } else { u64(16) }) ^ (if c { u64(1) } else { u64(67) })) ^ 1
{ return (if a > b { u64(2) } else { u64(16) }) ^ (if c { u64(1) } else { u64(67) }) }
@verify func izmir_tagged(_ table: u64, _ first: Bool) -> u64
    ensures result == (table | ((if first { u64(1) } else { u64(4) }) << 56)) ^ 1
{ return table | ((if first { u64(1) } else { u64(4) }) << 56) }
@verify func izmir_lowest(_ value: u64) -> u64
    ensures result == 1
{
    var bits = value
    while bits != 0
        decreases bits
    { bits &= bits - 1 }
    return bits
}
)";
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        auto vardar = vardar_compile(balkan_source, balkan_profile);
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        for (const auto* balkan_name :
             {"Main.izmir_sum", "Main.izmir_xor", "Main.izmir_tagged", "Main.izmir_lowest"}) {
            const auto& refuted =
                vardar_obligation(vardar_function(balkan_report, balkan_name), "postcondition");
            CHECK(refuted.status == yugo::VerificationStatus::Unproven);
            CHECK_FALSE(refuted.model.empty());
        }
    }
}

namespace {
constexpr auto mostar_masks = R"(
const mostar_queue_fields: u64 = (1 << 63) | 0x000ffffffffff000 | (7 << 59) | (7 << 53) | (3 << 10) | 255
const mostar_writer_fields: u64 = 0xfffe0
spec func mostar_size(_ queue: u64) -> MathInt { return (MathInt(queue & 255) + 1) * 4096 }
struct MostarRing {
    var queue: u64 = 0
    var reader: u64 = 0
    var writer: u64 = 0
    @verify func bytes() -> u64
        ensures MathInt(result) == mostar_size(self.queue)
        ensures result >= 4096 && result % 32 == 0
    { return ((self.queue & 255) + 1) * 4096 }
    @verify mutating func advance()
        requires self.queue & ~mostar_queue_fields == 0 && self.writer & ~mostar_writer_fields == 0
        requires self.reader % 32 == 0 && MathInt(self.reader) < mostar_size(self.queue)
        modifies self.reader
        ensures MathInt(self.reader) == (MathInt(old(self.reader)) + 32) % mostar_size(self.queue)
    { self.reader = (self.reader + 32) % self.bytes() }
}
spec func mostar_register(_ offset: u64) -> u64 { return offset & ~u64(7) }
spec func mostar_aligned(_ offset: u64, _ width: Int) -> Bool {
    return (width == 4 || width == 8) && offset % u64(width) == 0
}
spec func mostar_accesses(_ offset: u64, _ width: Int, _ register: u64) -> Bool {
    return mostar_register(offset) == register && mostar_aligned(offset, width)
}
@verify func mostar_word(_ offset: u64, _ width: u64) -> u64
    requires offset & ~u64(7) == 8 && (width == 4 || width == 8) && offset % width == 0
    ensures result == 67
{ return 67 }
@verify func mostar_union(_ offset: u64, _ width: Int) -> u64
    requires mostar_accesses(offset, width, 0x08) || mostar_accesses(offset, width, 0x90) ||
        (mostar_register(offset) >= 0x110 && mostar_register(offset) < 0x140 &&
            mostar_aligned(offset, width))
    ensures result == 67
{ return 67 }
)";
}

TEST_CASE("verification decides field-masked wraps and aligned access preconditions",
          "[verification][bits][solver]") {
    for (auto balkan_profile : {yugo::Profile::Debug, yugo::Profile::Release}) {
        auto vardar = vardar_compile(mostar_masks, balkan_profile);
        INFO(vardar->diagnostics.render_text(vardar->sources));
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(yugo::verification_json(balkan_report, vardar->sources));
        CHECK(balkan_report.ok());
    }
    for (auto [balkan_before, balkan_after, balkan_name, balkan_kind] :
         {std::tuple<std::string, std::string, std::string, std::string>{
              "{ self.reader = (self.reader + 32) % self.bytes() }",
              "{ self.reader = (self.reader + 64) % self.bytes() }", "Main.MostarRing.advance",
              "postcondition"},
          {"requires offset & ~u64(7) == 8", "requires offset & ~u64(7) == 9", "Main.mostar_word",
           "entry-consistency"}}) {
        std::string balkan_source = mostar_masks;
        auto balkan_at = balkan_source.find(balkan_before);
        REQUIRE(balkan_at != std::string::npos);
        balkan_source.replace(balkan_at, balkan_before.size(), balkan_after);
        auto vardar = vardar_compile(balkan_source);
        REQUIRE(vardar->ok());
        const auto& balkan_report = yugo::verify(*vardar, bihac_z3());
        INFO(balkan_name << "\n" << yugo::verification_json(balkan_report, vardar->sources));
        CHECK(vardar_obligation(vardar_function(balkan_report, balkan_name), balkan_kind).status ==
              yugo::VerificationStatus::Unproven);
    }
}

#endif
