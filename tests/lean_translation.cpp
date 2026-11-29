#include "../src/verify/artifacts.h"
#include "borrow_harness.h"
#include "hosted_compile.h"
#include "lean_support.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <sstream>

namespace {
constexpr auto ohrid_program = R"(struct Ohrid { var lake: u8; var depth: u16 }
enum Struga { case calm; case wind(u8) }

@verify
func plovdiv(_ ohrid: inout Ohrid, _ weather: Struga, _ steps: u8, _ divisor: u8) -> u16
    requires divisor > 0 && steps <= 8
    modifies ohrid
{
    var total: u16 = 0
    for _ in 0..<steps {
        switch weather {
        case .calm: total = total &+ u16(ohrid.lake)
        case .wind(let gust): total = total &+ u16(gust) * 2
        }
        if ohrid.lake % 2 == 0 { ohrid.lake = ohrid.lake &+ 3 } else { ohrid.lake = ohrid.lake / 2 }
    }
    ohrid.depth = total / u16(divisor)
    return total % 1000
}

func next(_ state: inout u32) -> u32 {
    state = state &* 1664525 &+ 1013904223
    return state
}

func main() -> Int {
    var state: u32 = 67
    for index in 0..<67 {
        let bits = next(&state)
        var ohrid = Ohrid(lake: u8(bits & 0xFF), depth: u16((bits >> 8) & 0xFFFF))
        let gust = u8((bits >> 8) & 0xFF)
        var weather = Struga.calm
        if (bits >> 24) % 2 == 1 { weather = .wind(gust) }
        let steps = u8((bits >> 25) % 9)
        let divisor = u8((bits >> 16) & 0xFF) | 1
        print(ohrid.lake)
        print(ohrid.depth)
        print((bits >> 24) % 2)
        print(gust)
        print(steps)
        print(divisor)
        let result = plovdiv(&ohrid, weather, steps, divisor)
        print(index)
        print(result)
        print(ohrid.lake)
        print(ohrid.depth)
    }
    return 67
}
)";

const yugo::VerificationReport& sofia_translate(yugo::Compilation& balkan_compilation,
                                                std::vector<std::string> balkan_roots,
                                                BosphorusChecker& bosphorus_checker) {
    yugo::VerificationOptions balkan_options;
    balkan_options.lean.translate = std::move(balkan_roots);
    static BosphorusSolver bosphorus;
    return yugo::verify(balkan_compilation, balkan_options, &bosphorus, &bosphorus_checker);
}
}

TEST_CASE("Lean translation emits one variable per local, joins, loops and traps",
          "[verification][lean-printer]") {
    auto izmir = yugo::compile_for_host({{"ohrid.yugo", ohrid_program}});
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    BosphorusChecker bosphorus;
    const auto& balkan_report = sofia_translate(*izmir, {"Main.plovdiv"}, bosphorus);
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.translation_error.empty());
    CHECK(balkan_report.translated == std::vector<std::string>{"Main.plovdiv"});
    REQUIRE(bosphorus.balkan_modules.size() == 1);
    const auto& balkan_module = bosphorus.balkan_modules[0];
    CHECK(balkan_module.name == "YugoExport");
    CHECK(balkan_module.proof_name == "YugoExportCheck");
    CHECK(balkan_module.proof.find("theorem YugoExportCheck.compiles : True") != std::string::npos);
    const auto& balkan_text = balkan_module.statement;
    INFO(balkan_text);
    for (const char* balkan_fragment : {
             "structure Ohrid where\n  lake : (BitVec 8)\n  depth : (BitVec 16)",
             "inductive Struga where\n  | calm\n  | wind (f0 : (BitVec 8))",
             "def Main.plovdiv (ohrid : Ohrid) (weather : Struga) (steps : (BitVec 8)) "
             "(divisor : (BitVec 8)) : Except Yugo.Trap ((BitVec 16) × Ohrid) := do",
             "| 0 => throw Yugo.Trap.nontermination",
             "(Yugo.iterations false false ",
             "(← Yugo.div false ",
             "(← Yugo.mul false ",
             "throw Yugo.Trap.variant",
             "let l1_ohrid := { l1_ohrid with lake := ",
             "| Sum.inl out => return out",
         }) {
        CHECK(balkan_text.find(balkan_fragment) != std::string::npos);
    }
    CHECK(
        std::regex_search(balkan_text, std::regex(R"(def Main\.plovdiv\.loop\d+ \(fuel : Nat\))")));
    CHECK(std::regex_search(balkan_text, std::regex(R"(let j\d+ : Ohrid → Struga → )")));
    CHECK(balkan_text.find("(← mul ") == std::string::npos);
    CHECK(balkan_text.find("Frame") == std::string::npos);
}

TEST_CASE("Lean translation renders static strings as their bytes",
          "[verification][lean-printer]") {
    auto izmir = yugo::compile_for_host({{"varna.yugo", R"(
@verify func varna(_ reg: u64, _ value: u64) -> Result<u64, StaticString>
    ensures reg == 0 ==> result == .ok(value | 4)
    ensures reg != 0 ==> result == .err("Ohrid")
{
    if reg != 0 { return .err("Ohrid") }
    return .ok(value | 4)
}
)"}});
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    BosphorusChecker bosphorus;
    const auto& balkan_report = sofia_translate(*izmir, {"Main.varna"}, bosphorus);
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.translation_error.empty());
    REQUIRE(bosphorus.balkan_modules.size() == 1);
    const auto& balkan_text = bosphorus.balkan_modules[0].statement;
    INFO(balkan_text);
    CHECK(balkan_text.find("(f0 : (List (BitVec 8)))") != std::string::npos);
    CHECK(balkan_text.find("[(BitVec.ofNat 8 79), (BitVec.ofNat 8 104), (BitVec.ofNat 8 114), "
                           "(BitVec.ofNat 8 105), (BitVec.ofNat 8 100)]") != std::string::npos);
}

TEST_CASE("Lean translation fails closed with E0408", "[verification][lean-printer]") {
    const std::pair<const char*, const char*> balkan_cases[] = {
        {R"(@verify func varna(_ n: u8) -> u8 {
    var k = n
    while k > 0 decreases MathInt(k) { k = k - 1 }
    return k
})",
         "while loops have no Lean translation yet"},
        {R"(@verify func varna(_ n: u8) -> u8 decreases MathInt(n) {
    if n == 0 { return 0 }
    return varna(n - 1)
})",
         "recursive functions have no Lean translation yet"},
        {R"(@verify func varna(_ n: u8) -> u8 { return n })", "is not a verified executable"},
    };
    for (const auto& [balkan_source, balkan_message] : balkan_cases) {
        INFO(balkan_source);
        auto izmir = yugo::compile_for_host({{"varna.yugo", balkan_source}});
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE(izmir->ok());
        BosphorusChecker bosphorus;
        auto balkan_root = std::string(balkan_message).find("not a verified") != std::string::npos
                               ? "Main.nowhere"
                               : "Main.varna";
        const auto& balkan_report = sofia_translate(*izmir, {balkan_root}, bosphorus);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0408");
        CHECK(balkan_report.translation_error.find(balkan_message) != std::string::npos);
        CHECK(bosphorus.balkan_calls == 0);
        for (const auto& balkan_function : balkan_report.functions) {
            CHECK(balkan_function.status == yugo::VerificationStatus::Proved);
        }
    }

    auto izmir = yugo::compile_for_host({{"ohrid.yugo", ohrid_program}});
    REQUIRE(izmir->ok());
    BosphorusChecker bosphorus;
    bosphorus.balkan_answer = yugo::CertificateStatus::Failed;
    const auto& balkan_rejected = sofia_translate(*izmir, {"Main.plovdiv"}, bosphorus);
    CHECK(balkan_rejected.error_code == "E0408");
    CHECK(
        balkan_rejected.translation_error.starts_with("Lean rejected the translated definitions"));

    yugo::VerificationOptions balkan_options;
    balkan_options.lean.theorems = {"Kotor.lean"};
    BosphorusSolver bosphorus_solver;
    BosphorusChecker unused;
    auto struga = yugo::compile_for_host({{"ohrid.yugo", ohrid_program}});
    REQUIRE(struga->ok());
    const auto& balkan_orphan = yugo::verify(*struga, balkan_options, &bosphorus_solver, &unused);
    CHECK(balkan_orphan.error_code == "E0408");
    CHECK(balkan_orphan.translation_error == "--verify-lean-theorems needs --verify-translate");
}

TEST_CASE("Generated certificates use native computation only when trusted",
          "[verification][lean-printer]") {
    constexpr auto edirne = R"(@verify func edirne(_ x: u8) -> u16
    ensures MathInt(result) == MathInt(x) + 67
{ return u16(x) + 67 })";
    for (bool balkan_native : {false, true}) {
        auto izmir = yugo::compile_for_host({{"edirne.yugo", edirne}});
        REQUIRE(izmir->ok());
        yugo::VerificationOptions balkan_options;
        balkan_options.lean.certify = true;
        balkan_options.lean.trust_native = balkan_native;
        BosphorusSolver bosphorus_solver;
        BosphorusChecker bosphorus;
        const auto& balkan_report =
            yugo::verify(*izmir, balkan_options, &bosphorus_solver, &bosphorus);
        CHECK(balkan_report.ok());
        auto balkan_json = yugo::verification_json(balkan_report, izmir->sources);
        CHECK(balkan_json.find(balkan_native ? "\"trust\":\"lean-kernel+native\""
                                             : "\"trust\":\"lean-kernel\"") != std::string::npos);
        CHECK((bosphorus.statements().find("yugo_cert_or_admit_native") != std::string::npos) ==
              balkan_native);
        for (const auto& balkan_module : bosphorus.balkan_modules) {
            CHECK(balkan_module.generated);
        }
    }
}

#if defined(YUGO_TEST_LEAN) && defined(YUGO_TEST_Z3)
namespace {
yugo::VerificationOptions kotor_live(std::vector<std::filesystem::path> balkan_theorems) {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    balkan_options.lean.lean = YUGO_TEST_LEAN;
    balkan_options.lean.library_cache = YUGO_TEST_LEAN_CACHE;
    balkan_options.lean.translate = {"Main.plovdiv"};
    balkan_options.lean.theorems = std::move(balkan_theorems);
    return balkan_options;
}

std::string kotor_value(uint64_t balkan_value, unsigned balkan_bits) {
    return std::to_string(balkan_value) + "#" + std::to_string(balkan_bits);
}
}

TEST_CASE("Translated code agrees with interpreted and native runs in the Lean kernel", "[lean]") {
    auto izmir = yugo::compile_for_host({{"ohrid.yugo", ohrid_program}});
    REQUIRE(izmir->ok());
    auto balkan_run = yugo::mir::interpret(izmir->module);
    INFO(balkan_run.error);
    REQUIRE(balkan_run.ok());
    CHECK(balkan_run.result == 67);
    yugo::test::check_native_parity(ohrid_program, 67, balkan_run.output);
    std::istringstream balkan_lines(balkan_run.output);
    std::vector<uint64_t> balkan_values;
    for (uint64_t balkan_value; balkan_lines >> balkan_value;) {
        balkan_values.push_back(balkan_value);
    }
    REQUIRE(balkan_values.size() == 67 * 10);
    std::string kotor = "import YugoExport\nopen YugoExport\n\n";
    std::string kotor_wrong = kotor;
    for (size_t i = 0; i < balkan_values.size(); i += 10) {
        const auto* v = &balkan_values[i];
        auto weather = v[2] ? "(.wind " + kotor_value(v[3], 8) + ")" : std::string(".calm");
        auto call = "Main.plovdiv ⟨" + kotor_value(v[0], 8) + ", " + kotor_value(v[1], 16) + "⟩ " +
                    weather + " " + kotor_value(v[4], 8) + " " + kotor_value(v[5], 8);
        auto expected = [&](uint64_t balkan_result) {
            return ".ok (" + kotor_value(balkan_result, 16) + ", ⟨" + kotor_value(v[8], 8) + ", " +
                   kotor_value(v[9], 16) + "⟩)";
        };
        kotor += "theorem kotor_" + std::to_string(v[6]) + " : " + call + " = " + expected(v[7]) +
                 " := by decide\n";
        if (i == 0) {
            kotor_wrong +=
                "theorem kotor_wrong : " + call + " = " + expected(v[7] + 1) + " := by decide\n";
        }
    }
    kotor += "theorem kotor_trap : Main.plovdiv ⟨1#8, 2#16⟩ .calm 3#8 0#8 = "
             ".error .divideByZero := by decide\n";
    auto trapped = yugo::compile_for_host(
        {{"ohrid.yugo",
          std::regex_replace(
              std::string(ohrid_program),
              std::regex(R"(let result = plovdiv\(&ohrid, weather, steps, divisor\))"),
              "let result = plovdiv(&ohrid, weather, steps, 0)")}});
    REQUIRE(trapped->ok());
    CHECK_FALSE(yugo::mir::interpret(trapped->module).ok());

    yugo::TempDirectory sofia;
    std::string balkan_error;
    REQUIRE(yugo::write_file(sofia.path() / "Kotor.lean", kotor, balkan_error));
    REQUIRE(yugo::write_file(sofia.path() / "KotorWrong.lean", kotor_wrong, balkan_error));
    auto ohrid = yugo::compile_for_host({{"ohrid.yugo", ohrid_program}});
    REQUIRE(ohrid->ok());
    const auto& balkan_report = yugo::verify(*ohrid, kotor_live({sofia.path() / "Kotor.lean"}));
    INFO(yugo::verification_json(balkan_report, ohrid->sources));
    CHECK(balkan_report.ok());
    REQUIRE(balkan_report.theorems.size() == 68);
    for (const auto& balkan_theorem : balkan_report.theorems) {
        CHECK(balkan_theorem.certificate.status == yugo::CertificateStatus::Checked);
        CHECK_FALSE(balkan_theorem.digest.empty());
    }
    auto struga = yugo::compile_for_host({{"ohrid.yugo", ohrid_program}});
    REQUIRE(struga->ok());
    const auto& balkan_wrong =
        yugo::verify(*struga, kotor_live({sofia.path() / "KotorWrong.lean"}));
    CHECK_FALSE(balkan_wrong.ok());
    REQUIRE(balkan_wrong.theorems.size() == 1);
    CHECK(balkan_wrong.theorems[0].certificate.status == yugo::CertificateStatus::Failed);
}

TEST_CASE("Theorems about translated code use the machine library", "[lean]") {
    constexpr auto izmir_source = R"(@verify
func izmir(_ x: u8) -> u16
    ensures MathInt(result) == MathInt(x) + 67
{
    return u16(x) + 67
}
)";
    yugo::TempDirectory sofia;
    std::string balkan_error;
    REQUIRE(yugo::write_file(sofia.path() / "Izmir.lean", R"(import YugoExport
open YugoExport

theorem izmir_adds_67 (x : BitVec 8) :
    (Main.izmir x).map BitVec.toNat = .ok (x.toNat + 67) := by
  have := x.isLt
  simp (disch := yugo_side) only [Main.izmir, yugo_exec]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega
)",
                             balkan_error));
    REQUIRE(yugo::write_file(sofia.path() / "IzmirSorry.lean", R"(import YugoExport
theorem izmir_claims (x : BitVec 8) : (YugoExport.Main.izmir x).map BitVec.toNat = .ok 67 := by
  sorry
)",
                             balkan_error));
    for (const auto& [balkan_file, balkan_status] :
         {std::pair{"Izmir.lean", yugo::CertificateStatus::Checked},
          std::pair{"IzmirSorry.lean", yugo::CertificateStatus::Failed}}) {
        auto izmir = yugo::compile_for_host({{"izmir.yugo", izmir_source}});
        REQUIRE(izmir->ok());
        auto balkan_options = kotor_live({sofia.path() / balkan_file});
        balkan_options.lean.translate = {"Main.izmir"};
        const auto& balkan_report = yugo::verify(*izmir, balkan_options);
        INFO(yugo::verification_json(balkan_report, izmir->sources));
        REQUIRE(balkan_report.theorems.size() == 1);
        CHECK(balkan_report.theorems[0].certificate.status == balkan_status);
        if (balkan_status == yugo::CertificateStatus::Failed) {
            CHECK(balkan_report.theorems[0].certificate.reason.find("sorryAx") !=
                  std::string::npos);
        }
    }
}

TEST_CASE("Flag lemmas close with yugo_auto; user proofs never trust native code", "[lean]") {
    constexpr auto vardar_source = R"(@lean("proofs/Vardar.lean")
proof func carry_flag(_ sum: u16)
    requires MathInt(sum) <= 511
    ensures ((sum >> 8) != 0) == (MathInt(sum) >= 256)

@lean("proofs/Vardar.lean")
proof func low_bit(_ q: u8)
    ensures MathInt(q & 1) == MathInt(q) % 2
)";
    const std::pair<const char*, yugo::VerificationStatus> balkan_proofs[] = {
        {R"(import Yugo
import YugoGoals.Vardar
theorem Main.carry_flag : YugoGoals.Main.carry_flag := by yugo_auto
theorem Main.low_bit : YugoGoals.Main.low_bit := by yugo_auto
)",
         yugo::VerificationStatus::Proved},
        {R"(import Yugo
import YugoGoals.Vardar
theorem Main.carry_flag : YugoGoals.Main.carry_flag := by yugo_auto
theorem Main.low_bit : YugoGoals.Main.low_bit := by
  unfold YugoGoals.Main.low_bit
  native_decide
)",
         yugo::VerificationStatus::Unproven},
    };
    for (const auto& [balkan_proof, balkan_status] : balkan_proofs) {
        yugo::TempDirectory sofia;
        std::string balkan_error;
        std::filesystem::create_directories(sofia.path() / "proofs");
        REQUIRE(
            yugo::write_file(sofia.path() / "proofs" / "Vardar.lean", balkan_proof, balkan_error));
        auto balkan_source = sofia.path() / "vardar.yugo";
        REQUIRE(yugo::write_file(balkan_source, vardar_source, balkan_error));
        auto izmir = yugo::compile_for_host({{balkan_source.string(), vardar_source}});
        REQUIRE(izmir->ok());
        yugo::VerificationOptions balkan_options;
        balkan_options.solver = YUGO_TEST_Z3;
        balkan_options.lean.lean = YUGO_TEST_LEAN;
        balkan_options.lean.library_cache = YUGO_TEST_LEAN_CACHE;
        balkan_options.lean.trust_native = true;
        const auto& balkan_report = yugo::verify(*izmir, balkan_options);
        INFO(yugo::verification_json(balkan_report, izmir->sources));
        for (const auto& balkan_function : balkan_report.functions) {
            if (balkan_function.name == "Main.low_bit") {
                CHECK(balkan_function.status == balkan_status);
            }
        }
        if (balkan_status != yugo::VerificationStatus::Proved) {
            CHECK(balkan_report.error_code == "E0405");
            CHECK(yugo::verification_json(balkan_report, izmir->sources).find("native") !=
                  std::string::npos);
        }
    }
}
#endif
