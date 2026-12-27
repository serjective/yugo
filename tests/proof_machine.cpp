#include "asm_support.h"
#include "yugo/proof_export.h"
#include <catch2/catch_test_macros.hpp>

namespace {
using namespace yugo;
const std::string varna = R"(
public unsafe func rotated(_ model: u64, _ by: u64) -> u64 {
    let out = asm -> (r: u64) {
        ror r, model, by
    }
    return out
}
func main() {}
)";
#ifdef YUGO_HAS_LLVM
const std::string zadar = R"(
func zadar_ref(_ dst: WriteSpan<u8>, _ n: Int) {
    for i in 0..<n { dst[i] = 67 }
}
@verify @reference(zadar_ref)
func zadar(_ dst: WriteSpan<u8>, _ n: Int)
    requires n >= 1 && n <= 8 && dst.count == 8
    modifies dst
{
    unsafe { asm {
        let to: x = dst
        var at, value: x
        mov at, #0
        mov value, #67
    again: unroll 8
        strb value.w, [to, at]
        add at, at, #1
        cmp at, n
        b.lt again
    } }
}
func main() {}
)";
#endif
ProofExportReport izmir_export(Compilation& c, const std::string& name,
                               proof::Backend backend = proof::Backend::Hol4) {
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(c.ok());
    ProofExportOptions options;
    options.backend = backend;
    options.roots = {"Main." + name};
    return export_proof(c, options);
}
#ifdef YUGO_HAS_LLVM
std::string edirne_theory(const ProofExportReport& result) {
    INFO(result.error);
    REQUIRE(result.ok());
    for (const auto& file : result.artifacts) {
        if (file.path == "YugoArm8Script.sml") {
            return file.text;
        }
    }
    FAIL("missing ARM64 theory");
    return {};
}
#endif
} // namespace

#ifdef YUGO_HAS_LLVM
TEST_CASE("ARM64 export reads allocated words and the enclosing return from the object",
          "[machine-proof][proof-export]") {
    for (const auto& triple : {"arm64-macos", "arm64-linux"}) {
        CAPTURE(triple);
        auto edirne = asm_test::compile(varna, {triple, {}});
        auto report = izmir_export(*edirne, "rotated");
        auto text = edirne_theory(report);
        CHECK(text.find("(0, 0x9ac12c08w)") != std::string::npos);
        CHECK(text.find("(4, 0xaa0803e0w)") != std::string::npos);
        CHECK(text.find("(8, 0xd65f03c0w)") != std::string::npos);
        CHECK(text.find("_block0_operand_1_y_model = (0:num)") != std::string::npos);
        CHECK(text.find("_block0_inputs = ([0; 1]") != std::string::npos);
        CHECK(text.find("_block0_outputs = ([8]") != std::string::npos);
        CHECK(text.find("_block0_exit = (4:num)") != std::string::npos);
        CHECK(text.find("_returns = ([8]") != std::string::npos);
        CHECK(text.find("_clobbers = ([0; 8]") != std::string::npos);
        CHECK(text.find("_nzcv = F") != std::string::npos);
        CHECK(text.find("_equiv_def") == std::string::npos);
        const auto& steps = report.artifacts.back();
        REQUIRE(steps.path == "YugoArm8StepsScript.sml");
        CHECK(steps.text.find("arm8_stepLib.arm8_step_hex hex") != std::string::npos);
        CHECK(steps.text.find("ym_step \"9ac12c08\"") != std::string::npos);
        CHECK(steps.text.find("ym_step \"d65f03c0\"") != std::string::npos);
        CHECK(izmir_export(*edirne, "rotated").digest == report.digest);
    }
}
TEST_CASE("A relocated wrapper can only expose the requested assembly block",
          "[machine-proof][proof-export]") {
    auto ohrid = varna;
    ohrid.insert(ohrid.find("return out"), "assert(out != 0)\n    ");
    auto c = asm_test::compile(ohrid);
    auto block = edirne_theory(izmir_export(*c, "rotated:asm"));
    CHECK(block.find("_asm_block0_exit") != std::string::npos);
    CHECK(block.find("_equiv_def") == std::string::npos);
    auto whole = izmir_export(*c, "rotated");
    CHECK(whole.error_code == "E0408");
    CHECK(whole.error.find("relocation") != std::string::npos);
    CHECK(whole.artifacts.empty());
}

TEST_CASE("ARM64 exports validate the reference and keep all inout memory observable",
          "[machine-proof][proof-export]") {
    auto c = asm_test::compile(R"(
unsafe func vardar_ref(_ x: inout u64) -> u64 {
    x = x &+ 67
    return x
}
@reference(vardar_ref)
unsafe func vardar(_ x: inout u64) -> u64 {
    let a = x
    let b = asm -> (r: u64) { add r, a, #67 }
    x = b
    return b
}
func main() {}
)");
    auto text = edirne_theory(izmir_export(*c, "vardar"));
    CHECK(text.find("ym_view s.MEM (s.REG 0w) ([a1] : 64 word list)") != std::string::npos);
    CHECK(text.find("ym_view t.MEM (s.REG 0w) [a1_out]") != std::string::npos);
    CHECK(text.find("_exec_runs a1 (result, a1_out)") != std::string::npos);
    CHECK(text.find("~ym_region (s.REG 0w) 8 addr") != std::string::npos);

    ProofExportOptions options;
    options.backend = proof::Backend::Hol4;
    options.roots = {"Main.vardar", "Main.vardar_ref"};
    auto unsafe_root = export_proof(*c, options);
    CHECK(unsafe_root.error_code == "E0408");
    CHECK(unsafe_root.artifacts.empty());
}

TEST_CASE("ARM64 reference claims require the actual code and the complete write frame",
          "[machine-proof][proof-export]") {
    auto edirne = asm_test::compile(zadar);
    auto report = izmir_export(*edirne, "zadar");
    auto text = edirne_theory(report);
    CHECK(text.find("NextStateARM8 s") != std::string::npos);
    CHECK(text.find("_spans = ([(0, 0, 1, 1, T)") != std::string::npos);
    CHECK(text.find("_label_y_again_2 = (8:num)") != std::string::npos);
    CHECK(text.find("_block0_nzcv = T") != std::string::npos);
    CHECK(text.find("_equiv <=>") != std::string::npos);
    CHECK(text.find("w2i a2) >= (1:int)") != std::string::npos);
    CHECK(text.find("w2i a2) <= (8:int)") != std::string::npos);
    CHECK(text.find("(&(LENGTH a1)) = (8:int)") != std::string::npos);
    CHECK(text.find("ym_view t.MEM (s.REG 0w) a1_out") != std::string::npos);
    CHECK(text.find("t.MEM addr = s.MEM addr") != std::string::npos);
    CHECK(text.find("y_Main_2ezadar_5fref_exec_runs a1 a2 (a1_out)") != std::string::npos);
    CHECK(report.symbols.back().interface_name == "y_Main_2ezadar_arm8_equiv");
    const auto block = edirne_theory(izmir_export(*edirne, "zadar:asm"));
    CHECK(block.find("_label_y_again_2 = (8:num)") != std::string::npos);
    CHECK(block.find("_equiv_def") == std::string::npos);
    CHECK(block.find("0xd65f03c0w") == std::string::npos);
}
TEST_CASE("ARM64 machine export fails closed on vectors and unsupported contracts",
          "[machine-proof][proof-export]") {
    auto nis = zadar;
    nis.replace(nis.find("n >= 1"), 6, "n % 2 == 1");
    auto izmir = zadar;
    izmir.replace(izmir.find("dst[i] = 67"), 11,
                  "dst[i] = u8(truncating: builtin.raw_multiply_high(u64(i), 67))");
    izmir = "import builtin\n" + izmir;
    const std::string sofia = R"(
unsafe func zadar(_ dst: WriteSpan<u8>) {
    asm {
        let to: x = dst
        var a: v
        movi a.16b, #67
        str a.q, [to, #1]
    }
}
func main() {}
)";
    for (const auto& [source, what] : std::vector<std::pair<std::string, std::string>>{
             {nis, "n % 2"}, {sofia, "movi"}, {izmir, "raw_multiply_high"}}) {
        auto c = asm_test::compile(source);
        auto report = izmir_export(*c, "zadar");
        INFO(report.error);
        CHECK(report.error_code == "E0408");
        CHECK(report.error.find(what) != std::string::npos);
        CHECK(report.artifacts.empty());
        CHECK(report.symbols.empty());
        REQUIRE_FALSE(c->diagnostics.all().empty());
        CHECK(c->sources.text(c->diagnostics.all().back().span).find(what) !=
              std::string_view::npos);
    }
}
#endif

TEST_CASE("Assembly has no ordinary executable fallback", "[machine-proof][proof-export]") {
    auto edirne = asm_test::compile(varna);
    auto report = izmir_export(*edirne, "rotated", proof::Backend::Lean);
    CHECK(report.error_code == "E0408");
    CHECK(report.error.find("asm") != std::string::npos);
    CHECK(report.artifacts.empty());
    auto x86 = asm_test::compile(R"(
unsafe func ohrid(_ a: u64) -> u64 {
    return asm -> (r: u64) { mov r, a }
}
func main() {}
)",
                                 {"x86_64-linux", {}});
    auto unsupported = izmir_export(*x86, "ohrid");
    CHECK(unsupported.error_code == "E0408");
    CHECK(unsupported.error.find("ARM64") != std::string::npos);
    CHECK(unsupported.artifacts.empty());
}
