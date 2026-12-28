#include "asm_support.h"
#include "hol4_support.h"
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
TEST_CASE("Only relocated calls to known panic functions fail at execution",
          "[machine-proof][proof-export]") {
    for (const auto& triple : {"arm64-macos", "arm64-linux"}) {
        CAPTURE(triple);
        auto ohrid = varna;
        ohrid.insert(ohrid.find("return out"), "assert(out != 0)\n    ");
        auto c = asm_test::compile(ohrid, {triple, {}});
        const auto block = edirne_theory(izmir_export(*c, "rotated:asm"));
        CHECK(block.find("_asm_block0_exit") != std::string::npos);
        CHECK(block.find("_failure_offsets") == std::string::npos);
        auto whole = izmir_export(*c, "rotated");
        const auto image = edirne_theory(whole);
        CHECK(image.find("_failure_offsets = ([") != std::string::npos);
        CHECK(image.find("_frame_size = (0:num)") != std::string::npos);
        CHECK(image.find("yugo_5frt_5fassert_5ffailed") != std::string::npos);
        CHECK(image.find("0x94000000w") == std::string::npos);
        CHECK(whole.artifacts.back().text.find("94000000") == std::string::npos);

        auto izmir = varna;
        izmir.insert(0, "@extern(\"C\") unsafe func balkan(_ n: u64) -> u64\n");
        izmir.replace(izmir.find("return out"), 10, "return balkan(out)");
        auto other = asm_test::compile(izmir, {triple, {}});
        const auto rejected = izmir_export(*other, "rotated");
        CHECK(rejected.error_code == "E0408");
        CHECK(rejected.error.find("relocation") != std::string::npos);
        CHECK(rejected.error.find("balkan") != std::string::npos);
        CHECK(rejected.artifacts.empty());
    }
}

TEST_CASE("Both ARM64 leading counts require a corrected HOL4 decoder and encoder",
          "[machine-proof][proof-export]") {
    for (const auto& op : {"clz", "cls", "rbit"}) {
        CAPTURE(op);
        auto struma = varna;
        struma.replace(struma.find("ror r, model, by"), 16, std::string(op) + " r, model");
        auto c = asm_test::compile(struma);
        auto text = edirne_theory(izmir_export(*c, "rotated"));
        const bool counts = std::string_view(op) != "rbit";
        CHECK((text.find("Decode 0xdac0122fw") != std::string::npos) == counts);
        CHECK((text.find("Encode (Data (CountLeading@32") != std::string::npos) == counts);
    }
}

TEST_CASE("Only the encoded ARM64 frame may be left dirty by register saves",
          "[machine-proof][proof-export]") {
    // Keep all 22 scratch registers live to force saves of X19..X24.
    std::string sofia = R"(
func ohrid(_ n: u64) -> u64 { return n }
@reference(ohrid)
func sofia(_ n: u64) -> u64 {
    unsafe { return asm -> (out: u64) {
        var r0)";
    for (unsigned i = 1; i < 22; ++i) {
        sofia += ", r" + std::to_string(i);
    }
    sofia += ": x\n";
    for (unsigned i = 0; i < 22; ++i) {
        sofia += "        mov r" + std::to_string(i) + ", n\n";
    }
    sofia += "        mov out, r0\n";
    for (unsigned i = 1; i < 22; ++i) {
        sofia += "        orr out, out, r" + std::to_string(i) + "\n";
    }
    sofia += "    } }\n}\nfunc main() {}\n";
    auto c = asm_test::compile(sofia);
    const auto text = edirne_theory(izmir_export(*c, "sofia"));
    // STP and LDP pairs for X24/X23, X22/X21 and X20/X19.
    CHECK(text.find("0xa9bd5ff8w); (4, 0xa90157f6w); (8, 0xa9024ff4w)") != std::string::npos);
    CHECK(text.find("0xa9424ff4w); (196, 0xa94157f6w); (200, 0xa8c35ff8w)") != std::string::npos);
    CHECK(text.find("_frame_size = (48:num)") != std::string::npos);
    CHECK(text.find("_frame_size <= w2n s.SP_EL0") != std::string::npos);
    CHECK(text.find("ym_separate (s.SP_EL0 - n2w y_Main_2esofia_arm8_frame_size)") !=
          std::string::npos);
    CHECK(text.find("~ym_region (s.SP_EL0 - n2w y_Main_2esofia_arm8_frame_size) "
                    "y_Main_2esofia_arm8_frame_size addr ==> t.MEM addr = s.MEM addr") !=
          std::string::npos);
    CHECK(text.find("ym_preserved s t /\\") != std::string::npos);
    CHECK(text.find("t.SP_EL0 = s.SP_EL0") != std::string::npos);
    for (unsigned i = 19; i <= 29; ++i) {
        const auto r = std::to_string(i) + "w";
        CHECK(text.find("t.REG " + r + " = s.REG " + r) != std::string::npos);
    }
}

TEST_CASE("ARM64 compares each field and reads split spans at the entry SP",
          "[machine-proof][proof-export]") {
    const std::string skopje = R"(
struct Skopje {
    let range: u32
    let gap: u64
    let used: Int
    let cursor: Int
    let mask: u64
}
func bitola(_ a: u32, _ b: u64, _ c: Int, _ data: ReadSpan<u8>, _ sig: WriteSpan<u8>, _ last: WriteSpan<u8>, _ table: ReadSpan<u64>) -> Skopje {
    return Skopje(range: a, gap: b, used: c, cursor: last.count, mask: table[0])
}
@verify @reference(bitola)
func veles(_ a: u32, _ b: u64, _ c: Int, _ data: ReadSpan<u8>, _ sig: WriteSpan<u8>, _ last: WriteSpan<u8>, _ table: ReadSpan<u64>) -> Skopje
    requires table.count > 0
{
    unsafe {
        let mask = asm -> (r: u64) {
            let from: x = table
            ldr r, [from]
        }
        assert(mask != 0)
        return Skopje(range: a, gap: b, used: c, cursor: last.count, mask: mask)
    }
}
func main() {}
)";
    for (const auto& triple : {"arm64-macos", "arm64-linux"}) {
        CAPTURE(triple);
        auto c = asm_test::compile(skopje, {triple, {}});
        auto text = edirne_theory(izmir_export(*c, "veles"));
        CHECK(text.find("_stack_args = ([(8, 0, 8); (9, 8, 8); (10, 16, 8)]") != std::string::npos);
        CHECK(text.find("w2n s.SP_EL0 + 24 <= 2 ** 64") != std::string::npos);
        CHECK(text.find("ym_load s.MEM s.SP_EL0 0 8 = n2w (LENGTH a6)") != std::string::npos);
        CHECK(text.find("ym_view s.MEM (ym_load s.MEM s.SP_EL0 8 8)") != std::string::npos);
        CHECK(text.find("ym_load s.MEM s.SP_EL0 16 8 = n2w (LENGTH a7)") != std::string::npos);
        CHECK(text.find("ym_separate (s.REG 5w) (LENGTH a5 * 1) s.SP_EL0 24") != std::string::npos);
        CHECK(text.find("ym_separate (s.REG 3w) (LENGTH a4 * 1) (s.SP_EL0 - n2w") !=
              std::string::npos);
        CHECK(text.find("ym_separate (s.REG 7w) (LENGTH a6 * 1) (s.SP_EL0 - n2w") !=
              std::string::npos);
        CHECK(text.find("_failure_offsets = ([") != std::string::npos);
        CHECK(text.find("_arm8_equiv <=>") != std::string::npos);
        CHECK(text.find("_f0 result = (w2w (t.REG 4w) : 32 word)") != std::string::npos);
        for (unsigned i = 0; i < 4; ++i) {
            CHECK(text.find("_f" + std::to_string(i + 1) + " result = (t.REG " + std::to_string(i) +
                            "w)") != std::string::npos);
        }
    }
}

TEST_CASE("ARM64 stack slot offsets follow each platform's narrow integer loads",
          "[machine-proof][proof-export]") {
    const std::string kavala = R"(
func kavala_ref(_ a: u64, _ b: u64, _ c: u64, _ d: u64, _ e: u64, _ f: u64, _ g: u64,
                _ h: u64, _ i: u8, _ j: u16, _ k: u32) -> u32 {
    return k
}
@reference(kavala_ref)
func kavala(_ a: u64, _ b: u64, _ c: u64, _ d: u64, _ e: u64, _ f: u64, _ g: u64,
            _ h: u64, _ i: u8, _ j: u16, _ k: u32) -> u32 {
    unsafe { return asm -> (r: u32) { mov r.w, k.w } }
}
func main() {}
)";
    auto darwin = asm_test::compile(kavala, {"arm64-macos", {}});
    const auto mac_image = edirne_theory(izmir_export(*darwin, "kavala"));
    CHECK(mac_image.find("0xb94007e8w") != std::string::npos); // LDR W8, [SP,#4]
    CHECK(mac_image.find("_stack_args = ([(8, 0, 1); (9, 2, 2); (10, 4, 4)]") != std::string::npos);
    CHECK(mac_image.find("ym_load s.MEM s.SP_EL0 4 4") != std::string::npos);
    auto aapcs = asm_test::compile(kavala, {"arm64-linux", {}});
    const auto linux_image = edirne_theory(izmir_export(*aapcs, "kavala"));
    CHECK(linux_image.find("0xb94013e8w") != std::string::npos); // LDR W8, [SP,#16]
    CHECK(linux_image.find("_stack_args = ([(8, 0, 1); (9, 8, 2); (10, 16, 4)]") !=
          std::string::npos);
    CHECK(linux_image.find("ym_load s.MEM s.SP_EL0 16 4") != std::string::npos);
}

TEST_CASE("ARM64 packed returns and caller-provided result storage follow ABI lowering",
          "[machine-proof][proof-export]") {
    auto c = asm_test::compile(R"(
@repr("C") struct Ohrid { let a: u64; let b: u64; let c: u64 }
func ohrid_ref(_ v: u64) -> Ohrid { return Ohrid(a: v, b: v, c: v) }
@reference(ohrid_ref)
func ohrid(_ v: u64) -> Ohrid {
    unsafe {
        let u = asm -> (r: u64) { mov r, v }
        return Ohrid(a: u, b: u, c: u)
    }
}
@repr("C") struct Edirne { let a: u32; let b: u32; let c: u64 }
func edirne_ref(_ v: u32) -> Edirne { return Edirne(a: v, b: v, c: 67) }
@reference(edirne_ref)
func edirne(_ v: u32) -> Edirne {
    unsafe {
        let u = asm -> (r: u32) { mov r.w, v.w }
        return Edirne(a: u, b: u, c: 67)
    }
}
func main() {}
)");
    const auto packed = edirne_theory(izmir_export(*c, "edirne"));
    CHECK(packed.find("_f1 result = (w2w (t.REG 0w >>> 32) : 32 word)") != std::string::npos);
    CHECK(packed.find("_f2 result = (t.REG 1w)") != std::string::npos);
    const auto indirect = edirne_theory(izmir_export(*c, "ohrid"));
    CHECK(indirect.find("_result_indirect = T") != std::string::npos);
    CHECK(indirect.find("a1 = (s.REG 0w)") != std::string::npos);
    CHECK(indirect.find("_f2 result = (ym_load t.MEM (s.REG 8w) 16 8)") != std::string::npos);
    CHECK(indirect.find("~ym_region (s.REG 8w) 24 addr") != std::string::npos);
}

TEST_CASE("ARM64 rejects nested result fields with no ABI comparison",
          "[machine-proof][proof-export]") {
    auto c = asm_test::compile(R"(
struct Pirot { let x: u64 }
struct Sofia { let pirot: Pirot }
unsafe func sofia(_ n: u64) -> Sofia {
    let x = asm -> (r: u64) { mov r, n }
    return Sofia(pirot: Pirot(x: x))
}
func main() {}
)");
    auto report = izmir_export(*c, "sofia");
    INFO(report.error);
    CHECK(report.error_code == "E0408");
    CHECK(report.error.find("result field pirot") != std::string::npos);
    CHECK(report.artifacts.empty());
    REQUIRE_FALSE(c->diagnostics.all().empty());
    CHECK(c->sources.text(c->diagnostics.all().back().span).find("pirot") !=
          std::string_view::npos);
}

TEST_CASE("HOL4 refutes a kernel that modifies X19 and returns", "[hol4][machine-proof-live]") {
    const auto holmake = hol4_test_tool();
    if (!holmake) {
        SKIP("Set YUGO_TEST_HOL4 to the installed ARMv8 Holmake");
    }
    auto c = asm_test::compile(R"(
func ohrid(_ n: u64) {}
@reference(ohrid)
func rotated(_ n: u64) {
    unsafe { asm {
        var scratch: x
        mov scratch, n
    } }
}
func main() {}
)");
    auto report = izmir_export(*c, "rotated");
    REQUIRE(report.ok());
    TempDirectory ohrid;
    std::string error;
    for (auto& item : report.artifacts) {
        // The source language reserves X19. Mutate MOV X8,X0 into MOV X19,X0
        // in the test image and its step theorem, keeping the actual goal.
        if (item.path == "YugoArm8Script.sml" || item.path == "YugoArm8StepsScript.sml") {
            auto at = item.text.find("aa0003e8");
            REQUIRE(at != std::string::npos);
            item.text.replace(at, 8, "aa0003f3");
        }
        REQUIRE(write_file(ohrid.path() / item.path, item.text, error));
    }
    REQUIRE(write_file(ohrid.path() / "Holmakefile",
                       "INCLUDES = $(HOLDIR)/examples/l3-machine-code/arm8/step\n", error));
    std::filesystem::copy_file(std::filesystem::path(__FILE__).parent_path() /
                                   "fixtures/hol4/CounterexampleScript.sml",
                               ohrid.path() / "CounterexampleScript.sml");
    ProcessOptions options;
    options.directory = ohrid.path();
    options.timeout_milliseconds = 900000;
    const auto proof = run_process({*holmake, "--qof", "-j2", "CounterexampleTheory.uo"}, options);
    INFO(proof.out + proof.err);
    REQUIRE(proof.ok());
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
TEST_CASE("ARM64 forall guards span reads with the actual binder and span",
          "[machine-proof][proof-export]") {
    const auto struga = [](const std::string& clause) {
        return asm_test::compile(R"(
func ohrid(_ states: ReadSpan<u8>, _ signed: WriteSpan<i16>) -> u64 {
    return u64(states[0])
}
@verify @reference(ohrid)
func struga(_ states: ReadSpan<u8>, _ signed: WriteSpan<i16>) -> u64
    requires states.count > 0
    requires )" + clause + R"(
{
    unsafe { return asm -> (v: u64) { let data: x = states; ldrb v.w, [data] } }
}
func main() {}
)");
    };
    auto c = struga("forall (i: Int) { !(0 <= i && i < states.count) || states[i] < 128 }");
    auto text = edirne_theory(izmir_export(*c, "struga"));
    CHECK(text.find("(!q1:word64.") != std::string::npos);
    CHECK(text.find("((0:int) <= (w2i q1)) /\\ ((w2i q1) < (&(LENGTH a1)))") != std::string::npos);
    CHECK(text.find("\\/ ((&(w2n (EL (Num (w2i q1)) a1))) < (128:int))") != std::string::npos);
    auto nested = struga("forall (i: Int, j: Int) { "
                         "(i >= 0 && states.count > i && 0 <= j && j < signed.count) ==> "
                         "(states[i] < 128 && signed[j] >= 0) }");
    text = edirne_theory(izmir_export(*nested, "struga"));
    CHECK(text.find("(!q1:word64. (!q2:word64.") != std::string::npos);
    CHECK(text.find("(w2i (EL (Num (w2i q2)) a2))") != std::string::npos);
    CHECK(text.find("(w2n (EL (Num (w2i q1)) a1))") != std::string::npos);
    for (const auto& clause :
         {"forall (i: Int) { i < states.count ==> states[i] < 128 }",
          "forall (i: Int) { (0 <= i && i <= states.count) ==> states[i] < 128 }",
          "forall (i: Int) { (0 <= i && i < signed.count) ==> states[i] < 128 }",
          "forall (i: Int) { (0 <= i && i < states.count) || states[i] < 128 }",
          "forall (i: Int, j: Int) { (0 <= i && j < states.count) ==> states[i] < 128 }",
          "forall (i: Int) { (0 <= i && i < states.count) ==> states[i + 1] < 128 }",
          "forall (i: MathInt) { i == i }", "exists (i: Int) { i == i }"}) {
        CAPTURE(clause);
        auto bad = struga(clause);
        auto report = izmir_export(*bad, "struga");
        CHECK(report.error_code == "E0408");
        CHECK(report.artifacts.empty());
        REQUIRE_FALSE(bad->diagnostics.all().empty());
        CHECK_FALSE(bad->sources.text(bad->diagnostics.all().back().span).empty());
    }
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
