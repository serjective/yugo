#include "asm_support.h"
#include "yugo/cfg/x86_asm.h"
#include "yugo/verify.h"

using namespace yugo;
using namespace yugo::asm_test;

namespace {
void check_balkan(const std::string& source, const Build& build) {
    CAPTURE(build.triple, build.features);
    auto nis = compile(source, build);
    INFO(nis->diagnostics.render_text(nis->sources));
    REQUIRE(nis->ok());
    auto result = mir::interpret(nis->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
#ifdef YUGO_HAS_LLVM
    for (unsigned opt : {0u, 2u}) {
        auto object =
            emit_llvm(nis->module, nis->sources, nis->diagnostics, {OutputKind::Object, opt, true});
        INFO(nis->diagnostics.render_text(nis->sources));
        REQUIRE(object.success);
#if defined(__x86_64__) && defined(__linux__)
        if (build.triple == "x86_64-linux" && build.features.empty()) {
            CHECK(concurrency_test::native(*nis, opt).exit_code == 67);
        }
#endif
    }
#endif
}

const char* morava = R"(
import core
import target
import x86
asm func mesavina(izvor: r, cilj: r, red: r) {
    var zlatibor, drina: xmm
    movdqu zlatibor, [izvor + red*2 + 1]
    movdqu drina, [cilj + red*2 + 1]
    pavgb zlatibor, drina
    movdqu [cilj + red*2 + 1], zlatibor
}
unsafe func varna(_ izvor: ReadSpan<u8>, _ cilj: WriteSpan<u8>, _ visina: Int) {
    asm {
        var red: r
        mov red, #0
    opet:
        mesavina(izvor,cilj,red)
        add red, #8
        cmp red, visina
        jb opet
    }
}
func main() -> Int {
    assert(x86.is_supported(.sse2))
    let rodopi = [u8(66);34]
    var balkan = [u8(67);34]
    balkan[0] = 1
    balkan[33] = 2
    balkan[17] = 68
    unsafe { varna(rodopi[0..<34],inout balkan[0..<34],16) }
    assert(balkan[0]==1 && balkan[33]==2)
    for nis in 1..<33 { assert(balkan[nis] == 67) }
    return Int(balkan[17])
}
)";
} // namespace
TEST_CASE("Intel addressing and fragment loops use the native pointer width", "[asm-x86]") {
    for (auto target : {"x86-linux", "x86_64-linux", "x86-windows", "x86_64-windows", "x86-macos",
                        "x86_64-macos"}) {
        check_balkan(morava, {target, ""});
    }
}
TEST_CASE("an explicit asm_on selects the implementation for calls and function values",
          "[asm-x86][asm-reference]") {
    const std::string source = R"(
import target
func ege(_ bolu: Int) -> Int { return bolu + 7 }
@reference(ege, asm_on: (target.is_x86 || target.is_x86_64) && target.cpu_has_sse2, where: bolu < 100)
func marmara(_ bolu: Int) -> Int {
    unsafe { return asm -> (izmit: Int) { mov izmit, bolu; add izmit, #7 } }
}
func main() -> Int { let istanbul = marmara; return istanbul(60) }
)";
    for (auto profile : {Build{"arm64-linux", ""}, Build{"x86-linux", "-sse2"},
                         Build{"x86-linux", ""}, Build{"x86_64-linux", ""}}) {
        auto c = compile(source, profile);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        bool active = is_x86(c->module.target.architecture) && profile.features.empty();
        CHECK(std::any_of(c->module.functions.begin(), c->module.functions.end(),
                          [](auto& fn) { return !fn.asm_blocks.empty(); }) == active);
        CHECK(mir::interpret(c->module).result == 67);
    }
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "x86_64-linux";
    options.asm_references = true;
    auto forced = compile_for_host({{"ankara.yugo", source}}, options);
    REQUIRE(forced->ok());
    CHECK(std::none_of(forced->module.functions.begin(), forced->module.functions.end(),
                       [](auto& fn) { return !fn.asm_blocks.empty(); }));
    CHECK(mir::interpret(forced->module).result == 67);
    auto invalid = source;
    invalid.replace(invalid.find("target.is_x86"), 13, "bolu");
    CHECK(has_error(errors(invalid), "E0366"));
}
TEST_CASE("partial writes, signed branches and short XMM operands", "[asm-x86]") {
    for (auto target : {"x86-linux", "x86_64-linux"}) {
        check_balkan(R"(
import simd
func main() -> Int {
    let durres: simd.Vector<u8,8> = [67,2,3,4,5,6,7,8]
    unsafe {
        let saray = asm -> (sava: simd.Vector<u8,8>) {
            movdqu sava, durres
            psrldq sava, #8
        }
        assert(saray.lanes[0] == 0 && saray.lanes[7] == 0)
        return asm -> (edirne: Int) {
            mov edirne, #0
            mov edirne.w, #256
            mov edirne.b, #67
            cmp edirne, #323
            jne kraj
            mov edirne.d, #2147483648
            cmp edirne.d, #67
            jge kraj
            mov edirne.d, #67
        kraj:
        }
    }
})",
                     {target, ""});
    }
}

TEST_CASE("VEX XMM writes zero the upper half of a pinned YMM", "[asm-x86][avx]") {
    check_balkan(R"(
import simd
func main() -> Int {
    let durres: simd.Vector<i32,8> = [1,2,3,4,67,6,7,8]
    unsafe {
        let cevap = asm -> (sava: simd.Vector<i32,8>) {
            var skadar: ymm("ymm1")
            var drina: xmm("xmm1")
            vmovdqu skadar, durres
            pxor drina, drina
            vpermq sava, skadar, #78
            vpxor drina, drina, drina
            vpaddd sava, sava, skadar
        }
        assert(cevap.lanes[4]==0)
        return Int(cevap.lanes[0])
    }
})",
                 {"x86_64-linux", "+avx2"});
}

TEST_CASE("AVX2 halves and SIMD inputs and results survive permutations", "[asm-x86][avx]") {
    check_balkan(R"(
import simd
unsafe func skadar(_ vardar: simd.Vector<i32,8>) -> simd.Vector<i32,8> {
    return asm -> (nis: simd.Vector<i32,8>) {
        var mostar: ymm
        var bosna: xmm
        vperm2i128 mostar, vardar, vardar, #1
        vextracti128 bosna, mostar, #0
        vinserti128 nis, mostar, bosna, #1
        vpaddd nis, nis, vardar
    }
}
func main() -> Int {
    let sumadija: simd.Vector<i32,8> = [1,2,3,4,66,71,72,73]
    unsafe {
        let odgovor = skadar(sumadija)
        assert(odgovor.lanes[4]==132 && odgovor.lanes[7]==146)
        return Int(odgovor.lanes[0])
    }
})",
                 {"x86_64-linux", "+avx2"});
}
TEST_CASE("packed arithmetic saturates and shuffles by byte", "[asm-x86]") {
    const std::string izmir = R"(
import simd
func main() -> Int {
    let trakya: simd.Vector<u8,16> = [255,255,67,0,13,16,1,100,0,12,14,0,1,1,1,1]
    let adana: simd.Vector<u8,16> = [2,128,0,1,4,5,6,7,8,9,10,11,12,13,14,15]
    unsafe {
        let bursa = asm -> (sava: simd.Vector<u8,16>) {
            var izmit: xmm
            movdqu izmit, trakya
            paddusb izmit, trakya
            movdqu sava, trakya
            pshufb sava, adana
            pblendw sava, izmit, #2
        }
        assert(bursa.lanes[1]==0 && bursa.lanes[2]==134)
        return Int(bursa.lanes[0])
    }
})";
    for (auto target : {"x86-linux", "x86_64-linux"}) {
        check_balkan(izmir, {target, "+sse4_1"});
    }
}
TEST_CASE("assembly scratch slots are reusable after last use but not across backedges",
          "[asm-x86][asm-block]") {
    std::string izmir = "unsafe func main() -> Int { return asm -> (sava: Int) {\n";
    for (int i = 0; i < 29; ++i) {
        auto name = "drina" + std::to_string(i);
        izmir += "var " + name + ": x\nmov " + name + ", #67\nmov sava, " + name + "\n";
    }
    check_balkan(izmir + "} }", {"arm64-linux", ""});
    check_balkan(R"(
unsafe func main() -> Int {
    return asm -> (sofia: Int) {
        var a,b: r
        mov a, #3
        mov sofia, #61
    opet:
        add sofia, a
        mov b, #1
        sub a, b
        jne opet
    }
})",
                 {"x86-linux", ""});
}
TEST_CASE("Intel operands, features and memory effects are checked before codegen",
          "[asm-x86][diagnostics]") {
    auto report = [](std::string text, Build target = Build{"x86_64-linux", ""}) {
        return errors(
            "import core\nunsafe func edirne(_ izmir: ReadSpan<u8>, _ ege: Int) { asm { " + text +
                " } }\nfunc main() {}",
            target);
    };
    CHECK(has_error(report("var nis: xmm; movdqu [izmir], nis"), "E0863"));
    CHECK(has_error(report("var nis: xmm; movdqu nis, [izmir + ege*3]"), "E0860"));
    CHECK(has_error(report("var nis: xmm; pshufb nis, nis"), "E0831"));
    CHECK(
        has_error(report("var nis: ymm; vpavgb nis, nis, nis", {"x86_64-linux", "+avx"}), "E0831"));
    CHECK(has_error(report("var nis: xmm; vpxor nis, nis, nis", {"x86-linux", "+avx2"}), "E0862"));
    CHECK(has_error(report(R"(var nis: xmm("ymm1"))", {"x86_64-linux", "+avx2"}), "E0862"));
    CHECK(has_error(report("var nis: xmm", {"x86-linux", "-sse2"}), "E0831"));
    CHECK(has_error(errors(R"(
unsafe func main() -> Int {
    return asm -> (edirne: Int) {
        var nis, bolu, ankara, bitola, izmir: r
        mov edirne, #62
        mov nis, #1
        mov bolu, #1
        mov ankara, #1
        mov bitola, #1
        mov izmir, #1
        add edirne, nis
        add edirne, bolu
        add edirne, ankara
        add edirne, bitola
        add edirne, izmir
    }
})",
                           {"x86-linux", ""}),
                    "E0820"));
    CHECK(has_error(report("var nis: ymm", {"x86-linux", ""}), "E0862"));
    CHECK(has_error(report("var nis: xmm; movdqu nis, [izmir]", {"x86-linux", "-sse2"}), "E0831"));
    CHECK(has_error(report("var nis: r; mov nis.q, #67", {"x86-linux", ""}), "E0862"));
    CHECK(has_error(report("var nis: xmm; movdqu nis, ege"), "E0862"));
    CHECK(has_error(report("add ege, #1"), "E0863"));
    CHECK(has_error(report("jb kraj; kraj: "), "E0863"));
    CHECK(has_error(report("var nis: r; mov nis, ege; shr nis, #2; jl kraj; kraj: "), "E0863"));
}
TEST_CASE("MIR rejects invalid Intel step shapes and dishonest effects", "[asm-x86][mir]") {
    auto c = compile(morava, {"x86-linux", ""});
    REQUIRE(c->ok());
    for (auto& fn : c->module.functions) {
        if (fn.asm_blocks.empty()) {
            continue;
        }
        auto& block = fn.asm_blocks.front();
        SECTION("bad opcode") {
            block.steps[0].opcode = UINT16_MAX;
        }
        SECTION("invalid scale") {
            auto& arg = block.step_operands[block.steps[1].first + 1];
            REQUIRE(arg.kind == cfg::AsmArgument::Memory);
            arg.amount = 3;
        }
        SECTION("invalid effects") {
            block.options |= cfg::AsmReadonly;
        }
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
        return;
    }
    FAIL("no assembly in the compiled kernel");
}
#ifdef YUGO_TEST_Z3
TEST_CASE("signed x86 branches and packed arithmetic agree with contracts",
          "[asm-x86][asm-proof]") {
    for (auto target : {"x86-linux", "x86_64-linux"}) {
        auto c = compile(R"(
import simd
@verify
func veci(_ nis: Int, _ bolu: Int) -> Int
    ensures (nis >= bolu ==> result == nis) && (nis < bolu ==> result == bolu)
{
    unsafe {
        return asm -> (sava: Int) {
            mov sava, nis
            cmp nis, bolu
            jge kraj
            mov sava, bolu
        kraj:
        }
    }
}
@verify
func zeta(_ tok: Int) -> Int
    ensures tok == 0 ==> result == 67
{
    unsafe {
        return asm -> (sava: Int) {
            var nis: r
            mov nis, #67
            bsr sava, tok
            cmovz sava, nis
        }
    }
}
@verify
func zbir(_ nis: simd.Vector<u8,16>, _ bolu: simd.Vector<u8,16>) -> simd.Vector<u8,16>
    ensures result.lanes[15] == nis.lanes[15] &+ bolu.lanes[15]
{
    unsafe {
        return asm -> (sava: simd.Vector<u8,16>) {
            movdqu sava, nis
            paddb sava, bolu
        }
    }
}
func main() {}
)",
                         {target, ""});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        VerificationOptions options;
        options.solver = YUGO_TEST_Z3;
        auto& report = verify(*c, options);
        INFO(verification_json(report, c->sources));
        REQUIRE(report.functions.size() == 3);
        for (auto& function : report.functions) {
            CHECK(function.status == VerificationStatus::Proved);
        }
    }
}
TEST_CASE("x86 span proofs and execution catch a short final vector", "[asm-x86][asm-proof]") {
    for (auto width : {31, 32}) {
        auto source = std::string(R"(
import core
@verify
unsafe func varna(_ skopje: ReadSpan<u8>, _ ohrid: WriteSpan<u8>)
    requires skopje.count == )") +
                      std::to_string(width) + R"( && ohrid.count == 32
    modifies ohrid
{
    asm {
        var a: ymm
        vmovdqu a, [skopje]
        vpavgb a, a, a
        vmovdqu [ohrid], a
    }
}
func main() {
    let makedonija = [u8(67);32]
    var pelister = [u8(0);32]
    unsafe { varna(makedonija[0..<)" +
                      std::to_string(width) + R"(],inout pelister[0..<32]) }
})";
        auto c = compile(source, {"x86_64-linux", "+avx2"});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK(result.ok() == (width == 32));
        VerificationOptions options;
        options.solver = YUGO_TEST_Z3;
        auto& report = verify(*c, options);
        INFO(verification_json(report, c->sources));
        REQUIRE(report.functions.size() == 1);
        CHECK(report.functions[0].status ==
              (width == 32 ? VerificationStatus::Proved : VerificationStatus::Unproven));
    }
}
#endif

namespace {
Codes codec_errors(std::string body, Build target = {"x86_64-linux", ""}) {
    return errors("unsafe func edirne(_ skadar: *mut u8) { asm { "
                  "var nis, bolu: r; mov nis, #67; mov bolu, #1; " +
                      body + " } }\nfunc main() {}",
                  target);
}
} // namespace

TEST_CASE("x86 flag readers require the particular flags on every path", "[asm-x86]") {
    for (auto arm : {"cmovb nis, bolu", "setnz nis.b", "sbb nis, bolu", "adc nis, bolu",
                     "inc nis; jb kraj", "dec nis; setb nis.b", "js kraj", "jns kraj",
                     "bsf nis, bolu; setc nis.b", "imul nis, bolu; je kraj",
                     "var broj: r(\"rcx\"); mov broj, bolu; shr nis, broj.b; js kraj",
                     "cmp nis, bolu; je izlaz; bt nis, bolu; izlaz: js kraj"}) {
        CAPTURE(arm);
        CHECK(has_error(codec_errors(std::string(arm) + "; kraj:"), "E0863"));
    }
    CHECK(has_error(codec_errors("shl nis, bolu.b"), "E0862"));
    CHECK(has_error(codec_errors("movzx nis, [skadar]"), "E0862"));
    CHECK(has_error(codec_errors("movsxd nis, bolu.d", {"x86-linux", ""}), "E0862"));
    for (auto instr :
         {"lzcnt nis, bolu", "tzcnt nis, bolu", "popcnt nis, bolu", "shrx nis, nis, bolu"}) {
        CHECK(has_error(codec_errors(instr), "E0831"));
    }
    check_balkan(R"(
unsafe func main() -> Int {
    return asm -> (sava: Int) {
        var broj: r("rcx")
        var nis: r
        mov broj, #0
        mov sava, #66
        mov nis, #1
        cmp broj, nis
        not nis
        bswap nis
        inc nis
        dec nis
        shr nis, broj.b
        shlx nis, nis, broj
        adc sava, #0
    }
})",
                 {"x86_64-linux", "+bmi2"});
}

TEST_CASE("zero bit scans leave an undefined destination but define ZF", "[asm-x86]") {
    for (auto scan : {"bsr", "bsf"}) {
        std::string source = "unsafe func main() -> Int { return asm -> (sava: Int) { "
                             "var nis: r; mov nis, #0; " +
                             std::string(scan) + " sava, nis";
        auto c = compile(source + " } }", {"x86_64-linux", ""});
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK_FALSE(result.ok());
        CHECK(result.error.find("undefined") != std::string::npos);
        check_balkan(source + "; jne kraj; mov sava, #67; kraj: } }", {"x86_64-linux", ""});
        check_balkan(source + "; mov nis, #67; cmovz sava, nis; } }", {"x86_64-linux", ""});
        check_balkan(source + "; xor sava, sava; add sava, #67; } }", {"x86_64-linux", ""});
    }
}

TEST_CASE("untaken conditional moves still fetch the memory source", "[asm-x86]") {
    auto c = compile(R"(
import core
unsafe func varna(_ nis: ReadSpan<u8>) {
    asm {
        var skadar: r
        mov skadar, #67
        test skadar, skadar
        cmovz skadar, [nis]
    }
}
func main() {
    let sofia = [u8(67); 7]
    unsafe { varna(sofia[0..<7]) }
})",
                     {"x86_64-linux", ""});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK_FALSE(mir::interpret(c->module).ok());
}

TEST_CASE("codec SIMD high products wrap and shifts use the full low qword", "[asm-x86]") {
    const char* sofia = R"(
import simd
unsafe func main() -> Int {
    let nis: simd.Vector<i16,8> = [-32768,-32768,67,3,4,5,6,7]
    let bolu: simd.Vector<u64,2> = [65536,0]
    let ege = asm -> (drina: simd.Vector<i16,8>) {
        movdqu drina, nis
        pmulhrsw drina, nis
    }
    assert(ege.lanes[0] == -32768)
    let karst = asm -> (drina: simd.Vector<i16,8>) {
        movdqa drina, nis
        psllw drina, bolu
    }
    assert(karst.lanes[2] == 0)
    return 67
})";
    for (auto arch : {"x86-linux", "x86_64-linux"}) {
        check_balkan(sofia, {arch, "+ssse3"});
    }
    CHECK(has_error(codec_errors("var drina: xmm; pmulhrsw drina, drina"), "E0831"));
    CHECK(has_error(
        codec_errors("var drina: xmm; pblendvb drina, drina", {"x86_64-linux", "+sse4_1"}),
        "E0862"));
    CHECK(has_error(codec_errors("var drina: xmm; pextrq nis, drina, #0", {"x86-linux", "+sse4_1"}),
                    "E0862"));
    CHECK(has_error(
        codec_errors("var drina: ymm; vpsllw drina, drina, drina", {"x86_64-linux", "+avx2"}),
        "E0862"));
    CHECK(has_error(
        codec_errors("var drina: ymm; vpmovmskb nis.d, drina", {"x86_64-linux", "+avx"}), "E0831"));
}

TEST_CASE("vzeroupper clears block registers while outside values survive", "[asm-x86][avx]") {
    check_balkan(R"(
import simd
unsafe func main() -> Int {
    let nis: simd.Vector<i32,8> = [67,2,3,4,5,6,7,8]
    let bolu=asm -> (drina: simd.Vector<i32,8>) {
        vzeroupper
        vmovdqu drina, nis
    }
    assert(nis.lanes[7]==8 && bolu.lanes[7]==0)
    return Int(bolu.lanes[0])
})",
                 {"x86_64-linux", "+avx"});
}

TEST_CASE("vpgatherdd merges signed indexed loads and clears both mask halves", "[asm-x86][avx]") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        check_balkan(R"(
import core
import simd
unsafe func varna(_ rodopi: ReadSpan<i32>, _ edirne: simd.Vector<i32,8>,
                  _ bursa: simd.Vector<i32,8>) -> simd.Vector<i32,8> {
    return asm -> (sava: simd.Vector<i32,8>) {
        var bolu: ymm = bursa
        vmovdqu sava, edirne
        vpgatherdd sava, [rodopi + edirne*4 + 4], bolu
        vpor sava, sava, bolu
    }
}
func main() -> Int {
    let nis: [i32; 4] = [67,21,34,-8]
    let ege: simd.Vector<i32,8> = [-1,67,1,2,0,2,-67,1]
    let izmir: simd.Vector<i32,8> = [-2147483648,0,-1,1,-2,-1,7,-8]
    unsafe {
        let drina = varna(nis[0..<4], ege, izmir)
        assert(drina.lanes[0] == 67 && drina.lanes[1] == 67)
        assert(drina.lanes[2] == 34 && drina.lanes[3] == 2)
        assert(drina.lanes[4] == 21 && drina.lanes[5] == -8)
        assert(drina.lanes[6] == -67 && drina.lanes[7] == 34)
        return Int(drina.lanes[0])
    }
})",
                     {"x86_64-linux", "+avx2", RuntimeFlavor::Native, profile});
    }
}

TEST_CASE("vpgatherdd XMM reads unaligned dwords and zeroes both upper halves", "[asm-x86][avx]") {
    check_balkan(R"(
import core
import simd
unsafe func edirne(_ rodopi: ReadSpan<u8>, _ bursa: simd.Vector<i32,8>) -> simd.Vector<i32,8> {
    return asm -> (sava: simd.Vector<i32,8>) {
        var drina: xmm("xmm4")
        var more: ymm("ymm4")
        var bolu: xmm("xmm5")
        var saray: ymm("ymm5")
        var ege: xmm
        vmovdqu more, bursa
        vmovdqu saray, bursa
        pxor drina, drina
        movdqu bolu, drina
        pcmpeqd bolu, drina
        vpxor ege, ege, ege
        vpgatherdd drina, [rodopi + ege + 1], bolu
        vpor sava, more, saray
    }
}
func main() -> Int {
    let nis: [u8; 5] = [7,67,0,0,0]
    unsafe {
        let skadar = edirne(nis[0..<5], [-1,1,0,-8,5,6,7,8])
        for izmir in 0..<4 { assert(skadar.lanes[izmir] == 67) }
        for izmir in 4..<8 { assert(skadar.lanes[izmir] == 0) }
        return Int(skadar.lanes[0])
    }
})",
                 {"x86_64-linux", "+avx2"});
}

TEST_CASE("vpgatherdd checks span bounds only under the mask sign bit", "[asm-x86][asm-proof]") {
    for (bool safe : {true, false}) {
        CAPTURE(safe);
        auto source = std::string(R"(
import core
@verify
unsafe func varna(_ rodopi: ReadSpan<i32>, _ bursa: i32) -> i32
    requires )") + (safe ? "bursa >= 0 || rodopi.count == 1" : "rodopi.count <= 1") +
                      R"(
    ensures bursa >= 0 ==> result == 67
    ensures bursa < 0 && rodopi.count == 1 ==> result == rodopi[0]
{
    return asm -> (sava: i32) {
        var bolu, drina, ege: xmm
        mov sava, #67
        vmovd drina, sava
        vmovd bolu, bursa
        vpxor ege, ege, ege
        vpcmpeqd ege, ege, ege
        vpgatherdd drina, [rodopi + ege*4 + 4], bolu
        vpor drina, drina, bolu
        vmovd sava, drina
    }
}
func main() {
    let sofia = [i32(9);1]
    unsafe {
        assert(varna(sofia[0..<1], -1) == 9)
        assert(varna(sofia[0..<0], )" +
                      (safe ? "1" : "-1") + R"() == 67)
    }
})";
        auto c = compile(source, {"x86_64-linux", "+avx2"});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK(result.ok() == safe);
        if (!safe) {
            CHECK(result.error.find("outside the span") != std::string::npos);
        }
#ifdef YUGO_TEST_Z3
        VerificationOptions options;
        options.solver = YUGO_TEST_Z3;
        auto& report = verify(*c, options);
        INFO(verification_json(report, c->sources));
        REQUIRE(report.functions.size() == 1);
        CHECK(report.functions[0].status ==
              (safe ? VerificationStatus::Proved : VerificationStatus::Unproven));
#endif
    }
}

TEST_CASE("vpgatherdd needs AVX2 and distinct matching vector registers",
          "[asm-x86][diagnostics]") {
    Build avx2{"x86_64-linux", "+avx2"};
    std::string varna = "var drina, ege, bolu: xmm; ";
    auto valid = varna + "vpgatherdd drina, [skadar + ege*4], bolu";
    CHECK(has_error(codec_errors(valid, {"x86_64-linux", "+avx"}), "E0831"));
    CHECK(has_error(codec_errors(valid, {"x86-linux", "+avx2"}), "E0862"));
    for (auto arm :
         {"vpgatherdd drina, [skadar], bolu", "vpgatherdd drina, [skadar + nis], bolu",
          "vpgatherdd drina, ege, bolu", "vpgatherdd drina, [skadar + drina], bolu",
          "vpgatherdd drina, [skadar + ege], ege", "vpgatherdd drina, [skadar + ege], drina",
          "var nisli: ymm; vpgatherdd drina, [skadar + nisli], bolu",
          "var nisli: ymm; vpgatherdd drina, [skadar + ege], nisli",
          "vmovdqu drina, [skadar + ege*4]"}) {
        CAPTURE(arm);
        CHECK(has_error(codec_errors(varna + arm, avx2), "E0862"));
    }
    CHECK(has_error(codec_errors(R"(
        var izmir: xmm("xmm2")
        var ankara: xmm("xmm2")
        var bolu: xmm
        vpgatherdd izmir, [skadar + ankara], bolu)",
                                 avx2),
                    "E0862"));
    auto c = compile(R"(
import simd
unsafe func varna(_ nis: *i32, _ bolu: simd.Vector<i32,8>) {
    asm {
        var drina, ege: ymm
        vpgatherdd drina, [nis + ege], bolu
    }
}
func main() {})",
                     avx2);
    const auto& diagnostics = c->diagnostics.all();
    auto error = std::find_if(diagnostics.begin(), diagnostics.end(),
                              [](const auto& d) { return d.code == "E0863"; });
    REQUIRE(error != diagnostics.end());
    CHECK(c->sources.text(error->span) == "bolu");
    REQUIRE_FALSE(error->notes.empty());
    CHECK(error->notes.front().find("var bolu_copy: ymm = bolu") != std::string::npos);
}

TEST_CASE("vpgatherdd rejects forged mask and index operands in MIR", "[asm-x86][mir]") {
    auto c = compile(R"(
import simd
unsafe func edirne(_ nis: *i32, _ izmir: simd.Vector<i32,8>, _ ege: simd.Vector<i32,8>) {
    asm {
        var bolu, drina: ymm
        var saray: xmm
        vmovdqu bolu, izmir
        vpxor drina, drina, drina
        vpgatherdd drina, [nis + ege*4], bolu
        vextracti128 saray, drina, #1
    }
}
func main() {})",
                     {"x86_64-linux", "+avx2"});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (auto& fn : c->module.functions) {
        if (fn.asm_blocks.empty()) {
            continue;
        }
        auto& block = fn.asm_blocks.front();
        REQUIRE(block.steps.size() == 4);
        auto args = std::span(block.step_operands).subspan(block.steps[2].first, 3);
        REQUIRE(block.has(cfg::AsmReadonly));
        REQUIRE(block.has(cfg::AsmPreservesFlags));
        SECTION("input as destructive mask") {
            args[2].reg = block.step_operands[1].reg;
        }
        SECTION("index aliases destination") {
            args[1].index = args[0].reg;
        }
        SECTION("YMM view over an XMM index slot") {
            args[1].index.operand = block.step_operands[block.steps[3].first].reg.operand;
        }
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all().front().code == "E0901");
        return;
    }
    FAIL("no gather block");
}

TEST_CASE("packed memory operands access exactly the encoded source", "[asm-x86][asm-proof]") {
    struct Varna {
        const char* body;
        unsigned bytes;
    };
    for (auto [body, bytes] :
         {Varna{"pmovzxbw a, [nis]", 8}, Varna{"vpmovzxbw b, [nis]", 16},
          Varna{"pmovsxbd a, [nis]", 4}, Varna{"vpmovzxbq b, [nis]", 4},
          Varna{"vpbroadcastb b, [nis]", 1}, Varna{"vbroadcasti128 b, [nis]", 16},
          Varna{"vpaddd b, b, [nis]", 32}, Varna{"vpsllw b, b, [nis]", 16},
          Varna{"vinserti128 b, b, [nis], #1", 16}, Varna{"pinsrw a, [nis], #1", 2}}) {
        for (unsigned size : {bytes - 1, bytes}) {
            CAPTURE(body, size);
            auto count = std::to_string(size);
            auto source = std::string(R"(
import core
@verify
unsafe func varna(_ nis: ReadSpan<u8>) requires nis.count == )") +
                          count + R"(
{
    asm {
        var a: xmm
        var b: ymm
        vpxor b, b, b
        pxor a, a
        )" + body + R"(
    }
}
func main() {
    let sofia = [u8(67);32]
    unsafe { varna(sofia[0..<)" +
                          count + R"(]) }
})";
            auto c = compile(source, {"x86_64-linux", "+avx2"});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            INFO(result.error);
            CHECK(result.ok() == (size == bytes));
#ifdef YUGO_TEST_Z3
            VerificationOptions options;
            options.solver = YUGO_TEST_Z3;
            auto& report = verify(*c, options);
            INFO(verification_json(report, c->sources));
            REQUIRE(report.functions.size() == 1);
            CHECK(report.functions[0].status ==
                  (size == bytes ? VerificationStatus::Proved : VerificationStatus::Unproven));
#endif
        }
    }
}

TEST_CASE("legacy m128 arithmetic requires alignment and VEX accepts unaligned data", "[asm-x86]") {
    for (auto op :
         {"paddb a, [nis]", "movdqa a, [nis]", "vmovdqa a, [nis]", "vpaddb a, a, [nis]"}) {
        CAPTURE(op);
        auto c = compile(std::string(R"(
unsafe func sofia(_ nis: *mut u8) {
    asm {
        var a:xmm
        movdqu a, [nis]
        )") + op + R"(
    }
}
func main() {
    var bursa = [u8(67);32]
    unsafe { sofia(&bursa[0]) }
})",
                         {"x86_64-linux", "+avx"});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK(result.ok() == std::string_view(op).starts_with("vp"));
        if (!result.ok()) {
            CHECK(result.error.find("alignment") != std::string::npos);
        }
    }
    for (auto body : {"var a:ymm; vpaddd a, [skadar], a", "var a:xmm; pshufb [skadar], a",
                      "var a:xmm; vpblendvb a, a, a, [skadar]"}) {
        CHECK(has_error(codec_errors(body, {"x86_64-linux", "+avx2"}), "E0862"));
    }
    CHECK(has_error(codec_errors("var a:xmm; pextrw [skadar], a, #1"), "E0831"));
}

TEST_CASE("packed float permutations preserve bits and obey AVX widths", "[asm-x86][avx]") {
    check_balkan(R"(
import simd
unsafe func main() -> Int {
    let nis: simd.Vector<i32,8> = [1,2,3,4,5,6,7,67]
    let sultan = asm -> (drina: simd.Vector<i32,8>) {
        vpermilps drina, nis, #27
        vunpcklps drina, drina, nis
        vshufps drina, drina, nis, #0
    }
    assert(sultan.lanes[0]==4 && sultan.lanes[2]==1)
    return Int(sultan.lanes[4])
})",
                 {"x86_64-linux", "+avx"});
    CHECK(has_error(codec_errors("var a:xmm; vfmadd213ps a, a, a", {"x86_64-linux", "+avx2"}),
                    "E0831"));
    CHECK(has_error(codec_errors("var a:xmm; vmulps a, a, a"), "E0831"));
    CHECK(has_error(codec_errors("var a:xmm; vpermilps a, [skadar], a", {"x86_64-linux", "+avx"}),
                    "E0862"));
    CHECK(has_error(codec_errors("var a:xmm; mulps a, a, a"), "E0862"));
    CHECK(
        has_error(codec_errors("var a:xmm; vfmadd132ps a, a", {"x86_64-linux", "+fma"}), "E0862"));
}

TEST_CASE("packed arithmetic and conversions diagnose missing MXCSR state",
          "[asm-x86][asm-proof]") {
    for (const auto& op : cfg::x86_instructions) {
        if (!op.uses_mxcsr()) {
            continue;
        }
        for (bool wide : {false, true}) {
            if (wide && !op.vex) {
                continue;
            }
            CAPTURE(op.name, wide);
            std::string source = R"(
@verify
unsafe func sofia() {
    asm {
        var a: )";
            source += wide ? "ymm; vmovdqu" : "xmm; pxor";
            source += " a, a; ";
            source += op.name;
            source += op.vex && op.form != cfg::X86Form::FloatConvert ? " a, a, a" : " a, a";
            source += R"(
    }
}
func main() { unsafe { sofia() } }
)";
            auto c = compile(source, {"x86_64-linux", op.form == cfg::X86Form::FloatFma ? "+fma"
                                                      : op.vex                          ? "+avx"
                                                                                        : ""});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            INFO(result.error);
            if (op.operation() == "cvtdq2ps") {
                CHECK(result.ok()); // Every zero lane converts exactly.
            } else {
                CHECK_FALSE(result.ok());
                CHECK(result.error.find("MXCSR") != std::string::npos);
                CHECK(result.error.find(op.name) != std::string::npos);
            }
#ifdef YUGO_TEST_Z3
            VerificationOptions options;
            options.solver = YUGO_TEST_Z3;
            auto& report = verify(*c, options);
            auto report_text = verification_json(report, c->sources);
            INFO(report_text);
            REQUIRE(report.functions.size() == 1);
            CHECK(report.functions[0].status == VerificationStatus::Unsupported);
            CHECK(report_text.find("MXCSR") != std::string::npos);
#endif
        }
    }
}

TEST_CASE("x86 fragments bind vector widths and low halves at expansion", "[asm-x86][bulga]") {
    const std::string source = R"(
unsafe module
asm func duplo(drina: v) { vpaddb drina, drina, drina }
func main() -> Int {
    var izmir = [u8(3); 64]
    let nis = &izmir[0]
    asm {
        var morava: ymm
        var sava: xmm
        vmovdqu morava, [nis]
        duplo(morava)
        vmovdqu sava, [nis]
        duplo(sava)
        paddb morava.x, sava
        vmovdqu [nis], morava
        vpaddb morava.x, morava.x, sava
        vmovdqu [nis + 32], morava
    }
    assert(izmir[0] == 12 && izmir[15] == 12 && izmir[16] == 6 && izmir[31] == 6)
    assert(izmir[32] == 18 && izmir[47] == 18 && izmir[48] == 0 && izmir[63] == 0)
    return 67
}
)";
    Build avx2{"x86_64-linux", "+avx2"};
    check_balkan(source, avx2);
    auto fixed = source;
    fixed.replace(fixed.find("drina: v"), 8, "drina: ymm");
    CHECK(has_error(errors(fixed, avx2), "E0866"));
    auto mismatch = compile(fixed, avx2);
    CHECK(mismatch->diagnostics.render_text(mismatch->sources).find("use `v`") !=
          std::string::npos);
    auto wide = source;
    wide.replace(wide.find("duplo(sava)"), 11, "vmovdqu sava.y, [nis]");
    CHECK(has_error(errors(wide, avx2), "E0862"));
}

TEST_CASE("asm loads preserve only intact data pointer provenance", "[asm-x86][bulga]") {
    const std::string source = R"(
unsafe module
@repr("C") struct Edirne { var nis: *u8 }
func main() -> Int {
    let skopje: [u8; 3] = [3, 67, 7]
    var mostar = Edirne(nis: &skopje[1])
    let vardar = &mostar
    let izmir = asm -> (sava: UInt) {
        var drina: r
        mov drina, [vardar]
        movzx sava.d, [drina].b
    }
    return Int(izmir)
}
)";
    for (auto triple : {"x86-linux", "x86_64-linux"}) {
        check_balkan(source, {triple, ""});
    }
    for (auto load :
         {"mov drina.d, [vardar]", "mov drina, #67", "mov drina, [vardar]; add drina, #3"}) {
        auto invalid = source;
        invalid.replace(invalid.find("mov drina,"), std::string("mov drina, [vardar]").size(),
                        load);
        auto c = compile(invalid, {"x86_64-linux", ""});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK_FALSE(result.ok());
        CHECK(result.error.find("allocation") != std::string::npos);
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("ELF omits internal Intel block labels from symbols", "[asm-x86][bulga]") {
    for (auto triple : {"x86-linux", "x86_64-linux"}) {
        auto c = compile(R"(
unsafe module
func main() -> Int {
    return asm -> (drina: Int) {
        mov drina, #67
    opet:
        sub drina, #1
        jne opet
    }
}
)",
                         {triple, ""});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto object = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Object, 0});
        REQUIRE(object.success);
        CHECK(object.bytes.find("L_yugo_") == std::string::npos);
    }
}
#endif

TEST_CASE("x86 memory immediates preserve the selected width", "[asm-x86][bulga]") {
    const std::string trakia = R"(unsafe module
func main() -> Int {
    var edirne = 0
    let plovdiv = &edirne
    asm {
        mov [plovdiv], #-1
        add [plovdiv].b, #1
        cmp [plovdiv], #-256
        jne kraj
        mov [plovdiv].d, #67
    kraj:
    }
    return Int(u32(truncating: edirne))
}
)";
    for (auto target : {"x86-linux", "x86_64-linux"}) {
        check_balkan(trakia, {target, ""});
    }
    CHECK(has_error(codec_errors("mov [skadar].q, #2147483648"), "E0862"));
    CHECK(has_error(codec_errors("cmp [skadar].b, #256"), "E0862"));
    CHECK(has_error(codec_errors("mov [skadar].q, #1", {"x86-linux", ""}), "E0862"));
    auto varna = compile(trakia, {"x86_64-linux", ""});
    REQUIRE(varna->ok());
    for (auto& fn : varna->module.functions) {
        if (!fn.asm_blocks.empty()) {
            auto& block = fn.asm_blocks.front();
            auto& destination = block.step_operands.at(block.steps.at(0).first);
            REQUIRE(destination.kind == cfg::AsmArgument::Memory);
            destination.word = 0;
            Diagnostics diagnostics;
            CHECK_FALSE(mir::verify(varna->module, diagnostics));
            REQUIRE(!diagnostics.all().empty());
            CHECK(diagnostics.all().front().code == "E0901");
            return;
        }
    }
    FAIL("missing memory-immediate block");
}

TEST_CASE("AVX blends use dword signs and exact conversions need no MXCSR", "[asm-x86][bulga]") {
    std::string edirne = R"(unsafe module
func main() -> Int {
    let uskup: [i32; 8] = [67, -67, 16777216, 16777218, 0, -1, 8421504, -2147483648]
    var izmir = [f32(0); 8]
    let ankara = [i32(0); 8]
    let bursa = &ankara[0]
    let rodopi = &uskup[0]
    let skadar = &izmir[0]
    asm {
        var vardar: ymm
        vmovdqu vardar, [rodopi]
        vcvtdq2ps vardar, vardar
        vmovdqu [skadar], vardar
    }
    assert(izmir[1] == -67 && izmir[3] == 16777218 && izmir[7] == -2147483648)
    asm {
        var vardar, drina, nis: ymm
        vmovdqu vardar, [rodopi]
        vmovdqu drina, [skadar]
        vmovdqu nis, [bursa]
        vblendvps drina, drina, nis, vardar
        vmovdqu [skadar], drina
    }
    assert(izmir[1] == 0 && izmir[5] == 0 && izmir[6] == 8421504 && izmir[7] == 0)
    return if izmir[0] == 67 { 67 } else { 1 }
}
)";
    check_balkan(edirne, {"x86_64-linux", "+avx"});
    edirne.replace(edirne.find("16777216"), 8, "16777217");
    auto nis = compile(edirne, {"x86_64-linux", "+avx"});
    REQUIRE(nis->ok());
    auto result = mir::interpret(nis->module);
    CHECK_FALSE(result.ok());
    CHECK(result.error.find("MXCSR") != std::string::npos);
}
