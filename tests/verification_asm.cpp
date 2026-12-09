#include "asm_support.h"
#include "lean_support.h"
#include "yugo/verify.h"

// Proofs about asm blocks: a function whose body is assembly is verified against its own
// contract, with the instruction semantics the interpreter also executes.
using namespace yugo;
using namespace yugo::asm_test;

#ifdef YUGO_TEST_Z3
namespace {
const char* skalari = R"(@verify
func sredina(_ a: u8, _ b: u8) -> u8
    ensures MathInt(result) == (MathInt(a) + MathInt(b) + 1) / 2
{
    unsafe {
        return asm -> (r: u8) {
            add r.w, a, b
            add r.w, r.w, #1
            lsr r.w, r.w, #1
        }
    }
}
@verify
func pogresna(_ a: u8, _ b: u8) -> u8
    ensures MathInt(result) == (MathInt(a) + MathInt(b) + 1) / 2
{
    unsafe {
        return asm -> (r: u8) {
            add r.w, a, b
            lsr r.w, r.w, #1
        }
    }
}
@verify
func veci(_ a: i32, _ b: i32) -> i32
    ensures (a >= b ==> result == a) && (a < b ==> result == b)
{
    unsafe {
        return asm -> (r: i32) {
            cmp a, b
            csel r, a, b, ge
        }
    }
}
@verify
func grana(_ a: u64, _ flag: Bool) -> u64
    ensures flag ==> result == a &+ 7
    ensures !flag ==> result == a
{
    unsafe {
        return asm -> (r: u64) {
            mov r, a
            cbz flag, done
            add r, r, #7
        done:
        }
    }
}
func main() {}
)";
const char* vektori = R"(import simd
@verify
func zbir(_ a: simd.Vector<u8, 16>, _ b: simd.Vector<u8, 16>) -> simd.Vector<u8, 16>
    ensures forall (i: MathInt) { 0 <= i && i < 16 ==> result.lanes[i] == a.lanes[i] &+ b.lanes[i] }
{
    unsafe {
        return asm -> (r: simd.Vector<u8, 16>) {
            add r.16b, a.16b, b.16b
        }
    }
}
@verify
func prosjek(_ a: simd.Vector<u8, 16>, _ b: simd.Vector<u8, 16>) -> simd.Vector<u8, 16>
    ensures forall (i: MathInt) { 0 <= i && i < 16 ==>
        MathInt(result.lanes[i]) == (MathInt(a.lanes[i]) + MathInt(b.lanes[i]) + 1) / 2 }
{
    unsafe {
        return asm -> (r: simd.Vector<u8, 16>) {
            urhadd r.16b, a.16b, b.16b
        }
    }
}
@verify
func petlja(_ n: u64) -> u64
    ensures result == 0
{
    unsafe {
        return asm -> (r: u64) {
            mov r, n
        again:
            subs r, r, #1
            b.ne again
        }
    }
}
@verify
func pokazivac(_ p: *u64) -> u64 {
    unsafe {
        return asm -> (r: u64) {
            ldr r, [p]
        }
    }
}
func main() {}
)";
std::map<std::string, FunctionVerification> proved(const std::string& source,
                                                   VerificationEncoding encoding) {
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.encoding = encoding;
    const auto& report = verify(*c, options);
    INFO(verification_json(report, c->sources));
    std::map<std::string, FunctionVerification> functions;
    for (const auto& function : report.functions) {
        CHECK(function.status != VerificationStatus::ToolError);
        functions[function.name] = function;
    }
    return functions;
}
std::string reason(const FunctionVerification& function) {
    return function.obligations.empty() ? "" : function.obligations[0].reason;
}
}

TEST_CASE("asm functions are proved against their contracts", "[verification][asm-proof]") {
    // Each encoding alone and both together must reach the same verdicts.
    for (auto encoding : {VerificationEncoding::Auto, VerificationEncoding::Cross}) {
        auto functions = proved(skalari, encoding);
        // A rounded average; the same without the rounding add; a signed maximum through the
        // flags; a forward branch on a Bool.
        CHECK(functions.at("Main.sredina").status == VerificationStatus::Proved);
        CHECK(functions.at("Main.pogresna").status == VerificationStatus::Unproven);
        CHECK(functions.at("Main.veci").status == VerificationStatus::Proved);
        CHECK(functions.at("Main.grana").status == VerificationStatus::Proved);
    }
}

TEST_CASE("vector asm is proved lane by lane", "[verification][asm-proof]") {
    auto functions = proved(vektori, VerificationEncoding::Auto);
    CHECK(functions.at("Main.zbir").status == VerificationStatus::Proved);
    CHECK(functions.at("Main.prosjek").status == VerificationStatus::Proved);
    // One obligation per lane of the quantified postcondition.
    size_t lanes = 0;
    for (const auto& obligation : functions.at("Main.zbir").obligations) {
        lanes += obligation.kind == "postcondition";
        CHECK(obligation.status == VerificationStatus::Proved);
    }
    CHECK(lanes == 16);
    // What has no model is unsupported, with the reason and the instruction.
    CHECK(functions.at("Main.petlja").status == VerificationStatus::Unsupported);
    CHECK(reason(functions.at("Main.petlja")).find("backward branch") != std::string::npos);
    CHECK(functions.at("Main.pokazivac").status == VerificationStatus::Unsupported);
    // A halving add without rounding does not meet the rounded contract.
    std::string wrong = vektori;
    wrong.replace(wrong.find("urhadd"), 6, "uhadd");
    CHECK(proved(wrong, VerificationEncoding::Auto).at("Main.prosjek").status ==
          VerificationStatus::Unproven);
}

TEST_CASE("asm over spans is proved memory-safe and correct", "[verification][asm-proof]") {
    const std::string redovi = R"(spec func prosjek(_ a: u8, _ b: u8) -> u8 {
    return u8((MathInt(a) + MathInt(b) + 1) / 2)
}
@verify
func prosjek_redova(_ dst: WriteSpan<u8>, _ src: ReadSpan<u8>)
    requires dst.count == 16 && src.count == 16
    modifies dst
    ensures forall (i: MathInt) { 0 <= i && i < 16 ==> dst[i] == prosjek(old(dst[i]), src[i]) }
{
    unsafe {
        asm {
            var fresh, stale: v
            ldr fresh.q, [src]
            ldr stale.q, [dst]
            urhadd fresh.16b, fresh.16b, stale.16b
            str fresh.q, [dst]
        }
    }
}
@verify
func prekoracenje(_ dst: WriteSpan<u8>)
    requires dst.count == 15
    modifies dst
{
    unsafe {
        asm {
            var fresh: v
            movi fresh.16b, #7
            str fresh.q, [dst]
        }
    }
}
@verify
func prvi_bajt(_ src: ReadSpan<u8>) -> u8
    requires src.count >= 4
    ensures result == src[3]
{
    unsafe {
        return asm -> (r: u8) {
            ldrb r.w, [src, #3]
        }
    }
}
func main() {}
)";
    auto functions = proved(redovi, VerificationEncoding::Auto);
    // Sixteen bytes loaded from each span, averaged and stored: every access is inside its
    // span, only the declared span is written, and each byte meets the spec.
    const auto& rows = functions.at("Main.prosjek_redova");
    CHECK(rows.status == VerificationStatus::Proved);
    size_t bounds = 0, frames = 0, lanes = 0;
    for (const auto& obligation : rows.obligations) {
        bounds += obligation.kind == "bounds";
        frames += obligation.kind == "frame";
        lanes += obligation.kind == "postcondition";
    }
    CHECK(bounds >= 3);
    CHECK(frames == 16);
    CHECK(lanes == 16);
    CHECK(functions.at("Main.prvi_bajt").status == VerificationStatus::Proved);
    // A 16-byte store into a 15-byte span fails its bounds obligation, at the instruction.
    const auto& overrun = functions.at("Main.prekoracenje");
    CHECK(overrun.status == VerificationStatus::Unproven);
    bool located = false;
    for (const auto& obligation : overrun.obligations) {
        located = located || (obligation.kind == "bounds" &&
                              obligation.status == VerificationStatus::Unproven);
    }
    CHECK(located);
    // The wrong average and a write the contract does not declare are both refused.
    std::string wrong = redovi;
    wrong.replace(wrong.find("urhadd"), 6, "uhadd");
    CHECK(proved(wrong, VerificationEncoding::Auto).at("Main.prosjek_redova").status ==
          VerificationStatus::Unproven);
    std::string undeclared = redovi;
    undeclared.erase(undeclared.find("    modifies dst\n"), 17);
    CHECK(proved(undeclared, VerificationEncoding::Auto).at("Main.prosjek_redova").status ==
          VerificationStatus::Unproven);
}

namespace {
// Acceptance kernels in the shape of a video decoder's: a three-tap smoothing filter over
// spans, and the dequantisation of one coefficient. Each is paired with a portable
// reference and proved against a spec.
const char* prijem =
    R"(// Three-tap smoothing, the arithmetic of H.264 intra prediction: (a + 2b + c + 2) >> 2.
spec func glatko(_ a: u8, _ b: u8, _ c: u8) -> u8 {
    return u8((MathInt(a) + 2 * MathInt(b) + MathInt(c) + 2) / 4)
}
func izgladi_portable(_ dst: WriteSpan<u8>, _ a: ReadSpan<u8>, _ b: ReadSpan<u8>, _ c: ReadSpan<u8>) {
    for i in 0..<16 {
        dst[i] = u8((Int(a[i]) + 2 * Int(b[i]) + Int(c[i]) + 2) / 4)
    }
}
// A halving add of the outer taps, then a rounded average with the middle one.
@verify @reference(izgladi_portable)
func izgladi(_ dst: WriteSpan<u8>, _ a: ReadSpan<u8>, _ b: ReadSpan<u8>, _ c: ReadSpan<u8>)
    requires dst.count == 16 && a.count == 16 && b.count == 16 && c.count == 16
    modifies dst
    ensures forall (i: MathInt) { 0 <= i && i < 16 ==> dst[i] == glatko(a[i], b[i], c[i]) }
{
    unsafe {
        asm {
            var outer, middle, other: v
            ldr outer.q, [a]
            ldr other.q, [c]
            ldr middle.q, [b]
            uhadd outer.16b, outer.16b, other.16b
            urhadd outer.16b, outer.16b, middle.16b
            str outer.q, [dst]
        }
    }
}
// Dequantisation of one coefficient: a widening multiply and a rounding shift, skipped for a
// coefficient that arrives already scaled.
func skaliraj_portable(_ coefficient: i32, _ factor: u16, _ scaled: Bool) -> i64 {
    if scaled { return i64(coefficient) }
    return (i64(coefficient) &* i64(factor) &+ 32) >> 6
}
@verify @reference(skaliraj_portable)
func skaliraj(_ coefficient: i32, _ factor: u16, _ scaled: Bool) -> i64
    ensures scaled ==> result == i64(coefficient)
    ensures !scaled ==> result == (i64(coefficient) &* i64(factor) &+ 32) >> 6
{
    unsafe {
        return asm -> (r: i64) {
            sxtw r, coefficient
            cbnz scaled, done
            smull r, coefficient, factor
            add r, r, #32
            asr r, r, #6
        done:
        }
    }
}
func main() -> Int {
    var tepsija: [u8; 16] = [0; 16]
    let lijevo: [u8; 16] = [200; 16]
    let sredina: [u8; 16] = [30; 16]
    let desno: [u8; 16] = [7; 16]
    izgladi(inout tepsija[0..<16], lijevo[0..<16], sredina[0..<16], desno[0..<16])
    return Int(tepsija[5]) + Int(skaliraj(0, 64, false))
}
)";
}

TEST_CASE("paired kernels are proved, tested and built three ways", "[verification][asm-proof]") {
    auto functions = proved(prijem, VerificationEncoding::Auto);
    CHECK(functions.at("Main.izgladi").status == VerificationStatus::Proved);
    CHECK(functions.at("Main.skaliraj").status == VerificationStatus::Proved);
    // A seeded mistake in each kernel is refuted: the wrong rounding in the first average,
    // and a rounding constant that is off by one.
    std::string rounding = prijem;
    rounding.replace(rounding.find("uhadd outer"), 5, "urhadd");
    CHECK(proved(rounding, VerificationEncoding::Auto).at("Main.izgladi").status ==
          VerificationStatus::Unproven);
    std::string constant = prijem;
    constant.replace(constant.find("add r, r, #32"), 13, "add r, r, #31");
    CHECK(proved(constant, VerificationEncoding::Auto).at("Main.skaliraj").status ==
          VerificationStatus::Unproven);
    // The asm in the interpreter and the references agree with each other.
    for (bool references : {false, true}) {
        CompileOptions options;
        options.load_module = collection_test::library;
        options.asm_references = references;
        auto c = compile_for_host({{"balkan-asm.yugo", prijem}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        CHECK(result.result == 67);
    }
    // The generated agreement test covers the value kernel and catches the same mistake.
    TempDirectory sofra;
    auto source = sofra.path() / "prijem.yugo";
    std::string error;
    REQUIRE(write_file(source, prijem, error));
    auto agreed = run_process({YUGO_TEST_COMPILER, "--test", "--interpret", source.string()});
    INFO(agreed.out + agreed.err);
    CHECK(agreed.exit_code == 0);
    CHECK((agreed.out + agreed.err).find("agreement_of_skaliraj ... ok") != std::string::npos);
    CHECK((agreed.out + agreed.err).find("agreement_of_izgladi  ... skipped") != std::string::npos);
    // The off-by-one rounding constant changes one product residue in 64, which 64 samples
    // can miss and the proof cannot. A logical shift in place of the arithmetic one is wrong
    // for every negative product, and sampling finds it.
    std::string shift = prijem;
    shift.replace(shift.find("asr r, r, #6"), 12, "lsr r, r, #6");
    CHECK(proved(shift, VerificationEncoding::Auto).at("Main.skaliraj").status ==
          VerificationStatus::Unproven);
    REQUIRE(write_file(source, shift, error));
    auto caught = run_process({YUGO_TEST_COMPILER, "--test", "--interpret", source.string()});
    INFO(caught.out + caught.err);
    CHECK(caught.exit_code != 0);
    CHECK((caught.out + caught.err).find("agreement_of_skaliraj ... FAILED") != std::string::npos);
#ifdef YUGO_HAS_LLVM
    auto native = compile(prijem);
    REQUIRE(native->ok());
    CHECK(concurrency_test::native(*native, 2).exit_code == 67);
#endif
}

TEST_CASE("asm rows at a symbolic stride are proved in bounds", "[verification][asm-proof]") {
    // Four rows of four bytes, the cursor moved by a register between stores. The offsets
    // are multiples of an Int parameter: they must stay integer terms, not round trips
    // through the register's bits, for the solver to bound them.
    const std::string redovi = R"(@verify
func cetiri_reda(_ avlija: WriteSpan<u8>, _ korak: Int)
    requires korak >= 4 && korak <= 65536 && avlija.count >= 3*korak+4
    modifies avlija
{
    unsafe {
        asm {
            var red: x
            var boja: v
            movi boja.16b, #67
            mov red, avlija
            st1 {boja.s}[0], [red], korak
            st1 {boja.s}[1], [red], korak
            st1 {boja.s}[2], [red], korak
            st1 {boja.s}[3], [red]
        }
    }
}
func main() {}
)";
    CHECK(proved(redovi, VerificationEncoding::Auto).at("Main.cetiri_reda").status ==
          VerificationStatus::Proved);
    // One byte less than the last row needs is refuted at its store.
    std::string kratko = redovi;
    kratko.replace(kratko.find("3*korak+4"), 9, "3*korak+3");
    CHECK(proved(kratko, VerificationEncoding::Auto).at("Main.cetiri_reda").status ==
          VerificationStatus::Unproven);
}

TEST_CASE("asm without a model is unsupported, not assumed", "[verification][asm-proof]") {
    auto functions = proved(R"(@verify
func sablon(_ a: u64) -> u64
    ensures result == a
{
    unsafe { return asm("mov {r}, {a}", a: in a, r: out u64) }
}
@verify
func pomicni(_ a: f64) -> f64 {
    unsafe {
        return asm -> (r: f64) {
            fadd r, a, a
        }
    }
}
func main() {}
)",
                            VerificationEncoding::Auto);
    CHECK(functions.at("Main.sablon").status == VerificationStatus::Unsupported);
    CHECK(reason(functions.at("Main.sablon")).find("template assembly") != std::string::npos);
    CHECK(functions.at("Main.pomicni").status == VerificationStatus::Unsupported);
}

TEST_CASE("asm proofs are never reported as certified", "[verification][asm-proof]") {
    // A checker that would accept anything: the asm functions must not reach it, and the
    // function without asm still does.
    auto c = compile(std::string(prijem) +
                     "@verify func cuprija(_ a: u8) -> u8\n    requires a < 67\n    ensures "
                     "result == a + 1\n{ return a + 1 }\n");
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    options.lean.certify = true;
    BosphorusChecker carsija;
    const auto& report = verify(*c, options, nullptr, &carsija);
    INFO(verification_json(report, c->sources));
    size_t asm_obligations = 0, plain_checked = 0;
    for (const auto& function : report.functions) {
        for (const auto& obligation : function.obligations) {
            if (function.name == "Main.cuprija") {
                plain_checked += obligation.certificate.status == CertificateStatus::Checked;
            } else if (function.name == "Main.izgladi" || function.name == "Main.skaliraj") {
                ++asm_obligations;
                CHECK(obligation.certificate.status == CertificateStatus::Unsupported);
                CHECK(obligation.certificate.reason.find("no certificate model") !=
                      std::string::npos);
            }
        }
    }
    CHECK(asm_obligations > 0);
    CHECK(plain_checked > 0);
}
#endif
