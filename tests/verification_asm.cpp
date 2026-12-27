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

TEST_CASE("Arm64 multiplies take the selected lane before writing the destination",
          "[verification][asm-proof][bulga-proof]") {
    std::string plovdiv = R"(import simd
@verify unsafe func plovdiv(_ a: simd.Vector<i16, 8>) -> simd.Vector<i16, 8>
    ensures result.lanes[6] == a.lanes[6] &* a.lanes[1]
{
    return asm -> (r: simd.Vector<i16, 8>) {
        mov r.16b, a.16b
        mul r.8h, r.8h, r.h[1]
    }
}
@verify unsafe func varna(_ a: simd.Vector<u16, 8>) -> simd.Vector<u32, 4>
    ensures result.lanes[2] == u32(0) &- (u32(a.lanes[2]) &* u32(a.lanes[1]))
{
    return asm -> (r: simd.Vector<u32, 4>) {
        movi r.4s, #0
        umlsl r.4s, a.4h, a.h[1]
    }
}
@verify unsafe func ruse(_ a: simd.Vector<i16, 8>) -> simd.Vector<i32, 4>
    ensures result.lanes[2] == i32(0) &- (i32(a.lanes[6]) &* i32(a.lanes[1]))
{
    return asm -> (r: simd.Vector<i32, 4>) {
        movi r.4s, #0
        smlsl2 r.4s, a.8h, a.h[1]
    }
}
func main() {}
)";
    auto kernels = proved(plovdiv, VerificationEncoding::Auto);
    for (auto name : {"Main.plovdiv", "Main.varna", "Main.ruse"}) {
        CAPTURE(name);
        CHECK(kernels.at(name).status == VerificationStatus::Proved);
    }
    plovdiv.replace(plovdiv.find("r.h[1]"), 6, "r.h[3]");
    CHECK(proved(plovdiv, VerificationEncoding::Auto).at("Main.plovdiv").status ==
          VerificationStatus::Unproven);
}

TEST_CASE("asm raw windows enforce offsets, initialized bytes and frames",
          "[verification][asm-proof][bulga-proof]") {
    std::string saray = R"(@verify unsafe func saray(_ p: *mut u8)
    requires raw_writable(p, -1, 16) && raw_initialized(p, -1, 16)
    modifies raw_bytes(p, -1, 16)
    ensures raw_bytes(p, -1, 16)[0] == 67 && raw_bytes(p, -1, 16)[15] == 67
{
    asm {
        var a: v
        var to: x
        sub to, p, #1
        movi a.16b, #67
        str a.q, [to]
    }
}
func main() {}
)";
    auto check = [](const std::string& source) {
        return proved(source, VerificationEncoding::Auto).at("Main.saray").status;
    };
    CHECK(check(saray) == VerificationStatus::Proved);
    auto dar = saray;
    dar.replace(dar.find("16", dar.find("modifies")), 2, "15");
    CHECK(check(dar) == VerificationStatus::Unproven);
    auto short_window = saray;
    short_window.erase(short_window.find("    ensures"),
                       short_window.find('{') - short_window.find("    ensures"));
    for (auto region : {"raw_writable", "raw_initialized", "modifies"}) {
        short_window.replace(short_window.find("16", short_window.find(region)), 2, "15");
    }
    auto failed = proved(short_window, VerificationEncoding::Auto).at("Main.saray");
    CHECK(failed.status == VerificationStatus::Unproven);
    CHECK(std::ranges::any_of(failed.obligations, [](const auto& goal) {
        return goal.kind == "bounds" && goal.status == VerificationStatus::Unproven;
    }));
}

TEST_CASE("asm raw reads and countdown stores use the declared byte ranges",
          "[verification][asm-proof][bulga-proof]") {
    std::string balkan = R"(@verify unsafe func morava(_ p: *u8) -> u8
    requires raw_readable(p, 0, 1)
    ensures result == raw_bytes(p, 0, 1)[0]
{
    return asm -> (v: u8) { ldrb v.w, [p] }
}
@verify unsafe func sava(_ dst: *mut u8, _ visina: Int)
    requires visina >= 1 && visina <= 4
    requires raw_writable(dst, 0, visina*16) && raw_initialized(dst, 0, visina*16)
    modifies raw_bytes(dst, 0, visina*16)
{
    asm {
        var a: v
        var red: x
        var left: x = visina
        movi a.16b, #67
        mov red, dst
    opet:
        str a.q, [red], #16
        subs left, left, #1
        b.gt opet
    }
}
func main() {}
)";
    auto checks = proved(balkan, VerificationEncoding::Auto);
    CHECK(checks.at("Main.morava").status == VerificationStatus::Proved);
    CHECK(checks.at("Main.sava").status == VerificationStatus::Proved);
    balkan.insert(balkan.find("visina*16)", balkan.find("modifies")) + 9, "-1");
    CHECK(proved(balkan, VerificationEncoding::Auto).at("Main.sava").status ==
          VerificationStatus::Unproven);
}

TEST_CASE("an acyclic backward jump combines both paths at a shared store",
          "[verification][asm-proof][bulga-proof]") {
    std::string nis = R"(unsafe func duz(_ dst: WriteSpan<u8>, _ n: Int) { dst[0] = 7 }
@verify @reference(duz)
unsafe func nis(_ dst: WriteSpan<u8>, _ n: Int)
    requires dst.count >= 16
    modifies dst
    ensures (n == 0 ==> dst[0] == 1) && (n != 0 ==> dst[0] == 2)
{
    asm {
        var a: v
        cbnz n, drugi
        movi a.16b, #1
    upis:
        str a.q, [dst]
        b kraj
    drugi:
        movi a.16b, #2
        b upis
    kraj:
    }
}
func main() {}
)";
    auto report = proved(nis, VerificationEncoding::Auto).at("Main.nis");
    CHECK(report.status == VerificationStatus::Proved);
    CHECK(report.unchecked_reference == "Main.duz");
    nis.replace(nis.find("#2"), 2, "#3");
    CHECK(proved(nis, VerificationEncoding::Auto).at("Main.nis").status ==
          VerificationStatus::Unproven);
}

TEST_CASE("low byte stores prove their values and display inputs for short spans",
          "[verification][asm-proof][bulga-proof]") {
    std::string bursa = R"(@verify unsafe func bursa(_ dst: WriteSpan<u8>, _ korak: Int, _ v: u64)
    requires korak >= 4 && korak <= 65536 && dst.count >= 3*korak+4
    modifies dst
    ensures dst[0] == u8(v & 255) && dst[3*korak+3] == u8(v & 255)
{
    asm {
        var a: v
        var to: x
        dup a.16b, v
        mov to, dst
        const for red in 0..<3 { st1 {a.s}[0], [to], korak }
        st1 {a.s}[0], [to]
    }
}
func main() {}
)";
    auto check = [](const std::string& source) {
        return proved(source, VerificationEncoding::Auto).at("Main.bursa");
    };
    CHECK(check(bursa).status == VerificationStatus::Proved);
    auto krivo = bursa;
    krivo.replace(krivo.find("255"), 3, "127");
    CHECK(check(krivo).status == VerificationStatus::Unproven);
    bursa.replace(bursa.find("3*korak+4"), 9, "3*korak+3");
    auto short_row = check(bursa);
    CHECK(short_row.status == VerificationStatus::Unproven);
    bool explained = false;
    for (const auto& goal : short_row.obligations) {
        if (goal.kind == "bounds" && goal.status == VerificationStatus::Unproven) {
            for (const auto& note : goal.related) {
                explained |= note.message.find("dst.count = ") != std::string::npos &&
                             note.message.find("korak = ") != std::string::npos;
            }
        }
    }
    CHECK(explained);
}

TEST_CASE("fragment clauses bind the actual register on each expansion",
          "[verification][asm-proof][bulga-proof]") {
    std::string kotor = R"(asm func niz(left: x) {
    petlja: invariant left > 0 decreases left
        subs left, left, #1
        b.ne petlja
}
@verify unsafe func kotor(_ n: Int)
    requires n > 0
{
    asm {
        var izmir: x = n
        var varna: x = n
        niz(izmir)
        niz(varna)
    }
}
func main() {}
)";
    CHECK(proved(kotor, VerificationEncoding::Auto).at("Main.kotor").status ==
          VerificationStatus::Proved);
    kotor.replace(kotor.find("varna: x = n"), 12, "varna: x = 0");
    CHECK(proved(kotor, VerificationEncoding::Auto).at("Main.kotor").status ==
          VerificationStatus::Unproven);
}

TEST_CASE("verified calls depend on the concrete staged kernel versions",
          "[verification][asm-proof][bulga-proof]") {
    std::string trakia = R"(@verify unsafe func trakia<const Sirok: Bool>(_ dst: WriteSpan<u8>)
    requires dst.count >= 16
    modifies dst
{
    asm {
        var a: v
        movi a.16b, #67
        const if Sirok { str a.q, [dst] } else { str a.d, [dst] }
    }
}
@verify unsafe func rodopi(_ dst: WriteSpan<u8>)
    requires dst.count >= 16
    modifies dst
{
    trakia<true>(inout dst[0..<dst.count])
    trakia<false>(inout dst[0..<dst.count])
    trakia<true>(inout dst[0..<dst.count])
}
func main() {}
)";
    auto versions = proved(trakia, VerificationEncoding::Auto);
    REQUIRE(versions.size() == 3);
    CHECK(versions.at("Main.trakia<true>").status == VerificationStatus::Proved);
    CHECK(versions.at("Main.trakia<false>").status == VerificationStatus::Proved);
    CHECK(versions.at("Main.rodopi").status == VerificationStatus::Proved);
    trakia.replace(trakia.find(">= 16"), 5, ">= 8");
    auto bad = proved(trakia, VerificationEncoding::Auto);
    CHECK(bad.at("Main.trakia<true>").status == VerificationStatus::Unproven);
    CHECK(bad.at("Main.trakia<false>").status == VerificationStatus::Proved);
    CHECK(bad.at("Main.rodopi").status == VerificationStatus::Blocked);
    trakia.erase(trakia.find("@verify unsafe func rodopi"));
    trakia += "func main() {}";
    CHECK(proved(trakia, VerificationEncoding::Auto).at("Main.trakia").status ==
          VerificationStatus::Unsupported);
}

TEST_CASE("an indexed asm loop relates the register value to the row stride",
          "[verification][asm-proof][bulga-proof]") {
    std::string vardar =
        R"(@verify unsafe func vardar(_ dst: WriteSpan<u8>, _ korak: Int, _ visina: Int)
    requires visina > 0 && korak >= 8
    requires MathInt(dst.count) >= (MathInt(visina)-1)*MathInt(korak)+8
    modifies dst
{
    asm {
        var a: v
        var red: x
        var left: x = visina
        movi a.16b, #67
        mov red, #0
    opet:
        invariant left > 0 && left <= MathInt(visina)
        invariant red == (MathInt(visina)-left)*MathInt(korak)
        decreases left
        str a.d, [dst, red]
        add red, red, korak
        subs left, left, #1
        b.ne opet
    }
}
func main() {}
)";
    CHECK(proved(vardar, VerificationEncoding::Auto).at("Main.vardar").status ==
          VerificationStatus::Proved);
    vardar.replace(vardar.find("add red, red, korak"), 19, "add red, red, #8");
    CHECK(proved(vardar, VerificationEncoding::Auto).at("Main.vardar").status ==
          VerificationStatus::Unproven);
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
    // Neither a positive countdown nor access to the pointee is guaranteed.
    CHECK(functions.at("Main.petlja").status == VerificationStatus::Unproven);
    CHECK(functions.at("Main.pokazivac").status == VerificationStatus::Unproven);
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
    CHECK(frames == 1);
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
    CHECK((agreed.out + agreed.err).find("agreement_of_izgladi  ... ok") != std::string::npos);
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

TEST_CASE("asm loops are proved by unrolling", "[verification][asm-proof][asm-loops]") {
    // Up to sixteen rows of sixteen bytes at a stride: every access of every turn is in
    // bounds, and the loop has left after sixteen turns because the height is at most that.
    const std::string redovi = R"(spec func prosjek(_ a: u8, _ b: u8) -> u8 {
    return u8((MathInt(a) + MathInt(b) + 1) / 2)
}
@verify
func redovi(_ dst: WriteSpan<u8>, _ src: ReadSpan<u8>, _ korak: Int, _ visina: Int)
    requires visina >= 1 && visina <= 16 && korak >= 16 && korak <= 4096
    requires dst.count >= (visina-1)*korak+16 && src.count >= (visina-1)*korak+16
    modifies dst
{
    unsafe {
        asm {
            var left: x = visina
            var from, to: x
            var a, b: v
            mov from, src
            mov to, dst
        again: unroll 16
            ld1 {a.16b}, [from], korak
            ldr b.q, [to]
            urhadd a.16b, a.16b, b.16b
            st1 {a.16b}, [to], korak
            subs left, left, #1
            b.ne again
        }
    }
}
func main() {}
)";
    auto rows = proved(redovi, VerificationEncoding::Auto).at("Main.redovi");
    CHECK(rows.status == VerificationStatus::Proved);
    size_t unwinds = 0;
    for (const auto& obligation : rows.obligations) {
        unwinds += obligation.kind == "unwind";
    }
    CHECK(unwinds == 1);
    // A bound below the height the contract allows fails its unwind obligation.
    std::string kratko = redovi;
    kratko.replace(kratko.find("unroll 16"), 9, "unroll 15");
    auto short_rows = proved(kratko, VerificationEncoding::Auto).at("Main.redovi");
    CHECK(short_rows.status == VerificationStatus::Unproven);
    bool unwound = false;
    for (const auto& obligation : short_rows.obligations) {
        unwound = unwound || (obligation.kind == "unwind" &&
                              obligation.status == VerificationStatus::Unproven);
    }
    CHECK(unwound);
    // A span one byte short for the last row fails a bounds obligation.
    std::string tijesno = redovi;
    tijesno.replace(tijesno.find("dst.count >= (visina-1)*korak+16"), 32,
                    "dst.count >= (visina-1)*korak+15");
    CHECK(proved(tijesno, VerificationEncoding::Auto).at("Main.redovi").status ==
          VerificationStatus::Unproven);
    // Without a bound the counter and both cursor strides can be inferred.
    std::string golo = redovi;
    golo.replace(golo.find(" unroll 16"), 10, "");
    auto bare = proved(golo, VerificationEncoding::Auto).at("Main.redovi");
    CHECK(bare.status == VerificationStatus::Proved);
    tijesno.erase(tijesno.find(" unroll 16"), 10);
    CHECK(proved(tijesno, VerificationEncoding::Auto).at("Main.redovi").status ==
          VerificationStatus::Unproven);
}

TEST_CASE("an asm loop with a literal count needs no bound",
          "[verification][asm-proof][asm-loops]") {
    // Four stores of sixteen bytes counted down from a literal: the exit folds to a
    // constant each turn, and all 64 bytes meet the postcondition.
    const std::string cetiri = R"(@verify
func cetiri(_ dst: WriteSpan<u8>)
    requires dst.count >= 64
    modifies dst
    ensures forall (i: MathInt) { 0 <= i && i < 64 ==> dst[i] == 67 }
{
    unsafe {
        asm {
            var left, to: x
            var boja: v
            movi boja.16b, #67
            mov to, dst
            mov left, #4
        again:
            str boja.q, [to], #16
            subs left, left, #1
            b.ne again
        }
    }
}
func main() {}
)";
    CHECK(proved(cetiri, VerificationEncoding::Auto).at("Main.cetiri").status ==
          VerificationStatus::Proved);
    // Three turns leave the last sixteen bytes unwritten.
    std::string tri = cetiri;
    tri.replace(tri.find("mov left, #4"), 12, "mov left, #3");
    CHECK(proved(tri, VerificationEncoding::Auto).at("Main.cetiri").status ==
          VerificationStatus::Unproven);
    // Nested loops: four rows of two stores each.
    const std::string ugnijezdeno = R"(@verify
func mreza(_ dst: WriteSpan<u8>)
    requires dst.count >= 128
    modifies dst
    ensures forall (i: MathInt) { 0 <= i && i < 64 ==> dst[i] == 67 }
{
    unsafe {
        asm {
            var redova, komada, to: x
            var boja: v
            movi boja.16b, #67
            mov to, dst
            mov redova, #4
        red:
            mov komada, #2
        komad:
            str boja.q, [to], #16
            subs komada, komada, #1
            b.ne komad
            subs redova, redova, #1
            b.ne red
        }
    }
}
func main() {}
)";
    CHECK(proved(ugnijezdeno, VerificationEncoding::Auto).at("Main.mreza").status ==
          VerificationStatus::Proved);
}

TEST_CASE("asm loops are proved by invariants at their labels",
          "[verification][asm-proof][asm-loops]") {
    // Any number of sixteen-byte blocks up to a million. The clauses name registers: `left`
    // is its value, `from` and `to` are byte offsets into their spans.
    const std::string blokovi = R"(spec func prosjek(_ a: u8, _ b: u8) -> u8 {
    return u8((MathInt(a) + MathInt(b) + 1) / 2)
}
@verify
func blokovi(_ dst: WriteSpan<u8>, _ src: ReadSpan<u8>, _ blokova: Int)
    requires blokova >= 1 && blokova <= 1000000
    requires dst.count >= 16*blokova && src.count >= 16*blokova
    modifies dst
{
    unsafe {
        asm {
            var left: x = blokova
            var from, to: x
            var a, b: v
            mov from, src
            mov to, dst
        again:
            invariant 1 <= left && left <= MathInt(blokova)
            invariant from == 16 * (MathInt(blokova) - left) && to == 16 * (MathInt(blokova) - left)
            decreases left
            ldr a.q, [from], #16
            str a.q, [to], #16
            subs left, left, #1
            b.ne again
        }
    }
}
func main() {}
)";
    auto safe = proved(blokovi, VerificationEncoding::Auto).at("Main.blokovi");
    CHECK(safe.status == VerificationStatus::Proved);
    size_t entries = 0, steps = 0, measures = 0;
    for (const auto& obligation : safe.obligations) {
        entries += obligation.kind == "invariant-entry";
        steps += obligation.kind == "invariant-step";
        measures += obligation.kind == "termination";
    }
    CHECK(entries == 2);
    CHECK(steps == 2);
    CHECK(measures > 0);
    auto changed = [&](const std::string& from, const std::string& to) {
        std::string source = blokovi;
        REQUIRE(source.find(from) != std::string::npos);
        source.replace(source.find(from), from.size(), to);
        return proved(source, VerificationEncoding::Auto).at("Main.blokovi");
    };
    // An invariant that is false on entry; one the body does not keep; a body that outruns
    // what the invariant promises; a span too short for the last block.
    CHECK(changed("invariant 1 <= left", "invariant 2 <= left").status ==
          VerificationStatus::Unproven);
    CHECK(changed("str a.q, [to], #16", "str a.q, [to], #8").status ==
          VerificationStatus::Unproven);
    CHECK(changed("dst.count >= 16*blokova", "dst.count >= 16*blokova-1").status ==
          VerificationStatus::Unproven);
    // A measure that does not decrease.
    CHECK(changed("decreases left", "decreases to").status == VerificationStatus::Unproven);
    // What the clauses cannot express is reported, not assumed.
    auto unmeasured = changed("            decreases left\n", "");
    CHECK(unmeasured.status == VerificationStatus::Unsupported);
    CHECK(reason(unmeasured).find("decreases") != std::string::npos);
    auto vector = changed("invariant 1 <= left", "invariant a == 0 && 1 <= left");
    CHECK(vector.status == VerificationStatus::Unsupported);
    CHECK(reason(vector).find("vector register") != std::string::npos);
    auto stranger = changed("invariant 1 <= left", "invariant sokak == 0 && 1 <= left");
    CHECK(stranger.status == VerificationStatus::Unsupported);
    CHECK(reason(stranger).find("'sokak'") != std::string::npos);
}

TEST_CASE("an asm copy loop of any length is proved correct",
          "[verification][asm-proof][asm-loops]") {
    // The invariant says the bytes before `to` are copied; one turn extends it by sixteen
    // stored bytes, each its own case, and the exit gives the postcondition.
    const std::string kopija = R"(spec func prosjek(_ a: u8, _ b: u8) -> u8 {
    return u8((MathInt(a) + MathInt(b) + 1) / 2)
}
@verify
func blokovi(_ dst: WriteSpan<u8>, _ src: ReadSpan<u8>, _ blokova: Int)
    requires blokova >= 1 && blokova <= 1000000
    requires dst.count >= 16*blokova && src.count >= 16*blokova
    modifies dst
    ensures forall (i: MathInt) { 0 <= i && i < 16*MathInt(blokova) ==> dst[i] == src[i] }
{
    unsafe {
        asm {
            var left: x = blokova
            var from, to: x
            var a, b: v
            mov from, src
            mov to, dst
        again:
            invariant 1 <= left && left <= MathInt(blokova)
            invariant from == 16 * (MathInt(blokova) - left) && to == 16 * (MathInt(blokova) - left)
            invariant forall (j: MathInt) { 0 <= j && j < to ==> dst[j] == src[j] }
            decreases left
            ldr a.q, [from], #16
            str a.q, [to], #16
            subs left, left, #1
            b.ne again
        }
    }
}
func main() {}
)";
    CHECK(proved(kopija, VerificationEncoding::Auto).at("Main.blokovi").status ==
          VerificationStatus::Proved);
    // Copying from one byte further on does not meet it.
    std::string pomak = kopija;
    pomak.replace(pomak.find("mov from, src"), 13, "add from, src, #1");
    CHECK(proved(pomak, VerificationEncoding::Auto).at("Main.blokovi").status !=
          VerificationStatus::Proved);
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
