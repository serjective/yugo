#include "asm_support.h"
#include <random>
#include <sstream>

// The instruction semantics behind asm blocks (include/yugo/cfg/arm64_semantics.h), checked
// by running the same block natively and in the interpreter.
using namespace yugo;
using namespace yugo::asm_test;

#ifdef YUGO_HAS_LLVM
namespace {
// One kernel per instruction form: `kafa(a, b, c)` returns a value every operand feeds.
struct Tezga {
    const char* name;
    const char* body; // statements of an asm block with results r and inputs a, b, c
};
// Register-only integer forms. `t`, `u` are scratch; flags are folded into the result so a
// wrong flag changes the answer.
const Tezga tezge[] = {
    {"mov-imm", "mov r, #1234\n add r, r, a"},
    {"movz-movk",
     "movz r, #0xbeef\n movk r, #0xdead, lsl #16\n movk r, #0x1, lsl #48\n eor r, r, a"},
    {"movn", "movn r, #5, lsl #16\n add r, r, b"},
    {"mvn-neg", "mvn t, a\n neg u, b\n add r, t, u"},
    {"add-sub", "add t, a, b\n sub r, t, c"},
    {"add-shifted", "add t, a, b, lsl #3\n sub r, t, c, lsr #2"},
    {"add-asr-ror", "add t, a, b, asr #7\n eor r, t, c, ror #13"},
    {"add-extended", "add t, a, b.w, uxtw #2\n add r, t, c.w, sxtw"},
    {"add-w", "add t.w, a.w, b.w\n sub r.w, t.w, c.w"},
    {"logic", "and t, a, b\n orr u, t, c\n eor r, u, a"},
    {"logic-not", "bic t, a, b\n orn u, t, c\n eon r, u, a"},
    {"logic-imm", "and t, a, #0xff00ff00ff00ff00\n orr r, t, #0x0f0f0f0f0f0f0f0f"},
    {"shifts-imm", "lsl t, a, #5\n lsr u, b, #9\n asr r, c, #3\n add r, r, t\n add r, r, u"},
    {"shifts-reg",
     "lsl t, a, b\n lsr u, a, c\n asr r, a, b\n ror t, t, c\n add r, r, t\n add r, r, u"},
    {"shifts-w",
     "lsl t.w, a.w, b.w\n asr u.w, a.w, c.w\n ror r.w, a.w, b.w\n add r, r, t\n add r, r, u"},
    {"mul", "mul t, a, b\n madd u, a, b, c\n msub r, a, c, t\n add r, r, u"},
    {"mneg", "mneg r, a, b\n add r, r, c"},
    {"mulh", "umulh t, a, b\n smulh r, a, c\n add r, r, t"},
    {"mull", "umull t, a.w, b.w\n smull r, a.w, c.w\n add r, r, t"},
    {"div", "udiv t, a, b\n sdiv r, a, c\n add r, r, t"},
    {"div-w", "udiv t.w, a.w, b.w\n sdiv r.w, a.w, c.w\n add r, r, t"},
    {"bits", "clz t, a\n rbit u, b\n rev r, c\n add r, r, t\n add r, r, u"},
    {"bits-w", "clz t.w, a.w\n rbit u.w, b.w\n rev r.w, c.w\n add r, r, t\n add r, r, u"},
    {"rev16-32", "rev16 t, a\n rev32 r, b\n add r, r, t"},
    {"extend", "sxtb t, a.w\n sxth u, b.w\n sxtw r, c.w\n add r, r, t\n add r, r, u"},
    {"extend-u", "uxtb t.w, a.w\n uxth u.w, b.w\n add r, t, u"},
    {"bitfield", "ubfx t, a, #5, #17\n sbfx u, b, #40, #9\n add r, t, u"},
    {"bitfield-insert", "mov r, c\n bfi r, a, #8, #12\n bfxil r, b, #20, #6"},
    {"bitfield-z", "ubfiz t, a, #11, #20\n sbfiz r, b, #3, #13\n add r, r, t"},
    {"flags-add", "adds t, a, b\n cset r, hs\n cset u, vs\n add r, r, u, lsl #1\n cset u, mi\n add "
                  "r, r, u, lsl #2\n cset u, eq\n add r, r, u, lsl #3\n add r, r, t"},
    {"flags-sub", "subs t, a, b\n cset r, lo\n cset u, lt\n add r, r, u, lsl #1\n cset u, gt\n add "
                  "r, r, u, lsl #2\n cset u, le\n add r, r, u, lsl #3\n cset u, hi\n add r, r, u, "
                  "lsl #4\n cset u, ls\n add r, r, u, lsl #5\n add r, r, t"},
    {"flags-w", "subs t.w, a.w, b.w\n cset r, ge\n cset u, vs\n add r, r, u, lsl #1\n cset u, pl\n "
                "add r, r, u, lsl #2\n add r, r, t"},
    {"cmp-cmn-tst", "cmp a, b\n cset r, hi\n cmn a, c\n cset u, vs\n add r, r, u, lsl #1\n tst a, "
                    "b\n cset u, ne\n add r, r, u, lsl #2"},
    {"adc-sbc", "cmp a, b\n adc t, a, c\n sbc u, b, c\n adcs r, t, u\n cset t, vs\n add r, r, t"},
    {"ccmp", "cmp a, b\n ccmp a, c, #4, hi\n cset r, eq\n cmp b, c\n ccmn a, b, #2, lt\n cset t, "
             "hs\n add r, r, t, lsl #1"},
    {"csel", "cmp a, b\n csel t, a, c, lo\n csinc u, a, b, ge\n csinv r, c, a, eq\n add r, r, t\n "
             "csneg t, b, c, mi\n add r, r, u\n add r, r, t"},
    {"cinc", "cmp a, c\n cinc t, a, hi\n cinv u, b, lt\n cneg r, c, ne\n csetm a_copy, vs\n add r, "
             "r, t\n add r, r, u\n add r, r, a_copy"},
    {"branches", "mov r, #0\n cmp a, b\n b.lo below\n add r, r, #1\nbelow:\n cbz c, zero\n add r, "
                 "r, #2\nzero:\n tbnz a, #3, set\n add r, r, #4\nset:\n tbz b, #63, clear\n add r, "
                 "r, #8\nclear:\n cbnz a, done\n add r, r, #16\ndone:"},
    {"loop", "mov r, #0\n and t, a, #63\n add t, t, #1\nagain:\n add r, r, b\n eor r, r, c, ror "
             "#7\n subs t, t, #1\n b.ne again"},
};
std::string kernel(const Tezga& tezga) {
    return std::string("unsafe func kafa(_ a: u64, _ b: u64, _ c: u64) -> u64 {\n    return asm -> "
                       "(r: u64) {\n        var t, u, a_copy: x\n ") +
           tezga.body + "\n    }\n}\n";
}
// A program that folds the kernel's results over a fixed list of inputs into one value, which
// main prints as its exit status is too narrow: it writes the 64-bit digest to stdout.
std::string program(const Tezga& tezga, const std::vector<std::array<uint64_t, 3>>& inputs) {
    std::string source = kernel(tezga) + "func main() -> Int {\n    var digest: u64 = 0\n";
    for (const auto& input : inputs) {
        source += "    unsafe { digest = (digest &* 0x100000001b3) ^ kafa(" +
                  std::to_string(input[0]) + ", " + std::to_string(input[1]) + ", " +
                  std::to_string(input[2]) + ") }\n";
    }
    return source + "    print(digest)\n    return 0\n}\n";
}
std::vector<std::array<uint64_t, 3>> samples(uint64_t seed) {
    const uint64_t edges[] = {0,
                              1,
                              2,
                              0x7f,
                              0x80,
                              0xff,
                              0x7fff,
                              0x8000,
                              0xffff,
                              0x7fffffff,
                              0x80000000,
                              0xffffffff,
                              0x7fffffffffffffff,
                              0x8000000000000000,
                              0xffffffffffffffff};
    std::mt19937_64 karadeniz(seed);
    std::vector<std::array<uint64_t, 3>> inputs;
    for (auto a : edges) {
        inputs.push_back(
            {a, edges[karadeniz() % std::size(edges)], edges[karadeniz() % std::size(edges)]});
    }
    for (int i = 0; i < 49; ++i) {
        inputs.push_back({karadeniz(), karadeniz(), karadeniz()});
    }
    return inputs;
}
}
#endif

TEST_CASE("the interpreter executes asm blocks", "[asm-semantics][interpreter]") {
    auto c = compile(R"(unsafe func dubrovnik(_ p: *u8, _ n: Int) -> u64 {
    return asm -> (total: u64) {
        var cursor: x = p
        var left: x = n
        var byte: x
        mov total, #0
    again:
        ldrb byte.w, [cursor], #1
        add total, total, byte
        subs left, left, #1
        b.ne again
    }
}
func main() -> Int {
    let izmir: [u8; 4] = [10, 20, 30, 7]
    unsafe { return Int(dubrovnik(&izmir[0], 4)) }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("the interpreter checks what an asm block touches", "[asm-semantics][interpreter]") {
    auto trap = [](const std::string& body, const std::string& call) {
        auto c = compile("unsafe func kotor(_ p: *mut u64, _ n: u64) -> u64 {\n    return asm -> "
                         "(r: u64) {\n" +
                         body +
                         "\n    }\n}\nfunc main() -> Int {\n    var skadar: [u64; 2] = "
                         "[60, 7]\n    unsafe { return Int(" +
                         call + ") }\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        return result.ok() ? "ran: " + std::to_string(result.result) : result.error;
    };
    // In bounds: both words, through an offset and through an index register.
    CHECK(trap("        var t: x\n        ldr r, [p]\n        ldr t, [p, #8]\n        add r, r, t",
               "kotor(&skadar[0], 0)") == "ran: 67");
    CHECK(
        trap("        var t: x\n        ldr r, [p]\n        ldr t, [p, n, lsl #3]\n        add r, "
             "r, t",
             "kotor(&skadar[0], 1)") == "ran: 67");
    // One word past the array.
    CHECK(trap("        ldr r, [p, #16]", "kotor(&skadar[0], 0)").find("outside its originating") !=
          std::string::npos);
    // An address formed outside the allocation is harmless until it is used.
    CHECK(trap("        var t: x\n        sub t, p, #64\n        add t, t, #72\n        ldr r, [t]",
               "kotor(&skadar[0], 0)") == "ran: 7");
    // A number is not an address.
    CHECK(trap("        ldr r, [n]", "kotor(&skadar[0], 4096)").find("not an address") !=
          std::string::npos);
    // A store is checked the same way, and changes what Yugo code reads afterwards.
    CHECK(trap("        mov r, #67\n        str r, [p, #8]\n        ldr r, [p, #8]",
               "kotor(&skadar[0], 0)") == "ran: 67");
    CHECK(trap("        mov r, #67\n        str r, [p, #12]", "kotor(&skadar[0], 0)")
              .find("outside its originating") != std::string::npos);
    // An instruction with no model is refused by name.
    CHECK(trap("        var t: v\n        movi t.16b, #1\n        fadd t.d, t.d, t.d\n        "
               "umov r, t.d[0]",
               "kotor(&skadar[0], 0)")
              .find("no model for this form of 'fadd'") != std::string::npos);
}

#ifdef YUGO_HAS_LLVM
namespace {
// Vector forms: `va`, `vb` hold the four inputs, `vr` starts as their exclusive-or so that
// accumulating forms have a defined input, and the result folds both halves of `vr`.
const Tezga sofre[] = {
    {"add", "add vr.16b, va.16b, vb.16b"},
    {"sub", "sub vr.8h, va.8h, vb.8h"},
    {"add-2d", "add vr.2d, va.2d, vb.2d\n sub vr.4s, vr.4s, va.4s"},
    {"mul", "mul vr.4s, va.4s, vb.4s\n mul vr.8h, vr.8h, vb.8h"},
    {"mla-mls", "mla vr.8h, va.8h, vb.8h\n mls vr.16b, vb.16b, va.16b"},
    {"logic",
     "and vr.16b, va.16b, vb.16b\n orr vr.16b, vr.16b, va.16b\n eor vr.16b, vr.16b, vb.16b"},
    {"logic-not", "bic vr.16b, va.16b, vb.16b\n orn vr.16b, vr.16b, va.16b\n not vr.16b, vr.16b"},
    {"select",
     "bsl vr.16b, va.16b, vb.16b\n bit vr.16b, va.16b, vb.16b\n bif vr.16b, vb.16b, va.16b"},
    {"neg-abs", "neg vr.2d, va.2d\n abs vr.4s, vr.4s\n abs vr.16b, vb.16b\n neg vr.8h, vr.8h"},
    {"narrow-copy", "mov vr.8b, va.8b"},
    {"cnt", "cnt vr.16b, va.16b"},
    {"halving",
     "uhadd vr.16b, va.16b, vb.16b\n urhadd vr.8h, vr.8h, va.8h\n shadd vr.4s, vr.4s, vb.4s"},
    {"halving-2",
     "srhadd vr.16b, va.16b, vb.16b\n uhsub vr.8h, vr.8h, va.8h\n shsub vr.4s, vr.4s, vb.4s"},
    {"abd", "uabd vr.8h, va.8h, vb.8h\n sabd vr.16b, vr.16b, va.16b\n uaba vr.4s, va.4s, vb.4s\n "
            "saba vr.8h, vb.8h, va.8h"},
    {"minmax", "umax vr.16b, va.16b, vb.16b\n smin vr.8h, vr.8h, va.8h\n umin vr.4s, vr.4s, "
               "vb.4s\n smax vr.16b, vr.16b, va.16b"},
    {"saturating", "uqadd vr.16b, va.16b, vb.16b\n sqsub vr.8h, vr.8h, va.8h\n uqsub vr.4s, vr.4s, "
                   "vb.4s\n sqadd vr.2d, vr.2d, va.2d"},
    {"saturating-2d",
     "uqadd vr.2d, va.2d, vb.2d\n uqsub vr.2d, vr.2d, va.2d\n sqsub vr.2d, vr.2d, vb.2d"},
    {"compare",
     "cmeq vr.8h, va.8h, vb.8h\n cmhi vr.16b, va.16b, vr.16b\n cmhs vr.4s, vr.4s, vb.4s"},
    {"compare-signed",
     "cmgt vr.8h, va.8h, vb.8h\n cmge vr.16b, va.16b, vr.16b\n cmtst vr.4s, va.4s, vb.4s"},
    {"compare-zero",
     "cmge vr.8h, va.8h, #0\n cmlt vr.16b, vb.16b, #0\n eor vr.16b, vr.16b, va.16b\n cmle vr.4s, "
     "vr.4s, #0\n cmeq vr.2d, vr.2d, #0\n cmgt vr.8h, vb.8h, #0"},
    {"shift-imm", "shl vr.8h, va.8h, #3\n ushr vr.4s, vr.4s, #5\n sshr vr.2d, vr.2d, #7\n add "
                  "vr.16b, vr.16b, vb.16b"},
    {"shift-round", "urshr vr.8h, va.8h, #4\n srshr vr.16b, vr.16b, #2\n srshr vr.2d, vb.2d, #63\n "
                    "urshr vr.4s, vr.4s, #32"},
    {"shift-accumulate", "usra vr.8h, va.8h, #3\n ssra vr.4s, vb.4s, #9\n ursra vr.2d, va.2d, "
                         "#11\n srsra vr.16b, vb.16b, #1"},
    {"shift-variable",
     "sshl vr.8h, va.8h, vb.8h\n ushl vr.2d, vr.2d, va.2d\n ushl vr.16b, vr.16b, vb.16b"},
    {"shift-variable-round", "srshl vr.2d, va.2d, vb.2d\n urshl vr.8h, vr.8h, va.8h\n srshl "
                             "vr.16b, vr.16b, vb.16b\n urshl vr.4s, vr.4s, vb.4s"},
    {"widen-add",
     "uaddl vr.8h, va.8b, vb.8b\n saddl2 vr.4s, vr.8h, va.8h\n uaddw vr.2d, vr.2d, vb.2s"},
    {"widen-sub", "usubl2 vr.8h, va.16b, vb.16b\n ssubl vr.4s, vr.4h, va.4h\n usubw2 vr.4s, vr.4s, "
                  "vb.8h\n ssubw vr.8h, vr.8h, va.8b\n saddw2 vr.2d, vr.2d, vb.4s"},
    {"widen-mul", "umull vr.8h, va.8b, vb.8b\n smull2 vr.4s, vr.8h, va.8h\n umull vr.2d, vr.2s, "
                  "vb.2s\n smull vr.2d, vr.2s, va.2s"},
    {"widen-mla", "umlal vr.8h, va.8b, vb.8b\n smlal2 vr.4s, va.8h, vb.8h\n umlal2 vr.2d, va.4s, "
                  "vb.4s\n smlal vr.2d, vb.2s, va.2s"},
    {"widen-shift", "ushll vr.8h, va.8b, #3\n sshll2 vr.4s, vr.8h, #0\n uxtl vr.2d, vr.2s\n sxtl2 "
                    "vr.8h, vb.16b\n ushll2 vr.2d, vr.4s, #31"},
    {"narrow",
     "xtn vr.8b, va.8h\n xtn2 vr.16b, vb.8h\n shrn vr.4h, vr.4s, #5\n rshrn2 vr.8h, va.4s, #16"},
    {"narrow-2", "shrn vr.2s, va.2d, #32\n rshrn2 vr.4s, vb.2d, #1\n rshrn vr.8b, vr.8h, #8"},
    {"narrow-saturate", "sqxtn vr.8b, va.8h\n uqxtn2 vr.16b, vb.8h\n sqxtun vr.4h, vr.4s\n sqxtn2 "
                        "vr.8h, va.4s\n uqxtn vr.2s, vr.2d\n sqxtun2 vr.4s, vb.2d"},
    {"narrow-shift-saturate", "sqshrn vr.8b, va.8h, #3\n sqrshrn2 vr.16b, vb.8h, #8\n uqshrn "
                              "vr.4h, vr.4s, #7\n uqrshrn2 vr.8h, va.4s, #16"},
    {"narrow-shift-saturate-2",
     "sqrshrn vr.2s, va.2d, #6\n sqshrun2 vr.4s, vb.2d, #32\n sqrshrun vr.8b, vr.8h, #1\n sqshrun "
     "vr.4h, vr.4s, #11\n sqrshrun2 vr.8h, va.4s, #16\n uqrshrn vr.2s, vr.2d, #17\n uqshrn2 vr.4s, "
     "vb.2d, #32"},
    {"zip", "zip1 vr.16b, va.16b, vb.16b\n zip2 vr.8h, vr.8h, va.8h\n zip1 vr.2d, vr.2d, vb.2d\n "
            "zip2 vr.4s, vr.4s, va.4s"},
    {"uzp-trn",
     "uzp1 vr.16b, va.16b, vb.16b\n uzp2 vr.8h, vr.8h, va.8h\n trn1 vr.4s, vr.4s, vb.4s\n trn2 "
     "vr.16b, vr.16b, va.16b\n trn1 vr.2d, vr.2d, vb.2d\n uzp1 vr.8b, vr.8b, va.8b"},
    {"ext-rev", "ext vr.16b, va.16b, vb.16b, #5\n rev64 vr.16b, vr.16b\n rev32 vr.8h, vr.8h\n "
                "rev16 vr.16b, vr.16b\n rev64 vr.4s, vr.4s\n ext vr.8b, vr.8b, vb.8b, #3"},
    {"tbl",
     "tbl vr.16b, {va.16b}, vb.16b\n tbx vr.16b, {vb.16b}, va.16b\n tbl vr.8b, {vr.16b}, va.8b"},
    {"dup", "dup vr.8h, a.w\n dup vr.4s, vr.s[2]\n add vr.16b, vr.16b, va.16b\n dup vr.2d, b\n dup "
            "vr.16b, vr.b[9]\n eor vr.16b, vr.16b, vb.16b\n dup vr.8b, c.w"},
    {"movi",
     "movi vr.4s, #0x12, lsl #8\n add vr.16b, vr.16b, va.16b\n movi vb.16b, #0xa5\n eor vr.16b, "
     "vr.16b, vb.16b\n mvni vb.8h, #5\n add vr.8h, vr.8h, vb.8h\n movi vb.4s, #7, msl #16\n sub "
     "vr.4s, vr.4s, vb.4s\n movi vb.2d, #0xff00ff0000ffff00\n eor vr.16b, vr.16b, vb.16b"},
    {"lanes", "ins vr.h[3], a.w\n ins vr.b[14], c.w\n mov vr.s[1], va.s[3]\n ins vr.d[0], d\n umov "
              "t.w, vr.h[5]\n smov u, vr.b[14]\n add t, t, u\n smov u.w, vr.h[1]\n add t, t, u\n "
              "ins vr.s[2], t.w"},
    {"fmov", "fmov t, va.d\n fmov vr.s, b.w\n fmov u.w, vb.s\n add t, t, u\n ins vr.d[1], t\n fmov "
             "vb.d, vr.d\n eor vr.16b, vr.16b, vb.16b"},
    {"reduce", "umaxv vr.b, va.16b\n addv vb.h, vb.8h\n add vr.16b, vr.16b, vb.16b\n sminv vb.s, "
               "va.4s\n eor vr.16b, vr.16b, vb.16b\n uminv vb.h, va.4h\n add vr.8h, vr.8h, vb.8h\n "
               "smaxv vb.b, va.8b\n sub vr.16b, vr.16b, vb.16b"},
};
std::string vector_kernel(const Tezga& tezga) {
    return std::string("unsafe func kafa(_ a: u64, _ b: u64, _ c: u64, _ d: u64) -> u64 {\n    "
                       "return asm -> (r: u64) {\n        var va, vb, vr: v\n        var t, u: x\n"
                       " fmov va.d, a\n ins va.d[1], b\n fmov vb.d, c\n ins vb.d[1], d\n"
                       " eor vr.16b, va.16b, vb.16b\n ") +
           tezga.body + "\n umov t, vr.d[0]\n umov u, vr.d[1]\n eor r, t, u, ror #17\n    }\n}\n";
}
std::string vector_program(const Tezga& tezga, const std::vector<std::array<uint64_t, 3>>& inputs) {
    std::string source = vector_kernel(tezga) + "func main() -> Int {\n    var digest: u64 = 0\n";
    for (size_t i = 0; i + 1 < inputs.size(); ++i) {
        source += "    unsafe { digest = (digest &* 0x100000001b3) ^ kafa(" +
                  std::to_string(inputs[i][0]) + ", " + std::to_string(inputs[i][1]) + ", " +
                  std::to_string(inputs[i][2]) + ", " + std::to_string(inputs[i + 1][0]) + ") }\n";
    }
    return source + "    print(digest)\n    return 0\n}\n";
}
// Memory forms work on a 64-byte tray; `p` points at its start and the result folds it.
const Tezga tepsije[] = {
    {"ld1-st1", "ld1 {va.16b}, [p]\n add t, p, #24\n ld1 {vb.8b}, [t]\n add va.16b, va.16b, "
                "vb.16b\n add t, p, #40\n st1 {va.16b}, [t]\n add t, p, #8\n st1 {vb.8b}, [t]"},
    {"ld1-post", "mov t, p\n ld1 {va.16b}, [t], #16\n ld1 {vb.8h}, [t], #16\n eor va.16b, va.16b, "
                 "vb.16b\n st1 {va.4s}, [t], #16\n mov u, #8\n st1 {vb.8b}, [t], u"},
    {"ld1-lane", "ld1 {va.16b}, [p]\n add t, p, #33\n ld1 {va.s}[2], [t]\n add t, p, #1\n ld1 "
                 "{va.b}[15], [t]\n add t, p, #16\n st1 {va.16b}, [t]\n add t, p, #50\n st1 "
                 "{va.h}[3], [t]\n add t, p, #56\n st1 {va.d}[1], [t]"},
    {"ld1r", "add t, p, #6\n ld1r {va.8h}, [t]\n add t, p, #1\n ld1r {vb.16b}, [t]\n add va.16b, "
             "va.16b, vb.16b\n add t, p, #30\n st1 {va.16b}, [t]\n add t, p, #9\n ld1r {vb.2d}, "
             "[t]\n add t, p, #46\n st1 {vb.16b}, [t]"},
    {"structures", "ld2 {p0.8b, p1.8b}, [p]\n add t, p, #16\n ld3 {p1.4h, p2.4h, p3.4h}, [t]\n add "
                   "t, p, #32\n st4 {p0.8b, p1.8b, p2.8b, p3.8b}, [t]\n st2 {p2.2s, p3.2s}, [p]"},
    {"structure-lanes",
     "ld1 {p0.16b}, [p]\n add t, p, #16\n ld1 {p1.16b}, [t]\n add t, p, #32\n ld1 {p2.16b}, [t]\n "
     "add t, p, #48\n ld1 {p3.16b}, [t]\n add t, p, #3\n st4 {p0.b, p1.b, p2.b, p3.b}[5], [t]\n "
     "add t, p, #40\n st4 {p0.h, p1.h, p2.h, p3.h}[6], [t]\n add t, p, #20\n ld2 {p2.s, p3.s}[1], "
     "[t]\n add t, p, #48\n st2 {p2.d, p3.d}[0], [t]"},
    {"ld1-list", "ld1 {p0.16b, p1.16b, p2.16b}, [p]\n eor p0.16b, p0.16b, p2.16b\n add t, p, #32\n "
                 "st1 {p0.16b, p1.16b}, [t]"},
    {"scalar",
     "ldr va.q, [p, #3]\n ldr vb.d, [p, #40]\n add va.16b, va.16b, vb.16b\n str va.q, [p, #48]\n "
     "ldr vb.s, [p, #20]\n str vb.d, [p]\n ldp va.q, vb.q, [p, #16]\n stp vb.d, va.d, [p, #8]"},
};
std::string memory_program(const Tezga& tezga) {
    std::string source =
        std::string(
            "unsafe func kafa(_ p: *mut u8) {\n    asm {\n        var va, vb: v\n        "
            "var t, u: x\n        var p0: v(\"v4\")\n        var p1: v(\"v5\")\n        var "
            "p2: v(\"v6\")\n        var p3: v(\"v7\")\n ") +
        tezga.body +
        "\n    }\n}\nfunc main() -> Int {\n    var tepsija: [u8; 64] = [0; 64]\n    var sjeme: u64 "
        "= "
        "67\n    var digest: u64 = 0\n    for _ in 0..<24 {\n        for i in 0..<64 {\n           "
        " "
        "sjeme = sjeme &* 6364136223846793005 &+ 1442695040888963407\n            tepsija[i] = "
        "u8(truncating: sjeme >> 33)\n        }\n        unsafe { kafa(&tepsija[0]) }\n        for "
        "i "
        "in 0..<64 {\n            digest = (digest &* 0x100000001b3) ^ u64(tepsija[i])\n        }\n"
        "    }\n    print(digest)\n    return 0\n}\n";
    return source;
}
}

namespace {
// Runs every form in one program, natively and interpreted, and compares the digest each
// form prints. One native launch per suite keeps the test quick and its failures few.
void compare(const std::vector<std::pair<std::string, std::string>>& forms) {
    auto renamed = [](std::string text, const std::string& from, const std::string& to) {
        for (size_t at = text.find(from); at != std::string::npos;
             at = text.find(from, at + to.size())) {
            text.replace(at, from.size(), to);
        }
        return text;
    };
    std::string source, calls;
    for (size_t i = 0; i < forms.size(); ++i) {
        auto index = std::to_string(i);
        auto one = renamed(forms[i].second, "kafa(", "kafa" + index + "(");
        source += renamed(one, "func main() -> Int", "func glavna" + index + "() -> Int");
        calls += "    let _ = glavna" + index + "()\n";
    }
    source += "func main() -> Int {\n" + calls + "    return 0\n}\n";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto interpreted = mir::interpret(c->module);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    auto native = concurrency_test::native(*c, 2);
    INFO(native.err);
    REQUIRE(native.exit_code == 0);
    std::istringstream modelled(interpreted.output), measured(native.out);
    std::string expected, actual;
    for (const auto& [name, text] : forms) {
        INFO(name);
        REQUIRE(std::getline(modelled, expected));
        REQUIRE(std::getline(measured, actual));
        CHECK(actual == expected);
    }
}
}

TEST_CASE("integer instructions mean the same natively and interpreted",
          "[asm-semantics][native]") {
    // Every form runs on fixed edge values and seeded random ones.
    std::vector<std::pair<std::string, std::string>> forms;
    for (const auto& tezga : tezge) {
        forms.push_back({tezga.name, program(tezga, samples(67))});
    }
    compare(forms);
}

TEST_CASE("vector instructions mean the same natively and interpreted", "[asm-semantics][native]") {
    std::vector<std::pair<std::string, std::string>> forms;
    for (const auto& tezga : sofre) {
        forms.push_back({tezga.name, vector_program(tezga, samples(67))});
    }
    compare(forms);
}

TEST_CASE("vector loads and stores mean the same natively and interpreted",
          "[asm-semantics][native]") {
    std::vector<std::pair<std::string, std::string>> forms;
    for (const auto& tezga : tepsije) {
        forms.push_back({tezga.name, memory_program(tezga)});
    }
    compare(forms);
}
#endif
