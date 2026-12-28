#include "hol4_support.h"
#include "yugo/support.h"
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cstring>
#include <iomanip>
#include <sstream>

#if defined(__aarch64__) && defined(__ARM_FEATURE_CRC32)
namespace {
// Read back the actual instruction at 1, including its register allocation.
// Branch targets are always local. Record the fallthrough before touching NZCV.
// Data loads/stores share a private aligned 16-byte window, never the real SP.
struct Ohrid {
    uint64_t a, b;
    uint64_t pc = 0, delta = 0, rd = 0, second = 0, base = 0, link = 0, flags = 0;
    alignas(16) uint64_t memory[2] = {0xfedcba988765fedc, 0x1020304050607080};
};
static_assert(offsetof(Ohrid, memory) == 80);
void record(std::ostream& out, const char* instruction, const Ohrid& s) {
    uint64_t code;
    std::memcpy(&code, reinterpret_cast<const void*>(s.pc), sizeof(code));
    out << std::hex << std::setfill('0') << std::setw(8) << uint32_t(code);
    for (uint64_t value :
         {s.pc, code, s.a, s.b, reinterpret_cast<uint64_t>(s.memory), s.delta, s.rd, s.second,
          s.base, s.link, s.flags >> 28, s.memory[0], s.memory[1]}) {
        out << ' ' << value;
    }
    out << ' ' << instruction << '\n';
}

#define SAMPLE(instruction, left, right)                                                           \
    do {                                                                                           \
        Ohrid ohrid{left, right};                                                                  \
        asm volatile("ldp x17, x16, [%0]\n"                                                        \
                     "mov x15, #67\nmov x14, #37\nadd x13, %0, #80\nmov x9, xzr\n"                 \
                     "adr x11, 1f\nadr x12, 3f\nmov x30, x12\nmov x10, #8\ncmp xzr, xzr\n"         \
                     ".p2align 3\n1: " instruction "\n"                                            \
                     "mov x10, #4\n3: mrs x9, nzcv\n"                                              \
                     "stp x11, x10, [%0, #16]\nstp x15, x14, [%0, #32]\n"                          \
                     "stp x13, x30, [%0, #48]\nstr x9, [%0, #64]\n"                                \
                     :                                                                             \
                     : "r"(&ohrid)                                                                 \
                     : "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x30", "cc",  \
                       "memory");                                                                  \
        record(out, instruction, ohrid);                                                           \
    } while (false)

#define RUN(instruction) SAMPLE(instruction, 0x83571bdf80123456ULL, 0x125a839b00000007ULL)
#define BOTH(op)                                                                                   \
    RUN(op " w15, w17, w16");                                                                      \
    RUN(op " x15, x17, x16")
#define ARITH(op)                                                                                  \
    BOTH(op);                                                                                      \
    RUN(op " w15, w17, w16, sxtb #1");                                                             \
    RUN(op " x15, x17, w16, uxtw #2");                                                             \
    RUN(op " w15, w17, #67");                                                                      \
    RUN(op " x15, x17, #67")
#define LOGIC(op)                                                                                  \
    BOTH(op);                                                                                      \
    RUN(op " w15, w17, #0xff00");                                                                  \
    RUN(op " x15, x17, #0xff00")
#define ACCESS(prefix, suffix)                                                                     \
    RUN(prefix "ur" suffix ", [x13]");                                                             \
    RUN(prefix "r" suffix ", [x13], #8");                                                          \
    RUN(prefix "r" suffix ", [x13, #8]");                                                          \
    RUN(prefix "r" suffix ", [x13, x9]")

void varna_samples(std::ostream& out) {
    for (uint64_t a :
         std::array<uint64_t, 8>{0, 1, 67, 0x80000000, 0xffffffff, 0x8000000000000000ULL,
                                 0xf0000000fffff000ULL, UINT64_MAX}) {
        SAMPLE("clz x15, x17", a, 0);
        SAMPLE("cls x15, x17", a, 0);
        SAMPLE("clz w15, w17", a, 0);
        SAMPLE("cls w15, w17", a, 0);
    }
    RUN("adr x15, 3f");
    ARITH("add");
    ARITH("adds");
    ARITH("sub");
    ARITH("subs");
    BOTH("adc");
    BOTH("adcs");
    BOTH("sbc");
    BOTH("sbcs");
    LOGIC("and");
    LOGIC("ands");
    LOGIC("orr");
    LOGIC("eor");
    BOTH("bic");
    BOTH("bics");
    BOTH("orn");
    BOTH("eon");
    BOTH("lsl");
    BOTH("lsr");
    BOTH("asr");
    BOTH("ror");
    RUN("movz w15, #13");
    RUN("movn w15, #13");
    RUN("movk w15, #13, lsl #16");
    RUN("movz x15, #13");
    RUN("movn x15, #13");
    RUN("movk x15, #13, lsl #48");
    RUN("sbfm w15, w17, #4, #15");
    RUN("ubfm w15, w17, #4, #15");
    RUN("bfm w15, w17, #4, #15");
    RUN("sbfm x15, x17, #4, #15");
    RUN("ubfm x15, x17, #4, #15");
    RUN("bfm x15, x17, #4, #15");
    RUN("ccmp w17, #3, #5, eq");
    RUN("ccmp x17, #3, #5, eq");
    RUN("ccmn w17, #3, #5, eq");
    RUN("ccmn x17, #3, #5, eq");
    RUN("ccmp w17, w16, #5, ne");
    RUN("ccmp x17, x16, #5, ne");
    RUN("ccmn w17, w16, #5, ne");
    RUN("ccmn x17, x16, #5, ne");
    RUN("csel w15, w17, w16, eq");
    RUN("csel x15, x17, x16, eq");
    RUN("csinc x15, x17, x16, ne");
    RUN("csinv x15, x17, x16, ne");
    RUN("csneg x15, x17, x16, ne");
    RUN("extr w15, w17, w16, #11");
    RUN("extr x15, x17, x16, #11");
    BOTH("sdiv");
    BOTH("udiv");
    RUN("madd w15, w17, w16, w14");
    RUN("madd x15, x17, x16, x14");
    RUN("msub w15, w17, w16, w14");
    RUN("msub x15, x17, x16, x14");
    RUN("smaddl x15, w17, w16, x14");
    RUN("umaddl x15, w17, w16, x14");
    RUN("smsubl x15, w17, w16, x14");
    RUN("umsubl x15, w17, w16, x14");
    RUN("smulh x15, x17, x16");
    RUN("umulh x15, x17, x16");
    RUN("rev w15, w17");
    RUN("rev x15, x17");
    RUN("rev32 x15, x17");
    RUN("rev16 w15, w17");
    RUN("rev16 x15, x17");
    RUN("rbit w15, w17");
    RUN("rbit x15, x17");
    RUN("crc32b w15, w17, w16");
    RUN("crc32cb w15, w17, w16");
    RUN("crc32h w15, w17, w16");
    RUN("crc32ch w15, w17, w16");
    RUN("crc32w w15, w17, w16");
    RUN("crc32cw w15, w17, w16");
    RUN("crc32x w15, w17, x16");
    RUN("crc32cx w15, w17, x16");
    RUN("b.eq 3f");
    RUN("b.ne 3f");
    RUN("b 3f");
    RUN("bl 3f");
    RUN("br x12");
    RUN("blr x12");
    RUN("ret");
    RUN("cbz w17, 3f");
    RUN("cbnz w17, 3f");
    RUN("cbz x17, 3f");
    RUN("cbnz x17, 3f");
    RUN("tbz w17, #1, 3f");
    RUN("tbnz w17, #1, 3f");
    RUN("tbz x17, #63, 3f");
    RUN("tbnz x17, #63, 3f");
    ACCESS("ld", "b w15");
    ACCESS("ld", "h w15");
    ACCESS("ld", " w15");
    ACCESS("ld", " x15");
    ACCESS("ld", "sb w15");
    ACCESS("ld", "sh w15");
    ACCESS("ld", "sb x15");
    ACCESS("ld", "sh x15");
    ACCESS("ld", "sw x15");
    ACCESS("st", "b w15");
    ACCESS("st", "h w15");
    ACCESS("st", " w15");
    ACCESS("st", " x15");
    RUN("ldr w15, 1b");
    RUN("ldrsw x15, 1b");
    RUN("ldr x15, 1b");
    RUN("ldp w15, w14, [x13]");
    RUN("ldp w15, w14, [x13], #8");
    RUN("ldpsw x15, x14, [x13]");
    RUN("ldpsw x15, x14, [x13], #8");
    RUN("stp w15, w14, [x13]");
    RUN("stp w15, w14, [x13], #8");
    RUN("ldp x15, x14, [x13]");
    RUN("ldp x15, x14, [x13], #16");
    RUN("stp x15, x14, [x13]");
    RUN("stp x15, x14, [x13], #16");
    RUN("nop");
}
#undef ACCESS
#undef LOGIC
#undef ARITH
#undef BOTH
#undef RUN
#undef SAMPLE
} // namespace
#endif

TEST_CASE("ARMv8 step theorems match native instructions", "[hol4][arm8-cpu]") {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRC32)
    using namespace yugo;
    auto holmake = hol4_test_tool();
    if (!holmake) {
        SKIP("Set YUGO_TEST_HOL4 to the prepared ARMv8 Holmake");
    }
    auto hol = std::filesystem::absolute(*holmake).parent_path() / "hol";
    TempDirectory varna;
    std::ostringstream samples;
    varna_samples(samples);
    std::string error;
    REQUIRE(write_file(varna.path() / "samples.txt", samples.str(), error));
    REQUIRE(write_file(varna.path() / "Holmakefile",
                       "INCLUDES = $(HOLDIR)/examples/l3-machine-code/arm8/step\n"
                       "HOLHEAP = $(HOLDIR)/examples/l3-machine-code/arm8/step/arm8-heap\n",
                       error));
    const auto tests = std::filesystem::path(__FILE__).parent_path();
    std::filesystem::copy_file(tests / "fixtures/hol4/Arm8Cpu.sml", varna.path() / "Arm8Cpu.sml");
    std::filesystem::copy_file(tests.parent_path() / "hol4/YugoArm8Counts.sml",
                               varna.path() / "YugoArm8Counts.sml");
    REQUIRE(write_file(varna.path() / "Check.sml", R"(
val _ = PolyML.print_depth 0;
val _ = load "arm8Lib";
val _ = load "arm8_stepLib";
val _ = use "Arm8Cpu.sml";
val _ = use "YugoArm8Counts.sml";
val _ = compare_all "samples.txt";
val _ = OS.Process.exit OS.Process.success;
)",
                       error));
    ProcessOptions options;
    options.directory = varna.path();
    options.timeout_milliseconds = 1800000;
    auto result = run_process({hol.string(), "--quiet", "--noconfig", "Check.sml"}, options);
    INFO(result.out + result.err);
    REQUIRE(result.ok());
    REQUIRE(result.out.find("CPU PASS ") != std::string::npos);
#else
    SKIP("Native model comparison requires an ARM64 target with CRC32");
#endif
}
