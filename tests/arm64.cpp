#include "asm_support.h"
#include "yugo/cfg/arm64_evaluation.h"
#include <bit>
#include <sstream>

using namespace yugo;
using namespace yugo::asm_test;
namespace model = yugo::cfg::arm64;

namespace {
std::array<model::AesState, 11> expand_key(const model::AesState& key) {
    const auto& sbox = model::aes_tables().sbox;
    std::array<model::AesState, 11> keys{};
    keys[0] = key;
    uint8_t rcon = 1;
    for (size_t round = 1; round < 11; ++round) {
        const auto& previous = keys[round - 1];
        auto& next = keys[round];
        uint8_t word[4] = {sbox[previous[13]], sbox[previous[14]], sbox[previous[15]],
                           sbox[previous[12]]};
        word[0] ^= rcon;
        rcon = model::gf_multiply(rcon, 2);
        for (size_t i = 0; i < 16; ++i) {
            next[i] = previous[i] ^ (i < 4 ? word[i] : next[i - 4]);
        }
    }
    return keys;
}
model::AesState state_of(std::initializer_list<uint8_t> bytes) {
    model::AesState state{};
    std::copy(bytes.begin(), bytes.end(), state.begin());
    return state;
}
[[maybe_unused]] std::string vector_literal(const model::AesState& state) {
    std::string text = "[";
    for (size_t i = 0; i < 16; ++i) {
        text += (i ? ", " : "") + std::to_string(state[i]);
    }
    return text + "]";
}
}

TEST_CASE("arm64 models match published values", "[arm64]") {
    auto crc = [](bool castagnoli) {
        uint32_t value = ~0u;
        for (char c : std::string("123456789")) {
            value = model::crc32(value, static_cast<uint8_t>(c), 1, castagnoli);
        }
        return ~value;
    };
    CHECK(crc(false) == 0xCBF43926u);
    CHECK(crc(true) == 0xE3069283u);
    CHECK(model::crc32(67, 0x0807060504030201ull, 8, false) ==
          model::crc32(model::crc32(67, 0x04030201, 4, false), 0x08070605, 4, false));

    auto key = state_of({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15});
    auto plain = state_of({0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb,
                           0xcc, 0xdd, 0xee, 0xff});
    auto expected = state_of({0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7,
                              0x80, 0x70, 0xb4, 0xc5, 0x5a});
    auto keys = expand_key(key);
    auto state = plain;
    for (size_t round = 0; round < 9; ++round) {
        state = model::aes_mix_columns(model::aes_round(state, keys[round], false), false);
    }
    state = model::aes_round(state, keys[9], false);
    for (size_t i = 0; i < 16; ++i) {
        state[i] ^= keys[10][i];
    }
    CHECK(state == expected);
    // The equivalent inverse cipher: AESD with the last key, then AESIMC and AESD with the
    // InvMixColumns of each middle key, then the first key.
    state = model::aes_round(state, keys[10], true);
    for (size_t round = 9; round >= 1; --round) {
        state = model::aes_round(model::aes_mix_columns(state, true),
                                 model::aes_mix_columns(keys[round], true), true);
    }
    for (size_t i = 0; i < 16; ++i) {
        state[i] ^= keys[0][i];
    }
    CHECK(state == plain);

    CHECK(model::polynomial_multiply(3, 3) == std::array<uint64_t, 2>{5, 0});
    CHECK(model::polynomial_multiply(uint64_t{1} << 63, 2) == std::array<uint64_t, 2>{0, 1});

    auto recip = [](float x) {
        return model::reciprocal_estimate(std::bit_cast<uint32_t>(x), false);
    };
    auto rsqrt = [](float x) {
        return model::reciprocal_sqrt_estimate(std::bit_cast<uint32_t>(x), false);
    };
    CHECK(recip(1.0f) == 0x3F7F8000u);
    CHECK(recip(2.0f) == 0x3EFF8000u);
    CHECK(rsqrt(1.0f) == 0x3F7F8000u);
    CHECK(rsqrt(2.0f) == 0x3F348000u);
    CHECK(recip(0.0f) == 0x7F800000u);
    CHECK(recip(-0.0f) == 0xFF800000u);
    CHECK(model::reciprocal_estimate(0x7F800000u, false) == 0);
    CHECK(model::reciprocal_estimate(0x00000001u, false) == 0x7F800000u);
    CHECK(model::reciprocal_estimate(0x7F800001u, false) == 0x7FC00001u);
    CHECK(rsqrt(-1.0f) == 0x7FC00000u);
    CHECK(model::reciprocal_sqrt_estimate(0x7F800000u, false) == 0);
    CHECK(model::reciprocal_estimate(std::bit_cast<uint64_t>(1.0), true) ==
          std::bit_cast<uint64_t>(0.998046875));

    CHECK(model::rounding_doubling_high_multiply(0x4000, 0x4000, 16) == 0x2000);
    CHECK(model::rounding_doubling_high_multiply(0x8000, 0x8000, 16) == 0x7FFF);
    CHECK(model::rounding_doubling_high_multiply(0x80000000, 0x80000000, 32) == 0x7FFFFFFF);
}

namespace {
[[maybe_unused]] std::string comparison_program(bool i8mm) {
    std::string source = R"(import arm64
import core
import simd

struct Rng {
    var state: u64
}
func next(_ rng: inout Rng) -> u64 {
    rng.state = rng.state &* 6364136223846793005 &+ 1442695040888963407
    return rng.state >> 11
}
func bytes16(_ rng: inout Rng) -> simd.Vector<u8, 16> {
    var v: simd.Vector<u8, 16> = [0; 16]
    for i in 0..<16 { v.lanes[i] = u8(truncating: next(&rng)) }
    return v
}
func signed16(_ rng: inout Rng) -> simd.Vector<i8, 16> {
    var v: simd.Vector<i8, 16> = [0; 16]
    for i in 0..<16 { v.lanes[i] = i8(truncating: next(&rng)) }
    return v
}
func signed8(_ rng: inout Rng) -> simd.Vector<i8, 8> {
    var v: simd.Vector<i8, 8> = [0; 8]
    for i in 0..<8 { v.lanes[i] = i8(truncating: next(&rng)) }
    return v
}
func show16(_ v: simd.Vector<u8, 16>) { for i in 0..<16 { print(v.lanes[i]) } }
func show_words(_ v: simd.Vector<i32, 4>) { for i in 0..<4 { print(v.lanes[i]) } }

@target_features(.crc)
func izmir_crc(_ rng: inout Rng) {
    var a: u32 = 67
    var c: u32 = 67
    for _ in 0..<40 {
        let word = next(&rng)
        a = arm64.crc32(a, u8(truncating: word))
        a = arm64.crc32(a, u16(truncating: word))
        a = arm64.crc32(a, u32(truncating: word))
        a = arm64.crc32(a, word)
        c = arm64.crc32c(c, u8(truncating: word))
        c = arm64.crc32c(c, u16(truncating: word))
        c = arm64.crc32c(c, u32(truncating: word))
        c = arm64.crc32c(c, word)
        print(a)
        print(c)
    }
}

@target_features(.dotprod)
func sarajevo_dot(_ rng: inout Rng) {
    for _ in 0..<20 {
        var acc: simd.Vector<i32, 4> = [0; 4]
        for i in 0..<4 { acc.lanes[i] = i32(truncating: next(&rng)) }
        let a = signed16(&rng)
        let b = signed16(&rng)
        show_words(arm64.sdot(acc, a, b))
        let half: simd.Vector<i32, 2> = [acc.lanes[0], acc.lanes[1]]
        let r = arm64.sdot(half, signed8(&rng), signed8(&rng))
        print(r.lanes[0])
        print(r.lanes[1])
        var uacc: simd.Vector<u32, 4> = [0; 4]
        for i in 0..<4 { uacc.lanes[i] = u32(truncating: next(&rng)) }
        let u = arm64.udot(uacc, bytes16(&rng), bytes16(&rng))
        for i in 0..<4 { print(u.lanes[i]) }
    }
}

func tbl_and_rounding(_ rng: inout Rng) {
    for _ in 0..<20 {
        let table = bytes16(&rng)
        var indices = bytes16(&rng)
        for i in 0..<16 { indices.lanes[i] = indices.lanes[i] % 24 }
        show16(arm64.tbl(table, indices))
        show16(arm64.tbx(bytes16(&rng), table, indices))
        let narrow: simd.Vector<u8, 8> = [indices.lanes[0], indices.lanes[1], 17, 3, 15, 16, 255, 0]
        let looked = arm64.tbl(table, narrow)
        for i in 0..<8 { print(looked.lanes[i]) }
        var h: simd.Vector<i16, 8> = [i16.min_value, i16.min_value, 16384, -1, 32767, 1, 0, 12345]
        var k: simd.Vector<i16, 8> = [i16.min_value, 32767, 16384, -1, 32767, i16.min_value, 99, -21553]
        for i in 6..<8 { h.lanes[i] = i16(truncating: next(&rng)); k.lanes[i] = i16(truncating: next(&rng)) }
        let product = arm64.sqrdmulh(h, k)
        for i in 0..<8 { print(product.lanes[i]) }
        let hw: simd.Vector<i16, 4> = [h.lanes[0], h.lanes[6], h.lanes[7], -2]
        let kw: simd.Vector<i16, 4> = [k.lanes[0], k.lanes[6], k.lanes[7], 3]
        let short = arm64.sqrdmulh(hw, kw)
        for i in 0..<4 { print(short.lanes[i]) }
        var w: simd.Vector<i32, 4> = [i32.min_value, 1073741824, -1, 0]
        var v: simd.Vector<i32, 4> = [i32.min_value, 1073741824, -1, 0]
        w.lanes[3] = i32(truncating: next(&rng))
        v.lanes[3] = i32(truncating: next(&rng))
        let words = arm64.sqrdmulh(w, v)
        for i in 0..<4 { print(words.lanes[i]) }
        let wp: simd.Vector<i32, 2> = [w.lanes[3], 7]
        let vp: simd.Vector<i32, 2> = [v.lanes[3], -9]
        let pair = arm64.sqrdmulh(wp, vp)
        print(pair.lanes[0])
        print(pair.lanes[1])
    }
}

func estimates(_ rng: inout Rng) {
    let singles: [u32; 16] = [0, 0x80000000, 1, 0x001FFFFF, 0x00200000, 0x00400000, 0x007FFFFF,
                              0x7F7FFFFF, 0x7F800000, 0xFF800000, 0x7F800001, 0x7FC00067,
                              0x3F800000, 0x40000000, 0xBF800000, 0x00800000]
    for i in 0..<16 {
        let x = core.f32_from_bits(singles[i])
        print(core.bit_pattern32(arm64.frecpe(x)))
        print(core.bit_pattern32(arm64.frsqrte(x)))
    }
    let doubles: [u64; 10] = [0, 0x8000000000000000, 1, 0x0003FFFFFFFFFFFF, 0x0004000000000000,
                              0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0x7FF0000000000067,
                              0x3FF0000000000000, 0xC000000000000000]
    for i in 0..<10 {
        let x = core.f64_from_bits(doubles[i])
        print(core.bit_pattern(arm64.frecpe(x)))
        print(core.bit_pattern(arm64.frsqrte(x)))
    }
    for _ in 0..<200 {
        let bits = next(&rng)
        let x = core.f32_from_bits(u32(truncating: bits))
        print(core.bit_pattern32(arm64.frecpe(x)))
        print(core.bit_pattern32(arm64.frsqrte(x)))
        let d = core.f64_from_bits(bits &* 2654435761)
        print(core.bit_pattern(arm64.frecpe(d)))
        print(core.bit_pattern(arm64.frsqrte(d)))
        let lanes: simd.Vector<f32, 4> = [x, core.f32_from_bits(u32(truncating: bits >> 7)),
                                          1.5, -0.25]
        let rv = arm64.frecpe(lanes)
        let sv = arm64.frsqrte(lanes)
        for i in 0..<4 {
            print(core.bit_pattern32(rv.lanes[i]))
            print(core.bit_pattern32(sv.lanes[i]))
        }
        let pair: simd.Vector<f64, 2> = [d, 3.0]
        let dv = arm64.frsqrte(pair)
        print(core.bit_pattern(dv.lanes[0]))
        print(core.bit_pattern(dv.lanes[1]))
    }
}

@target_features(.aes)
func ankara_aes(_ rng: inout Rng) {
    for _ in 0..<20 {
        let state = bytes16(&rng)
        let key = bytes16(&rng)
        show16(arm64.aese(state, key))
        show16(arm64.aesd(state, key))
        show16(arm64.aesmc(state))
        show16(arm64.aesimc(state))
        let product = arm64.pmull(next(&rng) &* 3, next(&rng) &* 5)
        print(product.lanes[0])
        print(product.lanes[1])
    }
}
)";
    if (i8mm) {
        source += R"(
@target_features(.i8mm)
func pirot_i8mm(_ rng: inout Rng) {
    for _ in 0..<20 {
        var acc: simd.Vector<i32, 4> = [0; 4]
        for i in 0..<4 { acc.lanes[i] = i32(truncating: next(&rng)) }
        show_words(arm64.usdot(acc, bytes16(&rng), signed16(&rng)))
        show_words(arm64.smmla(acc, signed16(&rng), signed16(&rng)))
        show_words(arm64.usmmla(acc, bytes16(&rng), signed16(&rng)))
        var uacc: simd.Vector<u32, 4> = [0; 4]
        for i in 0..<4 { uacc.lanes[i] = u32(truncating: next(&rng)) }
        let u = arm64.ummla(uacc, bytes16(&rng), bytes16(&rng))
        for i in 0..<4 { print(u.lanes[i]) }
    }
}
)";
    }
    source += R"(
func main() -> Int {
    var rng = Rng(state: 67)
    izmir_crc(&rng)
    sarajevo_dot(&rng)
    tbl_and_rounding(&rng)
    estimates(&rng)
    ankara_aes(&rng)
)";
    source += i8mm ? "    pirot_i8mm(&rng)\n" : "";
    source += "    return 67\n}\n";
    return source;
}
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("arm64 instructions agree in the interpreter and natively",
          "[arm64][native]") {
    // The i8mm instructions run where the host has them (M2 and later); the build asks for
    // the feature so the interpreter and native code take the same path.
    bool i8mm = host_reports("hw.optional.arm.FEAT_I8MM");
    auto source = comparison_program(i8mm);
    auto c = compile(source, {"arm64-macos", i8mm ? "+i8mm" : ""});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto interpreted = mir::interpret(c->module, {}, 200000000);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    for (auto optimization : {0u, 2u}) {
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
        if (run.out != interpreted.output) {
            std::istringstream native(run.out), modeled(interpreted.output);
            std::string a, b;
            size_t line = 0;
            while (std::getline(native, a) && std::getline(modeled, b) && a == b) {
                ++line;
            }
            INFO("O" << optimization << " line " << line << ": native " << a << ", interpreter "
                     << b);
            CHECK(run.out == interpreted.output);
        }
    }
    auto ir = concurrency_test::llvm_ir(*c, 0);
    for (auto name : {"llvm.aarch64.crc32b", "llvm.aarch64.crc32cx", "llvm.aarch64.neon.sdot",
                      "llvm.aarch64.neon.udot", "llvm.aarch64.neon.tbl1", "llvm.aarch64.neon.tbx1",
                      "llvm.aarch64.neon.sqrdmulh", "llvm.aarch64.neon.frecpe",
                      "llvm.aarch64.neon.frsqrte", "llvm.aarch64.crypto.aese",
                      "llvm.aarch64.crypto.aesimc", "llvm.aarch64.neon.pmull64"}) {
        INFO(name);
        CHECK(ir.find(name) != std::string::npos);
    }
}

TEST_CASE("AES-128 through arm64 rounds matches FIPS-197", "[arm64][native]") {
    auto keys = expand_key(state_of({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}));
    std::string source = "import arm64\nimport simd\n";
    source += "@target_features(.aes)\nfunc bosphorus() -> Int {\n";
    source += "    let keys: [simd.Vector<u8, 16>; 11] = [";
    for (size_t i = 0; i < 11; ++i) {
        source += (i ? ", " : "") + vector_literal(keys[i]);
    }
    source += R"(]
    let plain: simd.Vector<u8, 16> = [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99,
                                      0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]
    var state = plain
    for round in 0..<9 { state = arm64.aesmc(arm64.aese(state, keys[round])) }
    state = arm64.aese(state, keys[9]) ^ keys[10]
    let expected: simd.Vector<u8, 16> = [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8,
                                         0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a]
    var same = 0
    for i in 0..<16 { if state.lanes[i] == expected.lanes[i] { same += 1 } }
    state = arm64.aesd(state, keys[10])
    var round = 9
    while round > 0 {
        state = arm64.aesd(arm64.aesimc(state), arm64.aesimc(keys[round]))
        round -= 1
    }
    state = state ^ keys[0]
    for i in 0..<16 { if state.lanes[i] == plain.lanes[i] { same += 1 } }
    return same + 35
}
func main() -> Int { return bosphorus() }
)";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    for (auto optimization : {0u, 2u}) {
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
    }
}

TEST_CASE("the virtual counter advances", "[arm64][native]") {
    const std::string source = R"(import arm64
func main() -> Int {
    unsafe {
        arm64.isb()
        let kotor = arm64.virtual_counter()
        var ulcinj = kotor
        var reads = 0
        while ulcinj == kotor && reads < 100000000 {
            arm64.isb()
            ulcinj = arm64.virtual_counter()
            reads += 1
        }
        if ulcinj <= kotor || arm64.counter_frequency() == 0 { return 1 }
        return 67
    }
}
)";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (auto optimization : {0u, 2u}) {
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
    }
}
#endif

TEST_CASE("arm64 instructions check shapes, features and the target", "[arm64][diagnostics]") {
    auto shapes = errors(R"(import arm64
import simd
@target_features(.dotprod)
func trebinje() -> Int {
    let acc: simd.Vector<i32, 3> = [0; 3]
    let a: simd.Vector<i8, 12> = [0; 12]
    return Int(arm64.sdot(acc, a, a).lanes[0])
}
func main() -> Int { return trebinje() }
)");
    CHECK(has_error(shapes, "E0250"));
    auto features = errors(R"(import arm64
import simd
func main() -> Int {
    let acc: simd.Vector<i32, 4> = [0; 4]
    let a: simd.Vector<u8, 16> = [0; 16]
    let b: simd.Vector<i8, 16> = [0; 16]
    return Int(arm64.usdot(acc, a, b).lanes[0])
}
)");
    CHECK(features == Codes{{"E0831", "arm64.usdot(acc, a, b)"}});
    auto primitive = errors(R"(import builtin
func main() -> Int {
    return Int(builtin.raw_arm64_crc32<u8>(0, 67))
}
)",
                            {"arm64-linux", ""});
    CHECK(primitive == Codes{{"E0831", "builtin.raw_arm64_crc32<u8>(0, 67)"}});
    CHECK(errors("import builtin\nfunc main() -> Int {\n"
                 "    return Int(builtin.raw_arm64_crc32<u8>(0, 67))\n}\n",
                 {"arm64-linux", "+crc"})
              .empty());
    auto other = errors("import builtin\nfunc main() -> Int {\n"
                        "    return Int(builtin.raw_arm64_crc32<u8>(0, 67))\n}\n",
                        {"x86_64-linux", ""});
    CHECK(other == Codes{{"E0833", "builtin.raw_arm64_crc32<u8>(0, 67)"}});
    auto portable = compile(R"(import arm64
import target
func main() -> Int {
    const if target.is_arm64 {
        return 1
    } else {
        if arm64.is_supported(.dotprod) { return 1 }
        return 67
    }
}
)",
                            {"x86_64-linux", ""});
    INFO(portable->diagnostics.render_text(portable->sources));
    CHECK(portable->ok());
    CHECK(has_error(errors(R"(import arm64
const ohrid = arm64.counter_frequency()
func main() -> Int { return 67 }
)"),
                    "E0350"));
}

TEST_CASE("the verifier rejects arm64 instructions LLVM could not select",
          "[arm64][mir][hardening]") {
    const std::string source = R"(import arm64
@target_features(.crc)
func nis(_ x: u8) -> u32 { return arm64.crc32(67, x) }
func main() -> Int { return Int(nis(3)) }
)";
    auto c = compile(source, {"arm64-linux", "+crc"});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto rejected = [](mir::Module module) {
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
    };
    size_t function = 0, instruction = 0, block = 0;
    for (size_t f = 1; f < c->module.functions.size(); ++f) {
        for (size_t b = 0; b < c->module.functions[f].blocks.size(); ++b) {
            const auto& instructions = c->module.functions[f].blocks[b].instructions;
            for (size_t i = 0; i < instructions.size(); ++i) {
                if (instructions[i].op == mir::Op::Raw &&
                    instructions[i].raw == cfg::RawOp::Arm64Crc32) {
                    function = f;
                    block = b;
                    instruction = i;
                }
            }
        }
    }
    REQUIRE(function);
    SECTION("without the feature") {
        auto module = c->module;
        module.functions[function].cpu_features = {};
        module.target.cpu_feature_request.clear();
        module.target.cpu_features = {};
        rejected(std::move(module));
    }
    SECTION("signed data") {
        auto module = c->module;
        module.functions[function].blocks[block].instructions[instruction].element_type = {
            mir::builtin(mir::Builtin::I8).value};
        rejected(std::move(module));
    }
}
