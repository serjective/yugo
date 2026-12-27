#include "concurrency_support.h"
#include <bit>
#include <sstream>

using namespace yugo;
namespace {
struct Width {
    const char* name;
    unsigned bits;
    bool is_signed;
};
constexpr Width widths[] = {{"i8", 8, true},    {"u8", 8, false},  {"i16", 16, true},
                            {"u16", 16, false}, {"i32", 32, true}, {"u32", 32, false},
                            {"i64", 64, true},  {"u64", 64, false}};
uint64_t mask(unsigned bits) {
    return bits == 64 ? UINT64_MAX : (uint64_t{1} << bits) - 1;
}
std::string decimal(uint64_t pattern, const Width& width) {
    pattern &= mask(width.bits);
    if (width.is_signed && (pattern >> (width.bits - 1)) & 1) {
        return "-" + std::to_string((~pattern & mask(width.bits)) + 1);
    }
    return std::to_string(pattern);
}
uint64_t rotate(uint64_t value, int64_t amount, unsigned bits, bool left) {
    auto shift = static_cast<unsigned>(static_cast<uint64_t>(amount) & (bits - 1));
    if (!shift) {
        return value;
    }
    auto result = left ? (value << shift) | (value >> (bits - shift))
                       : (value >> shift) | (value << (bits - shift));
    return result & mask(bits);
}
} // namespace

TEST_CASE("bit operations match a reference on every integer width",
          "[numeric-generics][bits][native]") {
    std::ostringstream source, expected;
    source << "import core\nfunc main() -> Int {\n";
    const int64_t amounts[] = {0, 3, 8, -3, 69};
    size_t index = 0;
    for (const auto& width : widths) {
        auto top = uint64_t{1} << (width.bits - 1);
        const uint64_t patterns[] = {
            0, 1, 67, mask(width.bits), top, 0x5A3C'9F10'0E4D'7B21 & mask(width.bits), top | 1};
        for (auto pattern : patterns) {
            pattern &= mask(width.bits);
            auto name = "sarajevo" + std::to_string(index++);
            source << "    let " << name << ": " << width.name << " = " << decimal(pattern, width)
                   << "\n";
            auto show = [&](const std::string& call) {
                source << "    print(core." << call << ")\n";
            };
            show("count_ones(" + name + ")");
            expected << std::popcount(pattern) << "\n";
            show("leading_zeros(" + name + ")");
            expected << (pattern ? std::countl_zero(pattern) - (64 - width.bits) : width.bits)
                     << "\n";
            show("trailing_zeros(" + name + ")");
            expected << (pattern ? std::countr_zero(pattern) : int(width.bits)) << "\n";
            show("reverse_bits(" + name + ")");
            uint64_t varna = 0;
            for (unsigned k = 0; k < width.bits; ++k) {
                varna = (varna << 1) | ((pattern >> k) & 1);
            }
            expected << decimal(varna, width) << "\n";
            show("byte_swap(" + name + ")");
            expected << decimal(__builtin_bswap64(pattern) >> (64 - width.bits), width) << "\n";
            for (auto amount : amounts) {
                auto spelled =
                    amount < 0 ? "0 - " + std::to_string(-amount) : std::to_string(amount);
                show("rotate_left(" + name + ", by: " + spelled + ")");
                expected << decimal(rotate(pattern, amount, width.bits, true), width) << "\n";
                show("rotate_right(" + name + ", by: " + spelled + ")");
                expected << decimal(rotate(pattern, amount, width.bits, false), width) << "\n";
            }
            show("is_power_of_two(" + name + ")");
            bool power = std::popcount(pattern) == 1 &&
                         !(width.is_signed && pattern == uint64_t{1} << (width.bits - 1));
            expected << (power ? "true" : "false") << "\n";
        }
    }
    source << "    return 67\n}\n";
    INFO(source.str());
    concurrency_test::execute(source.str(), {67, expected.str()});
}

TEST_CASE("bit operations are intrinsics, const-capable and integer-only",
          "[numeric-generics][bits]") {
    auto constant = concurrency_test::compile(R"(import core
const mostar = core.count_ones(u8(0xF0)) + core.leading_zeros(u16(1)) + core.trailing_zeros(0)
const tuzla: [Int; core.count_ones(u8(7))] = [67; 3]
func main() -> Int {
    return mostar - 83 + tuzla[2] + Int(core.rotate_left(u8(0x81), by: 1)) - 3
}
)");
    INFO(constant->diagnostics.render_text(constant->sources));
    REQUIRE(constant->ok());
    auto run = mir::interpret(constant->module);
    INFO(run.error);
    REQUIRE(run.ok());
    CHECK(run.result == 67);

#ifdef YUGO_HAS_LLVM
    auto intrinsics = concurrency_test::compile(R"(import core
func bursa(_ x: u32, _ n: Int) -> Int { return core.count_ones(x) + core.leading_zeros(x) }
func edirne(_ x: UInt, _ n: Int) -> UInt { return core.rotate_left(core.byte_swap(core.reverse_bits(x)), by: n) }
func main() -> Int { return bursa(67, 1) + Int(edirne(0, 2)) }
)");
    REQUIRE(intrinsics->ok());
    auto ir = concurrency_test::llvm_ir(*intrinsics, 0);
    CHECK(ir.find("llvm.ctpop.i32") != std::string::npos);
    CHECK(ir.find("llvm.ctlz.i32") != std::string::npos);
    CHECK(ir.find("llvm.bitreverse.i64") != std::string::npos);
    CHECK(ir.find("llvm.bswap.i64") != std::string::npos);
    CHECK(ir.find("llvm.fshl.i64") != std::string::npos);
#endif

    auto floating = concurrency_test::compile("import core\nfunc main() -> Int { "
                                              "return core.count_ones(6.7) }");
    REQUIRE_FALSE(floating->ok());
    CHECK(floating->diagnostics.all()[0].code == "E0250");
    auto opaque =
        concurrency_test::compile("import builtin\nfunc izmir<T: Copyable>(_ x: T) -> Int { "
                                  "return builtin.raw_count_ones<T>(x) }");
    REQUIRE_FALSE(opaque->ok());
    CHECK(opaque->diagnostics.all()[0].code == "E0250");
    CHECK(opaque->diagnostics.all()[0].message.find("IntegerBits") != std::string::npos);
}

TEST_CASE("MIR rejects bit operations on non-integer elements", "[mir][hardening][bits]") {
    auto c = concurrency_test::compile(
        "import builtin\nfunc main() -> Int { return builtin.raw_count_ones<u8>(67) }");
    REQUIRE(c->ok());
    auto& fn = c->module.functions[c->module.main.value];
    bool changed = false;
    for (auto& block : fn.blocks) {
        for (auto& in : block.instructions) {
            if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::CountOnes) {
                in.element_type.value = mir::builtin(mir::Builtin::F64).value;
                changed = true;
            }
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    REQUIRE_FALSE(diagnostics.all().empty());
    CHECK(diagnostics.all()[0].message.find("raw operation differs") != std::string::npos);
}

TEST_CASE("Checked endian loads read unaligned integer windows", "[bits][endian][native]") {
    concurrency_test::execute(R"(import core
func main() -> Int {
    let ohrid: [u8; 10] = [0, 0x81, 2, 3, 4, 5, 6, 7, 0x83, 67]
    let nis = core.read_span(ohrid)
    assert(core.load_be<u8>(nis, at: 9) == 67)
    assert(core.load_le<i8>(nis, at: 1) == -127)
    assert(core.load_be<i16>(nis, at: 1) == -32510)
    assert(core.load_le<u16>(nis, at: 8) == 0x4383)
    assert(core.load_be<u32>(nis, at: 1) == 0x81020304)
    assert(core.load_le<i32>(nis, at: 5) == i32(truncating: u32(0x83070605)))
    assert(core.load_be<u64>(nis, at: 1) == 0x8102030405060783)
    assert(core.load_le<u64>(nis[1..<9], at: 0) == 0x8307060504030281)
    assert(core.load_le<i64>(nis, at: 1) == i64(truncating: u64(0x8307060504030281)))
    assert(core.load_le<UInt>(nis, at: 1) == UInt(truncating: u64(0x8307060504030281)))
    return 67
}
)");
}

TEST_CASE("Checked endian loads reject incomplete and invalid windows", "[bits][endian]") {
    for (const char* plovdiv_call :
         {"load_be<u64>(nis, at: 1)", "load_le<u8>(nis, at: -1)",
          "load_be<u32>(nis, at: Int.max_value)", "load_le<u16>(nis[5..<6], at: 0)"}) {
        CAPTURE(plovdiv_call);
        concurrency_test::traps(
            std::string("import core\nfunc main() -> Int { let kotor = [u8(67); 8]; "
                        "let nis = core.read_span(kotor); return Int(truncating: core.") +
                plovdiv_call + ") }",
            "integer load outside its byte span");
    }
    auto edirne = concurrency_test::compile(R"(import core
func sarajevo(_ nis: ReadSpan<u8>) -> f64 { return core.load_be<f64>(nis, at: 0) }
)");
    REQUIRE_FALSE(edirne->ok());
    CHECK(edirne->diagnostics.all()[0].code == "E0250");
}

TEST_CASE("MIR checks the result width of an endian load", "[bits][endian][mir][hardening]") {
    auto izmir = concurrency_test::compile(R"(import core
import builtin
func main() -> Int {
    let kotor = [u8(67); 8]
    return Int(builtin.raw_load_le<u16>(core.read_span(kotor), 1))
}
)");
    REQUIRE(izmir->ok());
    bool changed = false;
    for (auto& block : izmir->module.functions[izmir->module.main.value].blocks) {
        for (auto& in : block.instructions) {
            if (in.raw == cfg::RawOp::LoadLe) {
                in.element_type.value = mir::builtin(mir::Builtin::U64).value;
                changed = true;
            }
        }
    }
    REQUIRE(changed);
    Diagnostics nis_diagnostics;
    CHECK_FALSE(mir::verify(izmir->module, nis_diagnostics));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("A proven eight-byte window lowers to one unaligned load", "[bits][endian][codegen]") {
    auto kotor = concurrency_test::compile(R"(import core
import raw
@export("C")
unsafe func mostar(_ a: *u8, _ count: Int, _ at: Int) -> u64 {
    let nis = raw.read_span(a, count: count)
    if at < 0 || at > nis.count - 8 { return 0 }
    return core.load_le<u64>(nis, at: at)
}
@inline(.never)
func sarajevo(_ nis: ReadSpan<u8>) -> u64 {
    if nis.count < 9 { return 0 }
    return core.load_be<u64>(nis, at: 1)
}
func main() -> Int {
    let nis: [u8; 9] = [0,0,0,0,0,0,0,0,67]
    return Int(sarajevo(core.read_span(nis)))
}
)",
                                           true, Profile::Release);
    REQUIRE(kotor->ok());
    const auto ir = concurrency_test::llvm_ir(*kotor, 2);
    const auto mostar = concurrency_test::llvm_function_body(ir, "@mostar(");
    INFO(mostar);
    CHECK(mostar.find("_yugo_rt_trap") == std::string::npos);
    CHECK(mostar.find("load i64") != std::string::npos);
    const auto nis = concurrency_test::llvm_function_body(ir, "@yugo_Main_sarajevo_");
    INFO(nis);
    const auto load = nis.find("load i64");
    REQUIRE(load != std::string::npos);
    CHECK(nis.find("align 1", load) != std::string::npos);
    CHECK(nis.find("load i64", load + 1) == std::string::npos);
    CHECK(nis.find("br i1") == std::string::npos);
    CHECK((nis.find("llvm.bswap.i64") != std::string::npos) ==
          kotor->module.target.layout.little_endian);
}
#endif

TEST_CASE("bit field accessors lower without helper calls at O0 and O2", "[bits][codegen]") {
    for (auto profil : {Profile::Debug, Profile::Release}) {
        auto sarajevo = concurrency_test::compile(R"(import bits
@export("C", name: "sarajevo_fields")
func sarajevo_fields(_ word: u32, _ other: u64) -> u64 {
    let kind = bits.Field<8, 4>.get(word)
    let replaced = bits.Field<16, 4>.set_truncating(word, to: kind)
    let full = bits.Field<0, 64>.set(other, to: other)
    return u64(replaced) ^ full ^ u64(bits.Field<8, 4>.mask<u32>()) ^
        u64(bits.Field<16, 4>.max_value<u32>())
}
@export("C", name: "sarajevo_checked")
func sarajevo_checked(_ word: u32, _ value: u32) -> u32 {
    return bits.Field<8, 4>.set(word, to: value)
}
func main() -> Int { return Int(sarajevo_fields(0, 67) & 255) }
)",
                                                  true, profil);
        INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
        REQUIRE(sarajevo->ok());
#ifdef YUGO_HAS_LLVM
        for (unsigned optimizacija : {0u, 2u}) {
            auto ir = concurrency_test::llvm_ir(*sarajevo, optimizacija);
            REQUIRE(ir.find("@sarajevo_fields(") != std::string::npos);
            REQUIRE(ir.find("@sarajevo_checked(") != std::string::npos);
            std::istringstream redovi(ir);
            std::string red;
            while (std::getline(redovi, red)) {
                if (red.find("call ") != std::string::npos) {
                    INFO(red);
                    CHECK(red.find("_bits_Field_") == std::string::npos);
                }
            }
        }
#endif
    }
}
