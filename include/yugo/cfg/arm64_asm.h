#ifndef YUGO_CFG_ARM64_ASM_H
#define YUGO_CFG_ARM64_ASM_H
#include "yugo/cfg/asm.h"
#include <string_view>

// The arm64 vocabulary of typed asm steps (cfg::AsmStep): opcodes, register views,
// conditions and operand words. Collect's arm64 dialect writes these codes; the MIR
// verifier, the interpreter and the proof generator read them.
namespace yugo::cfg {
// One enumerator per row of arm64_instructions.def, spelled with a trailing underscore
// because some mnemonics are C++ keywords (`and_`, `not_`).
enum class Arm64Opcode : uint16_t {
#define YUGO_ARM64_INSTRUCTION(mnemonic, effect, memory, flags, requirement) mnemonic##_,
#include "yugo/arm64_instructions.def"
#undef YUGO_ARM64_INSTRUCTION
    Count
};
constexpr std::string_view arm64_mnemonic(Arm64Opcode opcode) {
    constexpr std::string_view names[] = {
#define YUGO_ARM64_INSTRUCTION(mnemonic, effect, memory, flags, requirement) #mnemonic,
#include "yugo/arm64_instructions.def"
#undef YUGO_ARM64_INSTRUCTION
    };
    return opcode < Arm64Opcode::Count ? names[static_cast<size_t>(opcode)] : "?";
}
// How an instruction looks at a register. Scalar views name the low bits of a register;
// arrangements split the 128-bit vector register into lanes; element views name the lanes
// a lane index or a list selects from.
enum class Arm64View : uint8_t {
    None,
    X, // 64-bit general
    W, // 32-bit general
    B, // scalar views of a vector register: b, h, s, d, q
    H,
    S,
    D,
    Q,
    V8B, // arrangements
    V16B,
    V4H,
    V8H,
    V2S,
    V4S,
    V1D,
    V2D,
    V1Q,
    EB, // elements: v.b, v.h, v.s, v.d (with a lane, or in a list)
    EH,
    ES,
    ED,
    Count
};
struct Arm64ViewShape {
    bool vector = false; // a view of a vector register
    uint8_t lane_bits = 0;
    uint8_t lanes = 0; // 1 for scalar and element views
};
constexpr Arm64ViewShape arm64_view_shape(Arm64View view) {
    switch (view) {
    case Arm64View::X:
        return {false, 64, 1};
    case Arm64View::W:
        return {false, 32, 1};
    case Arm64View::B:
    case Arm64View::EB:
        return {true, 8, 1};
    case Arm64View::H:
    case Arm64View::EH:
        return {true, 16, 1};
    case Arm64View::S:
    case Arm64View::ES:
        return {true, 32, 1};
    case Arm64View::D:
    case Arm64View::ED:
        return {true, 64, 1};
    case Arm64View::Q:
        return {true, 128, 1};
    case Arm64View::V8B:
        return {true, 8, 8};
    case Arm64View::V16B:
        return {true, 8, 16};
    case Arm64View::V4H:
        return {true, 16, 4};
    case Arm64View::V8H:
        return {true, 16, 8};
    case Arm64View::V2S:
        return {true, 32, 2};
    case Arm64View::V4S:
        return {true, 32, 4};
    case Arm64View::V1D:
        return {true, 64, 1};
    case Arm64View::V2D:
        return {true, 64, 2};
    case Arm64View::V1Q:
        return {true, 128, 1};
    case Arm64View::None:
    case Arm64View::Count:
        break;
    }
    return {};
}
// The encoding order of the architecture: a condition and its inverse differ in bit 0.
enum class Arm64Condition : uint8_t {
    EQ,
    NE,
    HS,
    LO,
    MI,
    PL,
    VS,
    VC,
    HI,
    LS,
    GE,
    LT,
    GT,
    LE,
    AL,
    NV
};
// Operand words that are not declared registers: shift and extension operators (which may
// carry an amount), the fixed registers, and a condition used as an operand (`csel`),
// stored as Condition + its Arm64Condition.
enum class Arm64Word : uint8_t {
    LSL,
    LSR,
    ASR,
    ROR,
    MSL,
    UXTB,
    UXTH,
    UXTW,
    UXTX,
    SXTB,
    SXTH,
    SXTW,
    SXTX,
    SP,
    WSP,
    XZR,
    WZR,
    Condition, // Condition + n is Arm64Condition n
    Count = Condition + 16
};
// Empty when `step` is a well-formed arm64 step of `block`: a known opcode, views and words
// in range, register views that fit the operand's class. It does not judge whether the
// instruction accepts the operand form; an executor refuses the forms it has no model for.
std::string arm64_step_problem(const AsmBlock& block, const AsmStep& step,
                               const std::vector<AsmRegisterClass>& classes);
}
#endif
