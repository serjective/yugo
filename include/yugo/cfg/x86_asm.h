#ifndef YUGO_CFG_X86_ASM_H
#define YUGO_CFG_X86_ASM_H
#include "yugo/cfg/asm.h"

namespace yugo::cfg {
// The opcode is the index in this closed table. Operand views are the same
// single-letter codes as template placeholders. XMM and YMM alias one register.
enum class X86Form {
    Move,
    Address,
    Binary,
    Compare,
    Shift,
    Jump,
    VectorMove,
    Transfer,
    Packed,
    Unary,
    Shuffle,
    PackedShift,
    Align,
    Broadcast,
    Extract,
    Insert,
    Permute
};
struct X86Instruction {
    std::string_view name;
    X86Form form;
    unsigned lane;
    std::optional<CpuFeature> feature;
    bool vex;
    constexpr bool flags() const {
        return form == X86Form::Binary || form == X86Form::Compare || form == X86Form::Shift;
    }
    constexpr bool reads_destination() const {
        return flags() || (!vex && (form == X86Form::Packed || form == X86Form::PackedShift ||
                                    form == X86Form::Align || form == X86Form::Insert));
    }
    constexpr bool writes_destination() const {
        return form != X86Form::Jump && form != X86Form::Compare;
    }
    constexpr std::string_view operation() const {
        return vex ? name.substr(1) : name;
    }
};
inline constexpr X86Instruction x86_instructions[] = {
#define G(name, form) {#name, X86Form::form, 0, {}, false}
    G(mov, Move),
    G(lea, Address),
    G(add, Binary),
    G(sub, Binary),
    G(and, Binary),
    G(or, Binary),
    G(xor, Binary),
    G(cmp, Compare),
    G(test, Compare),
    G(shl, Shift),
    G(shr, Shift),
    G(sar, Shift),
    G(jmp, Jump),
    G(je, Jump),
    G(jne, Jump),
    G(jz, Jump),
    G(jnz, Jump),
    G(jb, Jump),
    G(ja, Jump),
    G(jbe, Jump),
    G(jae, Jump),
    G(jl, Jump),
    G(jg, Jump),
    G(jle, Jump),
    G(jge, Jump),
#undef G
#define V(name, form, bits, feature)                                                               \
    {#name, X86Form::form, bits, CpuFeature::feature, false}, {                                    \
        "v" #name, X86Form::form, bits, CpuFeature::Avx, true                                      \
    }
#define P(name, bits) V(name, Packed, bits, Sse2)
    V(movdqu, VectorMove, 0, Sse2),
    V(movd, Transfer, 32, Sse2),
    V(movq, Transfer, 64, Sse2),
    P(pavgb, 8),
    P(pavgw, 16),
    P(paddb, 8),
    P(paddw, 16),
    P(paddd, 32),
    P(paddq, 64),
    P(psubb, 8),
    P(psubw, 16),
    P(psubd, 32),
    P(psubq, 64),
    P(paddusb, 8),
    P(paddusw, 16),
    P(paddsb, 8),
    P(paddsw, 16),
    P(psubusb, 8),
    P(psubusw, 16),
    P(psubsb, 8),
    P(psubsw, 16),
    P(pand, 128),
    P(por, 128),
    P(pxor, 128),
    P(pandn, 128),
    P(pmullw, 16),
    P(pmulhw, 16),
    P(pmulhuw, 16),
    P(pmaddwd, 16),
    P(pminub, 8),
    P(pmaxub, 8),
    P(pminsw, 16),
    P(pmaxsw, 16),
    P(pcmpeqb, 8),
    P(pcmpeqw, 16),
    P(pcmpeqd, 32),
    P(pcmpgtb, 8),
    P(pcmpgtw, 16),
    P(pcmpgtd, 32),
    P(packuswb, 16),
    P(packsswb, 16),
    P(packssdw, 32),
    P(punpcklbw, 8),
    P(punpcklwd, 16),
    P(punpckldq, 32),
    P(punpcklqdq, 64),
    P(punpckhbw, 8),
    P(punpckhwd, 16),
    P(punpckhdq, 32),
    P(punpckhqdq, 64),
    V(psllw, PackedShift, 16, Sse2),
    V(pslld, PackedShift, 32, Sse2),
    V(psllq, PackedShift, 64, Sse2),
    V(psrlw, PackedShift, 16, Sse2),
    V(psrld, PackedShift, 32, Sse2),
    V(psrlq, PackedShift, 64, Sse2),
    V(psraw, PackedShift, 16, Sse2),
    V(psrad, PackedShift, 32, Sse2),
    V(psrldq, PackedShift, 128, Sse2),
    V(pslldq, PackedShift, 128, Sse2),
    V(pshufd, Shuffle, 32, Sse2),
    V(pshuflw, Shuffle, 16, Sse2),
    V(pshufhw, Shuffle, 16, Sse2),
    V(pshufb, Packed, 8, Ssse3),
    V(pmaddubsw, Packed, 8, Ssse3),
    V(palignr, Align, 8, Ssse3),
    V(pabsb, Unary, 8, Ssse3),
    V(pabsw, Unary, 16, Ssse3),
    V(pabsd, Unary, 32, Ssse3),
    V(phaddw, Packed, 16, Ssse3),
    V(phaddd, Packed, 32, Ssse3),
    V(phsubw, Packed, 16, Ssse3),
    V(phsubd, Packed, 32, Ssse3),
    V(pmulld, Packed, 32, Sse41),
    V(pmuldq, Packed, 32, Sse41),
    V(packusdw, Packed, 32, Sse41),
    V(pminuw, Packed, 16, Sse41),
    V(pmaxuw, Packed, 16, Sse41),
    V(pminsd, Packed, 32, Sse41),
    V(pmaxsd, Packed, 32, Sse41),
    V(pminud, Packed, 32, Sse41),
    V(pmaxud, Packed, 32, Sse41),
    V(pmovzxbw, Unary, 8, Sse41),
    V(pmovsxbw, Unary, 8, Sse41),
    V(pmovzxwd, Unary, 16, Sse41),
    V(pmovsxwd, Unary, 16, Sse41),
    V(pmovzxdq, Unary, 32, Sse41),
    V(pmovsxdq, Unary, 32, Sse41),
    V(pblendw, Align, 16, Sse41),
    V(pextrd, Extract, 32, Sse41),
    V(pinsrd, Insert, 32, Sse41),
#undef P
#undef V
#define Y(name, form, bits) {"v" #name, X86Form::form, bits, CpuFeature::Avx2, true}
    Y(pbroadcastb, Broadcast, 8),
    Y(pbroadcastw, Broadcast, 16),
    Y(pbroadcastd, Broadcast, 32),
    Y(pbroadcastq, Broadcast, 64),
    Y(extracti128, Extract, 128),
    Y(inserti128, Insert, 128),
    Y(perm2i128, Permute, 128),
    Y(permq, Shuffle, 64)
#undef Y
};
inline unsigned x86_width(uint8_t view) {
    switch (view) {
    case 'b':
        return 8;
    case 'w':
        return 16;
    case 'd':
        return 32;
    case 'q':
        return 64;
    case 'x':
        return 128;
    case 'y':
        return 256;
    default:
        return 0;
    }
}
inline bool x86_vector(uint8_t view) {
    return view == 'x' || view == 'y';
}
inline std::optional<CpuFeature> x86_feature(const X86Instruction& op,
                                             std::span<const AsmStepOperand> args) {
    if (op.vex && op.form != X86Form::VectorMove && !args.empty() && args[0].reg.view == 'y') {
        return CpuFeature::Avx2;
    }
    return op.feature;
}
// Shared between Collect and structural verification. Never let a malformed form
// reach either the integrated assembler or an executor.
inline std::string x86_form_problem(Architecture arch, const X86Instruction& op,
                                    std::span<const AsmStepOperand> a) {
    using F = X86Form;
    using A = AsmArgument;
    if (arch == Architecture::X86 && op.vex) {
        return "structured AVX instructions require x86-64";
    }
    auto reg = [&](size_t i) { return i < a.size() && a[i].kind == A::Register; };
    auto mem = [&](size_t i) { return i < a.size() && a[i].kind == A::Memory; };
    auto imm = [&](size_t i) { return i < a.size() && a[i].kind == A::Immediate; };
    auto view = [&](size_t i) -> uint8_t { return reg(i) ? a[i].reg.view : 0; };
    auto gp = [&](size_t i) { return reg(i) && !x86_vector(view(i)); };
    auto v = view(0);
    auto w = x86_width(v);
    auto vec = [&](size_t i) { return x86_vector(v) && view(i) == v; };
    auto byte = [&](size_t i) { return imm(i) && a[i].value >= 0 && a[i].value <= 255; };
    for (auto& arg : a) {
        if (arg.kind == A::Register) {
            if (!x86_width(arg.reg.view) || arg.reg.lane >= 0 ||
                (arch == Architecture::X86 && (arg.reg.view == 'q' || arg.reg.view == 'y' ||
                                               (arg.reg.view == 'b' && arg.reg.pin.number >= 4 &&
                                                arg.reg.pin.kind != AsmRegisterClass::None)))) {
                return "invalid register width for this x86 target";
            }
            if (arg.reg.view == 'y' && !op.vex) {
                return "a YMM operand needs a VEX instruction";
            }
        } else if (arg.kind == A::Memory) {
            uint8_t base = arch == Architecture::X86 ? 'd' : 'q';
            if (arg.reg.view != base || arg.reg.lane >= 0 || arg.writeback != AsmWriteback::None ||
                arg.value < INT32_MIN || arg.value > INT32_MAX || arg.word || arg.has_amount ||
                (arg.index.present()
                     ? (arg.index.view != base || arg.index.lane >= 0 ||
                        (arg.amount != 1 && arg.amount != 2 && arg.amount != 4 && arg.amount != 8))
                     : arg.amount != 0)) {
                return "use a native-width base, optional index scaled by 1, 2, 4 or 8 and signed "
                       "32-bit displacement";
            }
        }
    }
    bool ok = false;
    switch (op.form) {
    case F::Jump:
        ok = a.size() == 1 && a[0].kind == A::Label;
        break;
    case F::Address:
        ok = a.size() == 2 && gp(0) && w >= 32 && mem(1);
        break;
    case F::Move:
    case F::Binary:
    case F::Compare:
        ok = a.size() == 2 &&
             ((gp(0) && (view(1) == v || (mem(1) && op.name != "test") || imm(1))) ||
              (mem(0) && gp(1)));
        if (ok && imm(1) && !(op.form == F::Move && w == 64)) {
            auto n = a[1].value;
            ok = w == 64 ? (n >= INT32_MIN && n <= INT32_MAX)
                         : (n >= -(int64_t{1} << (w - 1)) && n < (int64_t{1} << w));
        }
        break;
    case F::Shift:
        ok = a.size() == 2 && gp(0) && byte(1) && a[1].value > 0 && a[1].value < w;
        break;
    case F::VectorMove:
        ok = a.size() == 2 &&
             ((x86_vector(v) && (vec(1) || mem(1))) || (mem(0) && x86_vector(view(1))));
        break;
    case F::Transfer: {
        auto scalar = [&](size_t i) { return mem(i) || x86_width(view(i)) == op.lane; };
        ok = a.size() == 2 && ((v == 'x' && scalar(1)) || (scalar(0) && view(1) == 'x'));
        break;
    }
    case F::Packed:
        ok = a.size() == 2u + op.vex && vec(1) && (!op.vex || vec(2));
        break;
    case F::Unary:
        ok = a.size() == 2 && x86_vector(v) &&
             (op.operation().starts_with("pmov") ? view(1) == 'x' : vec(1));
        break;
    case F::PackedShift:
        ok = a.size() == 2u + op.vex && x86_vector(v) && (!op.vex || vec(1)) && byte(1 + op.vex);
        break;
    case F::Shuffle:
        ok = a.size() == 3 && vec(1) && byte(2) && (op.lane != 64 || v == 'y');
        break;
    case F::Permute:
    case F::Align:
        ok = a.size() == 3u + op.vex && vec(1) && (!op.vex || vec(2)) && byte(2 + op.vex) &&
             (op.form != F::Permute || v == 'y');
        break;
    case F::Broadcast:
        ok = a.size() == 2 && x86_vector(v) && view(1) == 'x';
        break;
    case F::Extract:
        ok = a.size() == 3 && byte(2) &&
             (op.lane == 128 ? (v == 'x' && view(1) == 'y') : (v == 'd' && view(1) == 'x'));
        break;
    case F::Insert:
        ok = a.size() == 3u + op.vex && byte(2 + op.vex) && (!op.vex || vec(1)) &&
             (op.lane == 128 ? (v == 'y' && view(1 + op.vex) == 'x')
                             : (v == 'x' && view(1 + op.vex) == 'd'));
        break;
    }
    return ok ? ""
              : "invalid operands for '" + std::string(op.name) +
                    "' (check register widths, memory position and immediates)";
}
// Raw x64 templates keep the existing allocator diagnostic. Structured blocks
// reserve the stack and frame pointers and share the XMM and YMM register file.
inline std::optional<AsmRegisterDemand> asm_block_limit(Architecture arch, const AsmBlock& block) {
    if (arch == Architecture::X86_64 && !block.line_spans.empty()) {
        return AsmRegisterDemand{14, 16};
    }
    return asm_register_limit(arch);
}
// Flags are internal to a block. Propagate the possibility of undefined
// flags along both edges. A shift by more than one leaves OF undefined.
inline std::optional<uint32_t> x86_bad_flags(const AsmBlock& block) {
    if (block.steps.empty()) {
        return {};
    }
    constexpr unsigned missing = 1, overflow = 2, reachable = 4;
    std::vector<unsigned> state(block.steps.size() + 1);
    std::vector<uint32_t> work;
    auto merge = [&](uint32_t pc, unsigned mask) {
        if (pc < block.steps.size() && (state[pc] | mask) != state[pc]) {
            state[pc] |= mask;
            work.push_back(pc);
        }
    };
    merge(0, reachable | missing | overflow);
    while (!work.empty()) {
        auto pc = work.back();
        work.pop_back();
        auto step = block.steps[pc];
        auto& op = x86_instructions[step.opcode];
        auto mask = state[pc];
        if (op.form == X86Form::Jump) {
            auto name = op.name;
            auto target = block.step_operands[step.first].value;
            if (name != "jmp" &&
                ((mask & missing) || ((mask & overflow) && (name == "jl" || name == "jle" ||
                                                            name == "jg" || name == "jge")))) {
                return pc;
            }
            merge(static_cast<uint32_t>(target), mask);
            if (name == "jmp") {
                continue;
            }
        } else if (op.flags()) {
            mask = reachable;
            if (op.form == X86Form::Shift && block.step_operands[step.first + 1].value > 1) {
                mask |= overflow;
            }
        }
        merge(pc + 1, mask);
    }
    return {};
}
} // namespace yugo::cfg
#endif
