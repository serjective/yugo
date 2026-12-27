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
    Cmov,
    Set,
    Extend,
    Scan,
    BitTest,
    DoubleShift,
    BmiShift,
    Rotate,
    Multiply,
    Modify,
    Prefetch,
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
    Permute,
    Test,
    Mask,
    Blend,
    ClearUpper,
    LanePermute,
    HalfMove,
    Broadcast128,
    Gather,
    FloatBinary,
    FloatConvert,
    FloatFma,
    FloatUnpack,
    FloatShuffle,
    FloatPermute
};
struct X86Instruction {
    std::string_view name;
    X86Form form;
    unsigned lane;
    std::optional<CpuFeature> feature;
    bool vex;
    constexpr bool uses_mxcsr() const {
        return form == X86Form::FloatBinary || form == X86Form::FloatConvert ||
               form == X86Form::FloatFma;
    }
    constexpr bool flags() const {
        using F = X86Form;
        return form == F::Test || form == F::Binary || form == F::Compare || form == F::Shift ||
               form == F::Rotate || form == F::DoubleShift || form == F::Scan ||
               form == F::Multiply || form == F::BitTest ||
               (form == F::Modify && name != "not" && name != "bswap");
    }
    constexpr bool reads_destination() const {
        using F = X86Form;
        return form == F::Gather || form == F::FloatFma ||
               (!vex &&
                (form == F::FloatBinary || form == F::FloatUnpack || form == F::FloatShuffle)) ||
               form == F::Binary || form == F::Shift || form == F::Rotate ||
               form == F::DoubleShift || form == F::Cmov || form == F::Modify ||
               form == F::Multiply || (!vex && (form == F::Blend || form == F::HalfMove)) ||
               (!vex && (form == X86Form::Packed || form == X86Form::PackedShift ||
                         form == X86Form::Align || form == X86Form::Insert));
    }
    constexpr bool writes_destination() const {
        return form != X86Form::Jump && form != X86Form::Compare && form != X86Form::BitTest &&
               form != X86Form::Prefetch && form != X86Form::Test && form != X86Form::ClearUpper;
    }
    constexpr bool writes_operand(size_t i) const {
        // AVX2 gathers also consume and clear their explicit mask.
        return (i == 0 && writes_destination()) || (i == 2 && form == X86Form::Gather);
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
    G(js, Jump),
    G(jns, Jump),
    G(jo, Jump),
    G(jno, Jump),
    G(jp, Jump),
    G(jnp, Jump),
#define CC(cc) G(cmov##cc, Cmov), G(set##cc, Set)
    CC(e),
    CC(ne),
    CC(z),
    CC(nz),
    CC(b),
    CC(a),
    CC(be),
    CC(ae),
    CC(l),
    CC(g),
    CC(le),
    CC(ge),
    CC(s),
    CC(ns),
    CC(o),
    CC(no),
    CC(p),
    CC(np),
    CC(pe),
    CC(po),
    CC(c),
    CC(nc),
    CC(nae),
    CC(nb),
    CC(na),
    CC(nbe),
    CC(nl),
    CC(nge),
    CC(ng),
    CC(nle),
#undef CC
    G(sbb, Binary),
    G(adc, Binary),
    G(shld, DoubleShift),
    G(rol, Rotate),
    G(ror, Rotate),
    G(bsf, Scan),
    G(bsr, Scan),
    G(bt, BitTest),
    G(movzx, Extend),
    G(movsx, Extend),
    G(movsxd, Extend),
    G(neg, Modify),
    G(not, Modify),
    G(bswap, Modify),
    G(inc, Modify),
    G(dec, Modify),
    G(imul, Multiply),
    G(prefetcht0, Prefetch),
    {"shlx", X86Form::BmiShift, 0, CpuFeature::Bmi2, false},
    {"shrx", X86Form::BmiShift, 0, CpuFeature::Bmi2, false},
    {"sarx", X86Form::BmiShift, 0, CpuFeature::Bmi2, false},
    {"lzcnt", X86Form::Scan, 0, CpuFeature::Lzcnt, false},
    {"tzcnt", X86Form::Scan, 0, CpuFeature::Bmi1, false},
    {"popcnt", X86Form::Scan, 0, CpuFeature::Popcnt, false},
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
    V(pmulhrsw, Packed, 16, Ssse3),
    P(psadbw, 8),
    V(pmovmskb, Mask, 8, Sse2),
    V(ptest, Test, 128, Sse41),
    P(pmuludq, 32),
    V(psignb, Packed, 8, Ssse3),
    V(psignw, Packed, 16, Ssse3),
    V(psignd, Packed, 32, Ssse3),
    V(phaddsw, Packed, 16, Ssse3),
    V(pblendvb, Blend, 8, Sse41),
    V(pmovzxbd, Unary, 8, Sse41),
    V(pmovsxbd, Unary, 8, Sse41),
    V(pmovzxbq, Unary, 8, Sse41),
    V(pextrb, Extract, 8, Sse41),
    V(pextrw, Extract, 16, Sse2),
    V(pextrq, Extract, 64, Sse41),
    V(pinsrb, Insert, 8, Sse41),
    V(pinsrw, Insert, 16, Sse2),
    V(pinsrq, Insert, 64, Sse41),
    V(movhlps, HalfMove, 64, Sse2),
    V(movdqa, VectorMove, 0, Sse2),
    {"vzeroupper", X86Form::ClearUpper, 0, CpuFeature::Avx, true},
#undef P
#define Y(name, form, bits) {"v" #name, X86Form::form, bits, CpuFeature::Avx2, true}
    Y(pblendd, Align, 32),
    Y(permd, LanePermute, 32),
    Y(broadcasti128, Broadcast128, 128),
    Y(psllvd, Packed, 32),
    Y(psrlvd, Packed, 32),
    Y(psravd, Packed, 32),
    Y(pbroadcastb, Broadcast, 8),
    Y(pbroadcastw, Broadcast, 16),
    Y(pbroadcastd, Broadcast, 32),
    Y(pbroadcastq, Broadcast, 64),
    Y(extracti128, Extract, 128),
    Y(inserti128, Insert, 128),
    Y(perm2i128, Permute, 128),
    Y(permq, Shuffle, 64),
#undef Y
    V(addps, FloatBinary, 32, Sse2),
    V(subps, FloatBinary, 32, Sse2),
    V(mulps, FloatBinary, 32, Sse2),
    V(minps, FloatBinary, 32, Sse2),
    V(maxps, FloatBinary, 32, Sse2),
    V(cvtps2dq, FloatConvert, 32, Sse2),
    V(cvtdq2ps, FloatConvert, 32, Sse2),
    V(shufps, FloatShuffle, 32, Sse2),
    V(unpcklps, FloatUnpack, 32, Sse2),
    V(unpckhps, FloatUnpack, 32, Sse2),
#undef V
    {"vpermilps", X86Form::FloatPermute, 32, CpuFeature::Avx, true},
    {"vfmadd132ps", X86Form::FloatFma, 32, CpuFeature::Fma, true},
    {"vfmadd213ps", X86Form::FloatFma, 32, CpuFeature::Fma, true},
    {"vfmadd231ps", X86Form::FloatFma, 32, CpuFeature::Fma, true},
    {"vpgatherdd", X86Form::Gather, 32, CpuFeature::Avx2, true},
    {"vblendvps", X86Form::Blend, 32, CpuFeature::Avx, true}};
inline std::string x86_mxcsr_problem(const X86Instruction& op) {
    return "no exact model for '" + std::string(op.name) +
           "': packed floating-point arithmetic and conversion require MXCSR state";
}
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
    if (op.name == "pextrw" && !args.empty() && args[0].kind == AsmArgument::Memory) {
        return CpuFeature::Sse41;
    }
    // AVX already includes the full YMM width for packed single precision.
    if (op.form >= X86Form::FloatBinary || op.name == "vblendvps") {
        return op.feature;
    }
    if (op.vex && op.form != X86Form::VectorMove && op.form != X86Form::Test && !args.empty() &&
        (args[0].reg.view == 'y' ||
         (op.form == X86Form::Mask && args.size() > 1 && args[1].reg.view == 'y'))) {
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
    bool memory_immediate =
        mem(0) && imm(1) && (op.form == F::Move || op.form == F::Binary || op.form == F::Compare);
    auto w = memory_immediate ? a[0].word : x86_width(v);
    if (memory_immediate && w != 8 && w != 16 && w != 32 &&
        !(w == 64 && arch == Architecture::X86_64)) {
        return "invalid width for an immediate memory operation";
    }
    auto vec = [&](size_t i) { return x86_vector(v) && view(i) == v; };
    // Only the ModRM r/m source may be replaced by memory.
    auto packed_source = [&](size_t i) { return x86_vector(v) && (vec(i) || mem(i)); };
    auto xmm_source = [&](size_t i) { return view(i) == 'x' || mem(i); };
    auto packed_pair = [&] { return (!op.vex || vec(1)) && packed_source(1 + op.vex); };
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
            if (op.form == F::Gather && (!arg.index.present() || !x86_vector(arg.index.view))) {
                return "vpgatherdd requires a vector index in [base + indices*scale + "
                       "displacement]";
            }
            if (arg.reg.view != base || arg.reg.lane >= 0 || arg.writeback != AsmWriteback::None ||
                arg.value < INT32_MIN || arg.value > INT32_MAX ||
                (arg.word && op.form != F::Extend && !memory_immediate) || arg.has_amount ||
                (arg.index.present()
                     ? ((op.form != F::Gather && arg.index.view != base) || arg.index.lane >= 0 ||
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
              (mem(0) && gp(1)) || memory_immediate);
        if (ok && imm(1) && !(op.form == F::Move && w == 64 && gp(0))) {
            auto n = a[1].value;
            ok = w == 64 ? (n >= INT32_MIN && n <= INT32_MAX)
                         : (n >= -(int64_t{1} << (w - 1)) && n < (int64_t{1} << w));
        }
        break;
    case F::Cmov:
    case F::Scan:
        ok = a.size() == 2 && gp(0) && w >= 16 && (view(1) == v || mem(1));
        break;
    case F::Set:
        ok = a.size() == 1 && v == 'b';
        break;
    case F::Extend: {
        auto src = mem(1) ? a[1].word : x86_width(view(1));
        if (op.name == "movsxd") {
            ok = a.size() == 2 && v == 'q' && (src == 32 || (mem(1) && !src));
        } else {
            if (mem(1) && !src) {
                return "specify the source width with [base].b or [base].w";
            }
            ok = a.size() == 2 && gp(0) && (src == 8 || src == 16) && src < w;
        }
        break;
    }
    case F::BitTest:
        ok = a.size() == 2 && gp(0) && w >= 16 && (view(1) == v || byte(1));
        break;
    case F::BmiShift:
        ok = a.size() == 3 && gp(0) && w >= 32 && (view(1) == v || mem(1)) && view(2) == v;
        break;
    case F::Shift:
    case F::DoubleShift:
    case F::Rotate: {
        bool two = op.form == F::DoubleShift;
        size_t i = two ? 2 : 1;
        bool cl = view(i) == 'b' && a[i].reg.pin.kind == AsmRegisterClass::General &&
                  a[i].reg.pin.number == 1;
        if (reg(i) && !cl) {
            return "use the .b view of a register pinned to rcx (ecx on IA-32) for CL";
        }
        ok = a.size() == i + 1 && gp(0) && (byte(i) || cl) &&
             (!two ||
              (view(1) == v && (w >= 32 || (w == 16 && byte(i) && (a[i].value & 31) <= 16))));
        break;
    }
    case F::Multiply: {
        auto factor = [&](size_t i) {
            return imm(i) && a[i].value >= INT32_MIN && a[i].value <= INT32_MAX &&
                   (w != 16 || (a[i].value >= INT16_MIN && a[i].value <= UINT16_MAX));
        };
        ok = gp(0) && w >= 16 &&
             ((a.size() == 2 && (view(1) == v || mem(1) || factor(1))) ||
              (a.size() == 3 && (view(1) == v || mem(1)) && factor(2)));
        break;
    }
    case F::Modify:
        ok = a.size() == 1 && gp(0) && (op.name != "bswap" || w >= 32);
        break;
    case F::Prefetch:
        ok = a.size() == 1 && mem(0);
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
    case F::Mask:
        ok = a.size() == 2 && v == 'd' && x86_vector(view(1));
        break;
    case F::Test:
        ok = a.size() == 2 && packed_source(1);
        break;
    case F::HalfMove:
        ok = a.size() == 2u + op.vex && v == 'x' && vec(1) && (!op.vex || vec(2));
        break;
    case F::Blend:
        ok = op.vex ? (a.size() == 4 && packed_pair() && vec(3))
                    : (a.size() == 2 && v == 'x' && packed_source(1));
        break;
    case F::ClearUpper:
        ok = a.empty();
        break;
    case F::LanePermute:
        ok = a.size() == 3 && v == 'y' && packed_pair();
        break;
    case F::Broadcast128:
        ok = a.size() == 2 && v == 'y' && mem(1);
        break;
    case F::Gather: {
        if (a.size() != 3 || !mem(1) || !vec(2) || a[1].index.view != v) {
            return "use vpgatherdd destination, [base + indices*scale], mask with three XMM or "
                   "three YMM registers";
        }
        auto same = [](const AsmRegisterUse& lhs, const AsmRegisterUse& rhs) {
            return lhs.operand == rhs.operand &&
                   (lhs.operand != asm_no_operand || lhs.pin == rhs.pin);
        };
        if (same(a[0].reg, a[1].index) || same(a[0].reg, a[2].reg) || same(a[1].index, a[2].reg)) {
            return "vpgatherdd needs distinct destination, index and mask registers";
        }
        return {};
    }
    case F::FloatBinary:
    case F::FloatUnpack:
    case F::FloatFma:
    case F::Packed:
        ok = a.size() == 2u + op.vex && packed_pair();
        break;
    case F::FloatConvert:
        ok = a.size() == 2 && packed_source(1);
        break;
    case F::FloatPermute:
        ok = a.size() == 3 && ((packed_source(1) && byte(2)) || packed_pair());
        break;
    case F::Unary:
        ok = a.size() == 2 && x86_vector(v) &&
             (op.operation().starts_with("pmov") ? xmm_source(1) : packed_source(1));
        break;
    case F::PackedShift:
        ok = a.size() == 2u + op.vex && x86_vector(v) && (!op.vex || vec(1)) &&
             (byte(1 + op.vex) || (op.lane < 128 && xmm_source(1 + op.vex)));
        break;
    case F::Shuffle:
        ok = a.size() == 3 && packed_source(1) && byte(2) && (op.lane != 64 || v == 'y');
        break;
    case F::FloatShuffle:
    case F::Permute:
    case F::Align:
        ok = a.size() == 3u + op.vex && packed_pair() && byte(2 + op.vex) &&
             (op.form != F::Permute || v == 'y');
        break;
    case F::Broadcast:
        ok = a.size() == 2 && x86_vector(v) && xmm_source(1);
        break;
    case F::Extract:
        ok = a.size() == 3 && byte(2) && (op.lane != 64 || arch == Architecture::X86_64) &&
             (op.lane == 128 ? (view(1) == 'y' && xmm_source(0))
                             : (view(1) == 'x' && (mem(0) || v == (op.lane == 64 ? 'q' : 'd'))));
        break;
    case F::Insert:
        ok = a.size() == 3u + op.vex && byte(2 + op.vex) && (!op.vex || vec(1)) &&
             (op.lane != 64 || arch == Architecture::X86_64) &&
             (op.lane == 128 ? (v == 'y' && xmm_source(1 + op.vex))
                             : (v == 'x' && (mem(1 + op.vex) ||
                                             view(1 + op.vex) == (op.lane == 64 ? 'q' : 'd'))));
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
// Track flags independently. At a join a flag is usable only if every
// incoming path defines it. A zero count preserves the previous flags.
enum X86Flag : unsigned { Carry = 1, Zero = 2, Sign = 4, Overflow = 8, Parity = 16, AllFlags = 31 };
inline std::string_view x86_condition(std::string_view name) {
    auto cc = name.substr(name.starts_with("cmov") ? 4 : name.starts_with("set") ? 3 : 1);
    if (cc == "c" || cc == "nae") {
        return "b";
    }
    if (cc == "nc" || cc == "nb") {
        return "ae";
    }
    if (cc == "na") {
        return "be";
    }
    if (cc == "nbe") {
        return "a";
    }
    if (cc == "nl") {
        return "ge";
    }
    if (cc == "nge") {
        return "l";
    }
    if (cc == "ng") {
        return "le";
    }
    if (cc == "nle") {
        return "g";
    }
    if (cc == "pe") {
        return "p";
    }
    if (cc == "po") {
        return "np";
    }
    return cc;
}
inline unsigned x86_flags_read(const X86Instruction& op) {
    using F = X86Form;
    if (op.name == "adc" || op.name == "sbb") {
        return Carry;
    }
    if ((op.form != F::Jump && op.form != F::Cmov && op.form != F::Set) || op.name == "jmp") {
        return 0;
    }
    auto cc = x86_condition(op.name);
    if (cc == "z" || cc == "nz" || cc == "e" || cc == "ne") {
        return Zero;
    }
    if (cc == "a" || cc == "be") {
        return Carry | Zero;
    }
    if (cc == "ae" || cc == "b") {
        return Carry;
    }
    if (cc == "s" || cc == "ns") {
        return Sign;
    }
    if (cc == "o" || cc == "no") {
        return Overflow;
    }
    if (cc == "p" || cc == "np") {
        return Parity;
    }
    return Sign | Overflow | ((cc == "g" || cc == "le") ? Zero : 0u);
}
inline unsigned x86_undefined_after(const X86Instruction& op, std::span<const AsmStepOperand> args,
                                    unsigned old) {
    using F = X86Form;
    if (!op.flags()) {
        return old;
    }
    if (op.name == "inc" || op.name == "dec") {
        return old & Carry;
    }
    if (op.form == F::Scan) {
        if (op.name == "popcnt") {
            return 0;
        }
        return AllFlags & ~(Zero | (op.name == "bsr" || op.name == "bsf" ? 0u : Carry));
    }
    if (op.form == F::Multiply) {
        return AllFlags & ~(Carry | Overflow);
    }
    if (op.form == F::BitTest) {
        return (old & Zero) | Sign | Overflow | Parity;
    }
    if (op.form == F::Shift || op.form == F::DoubleShift || op.form == F::Rotate) {
        auto w = x86_width(args.front().reg.view);
        bool variable = args.back().kind == AsmArgument::Register;
        unsigned n = static_cast<unsigned>(args.back().value) & (w == 64 ? 63 : 31);
        if (!variable && !n) {
            return old;
        }
        unsigned missing = variable ? old : 0;
        if (op.form == F::Rotate) {
            missing |= old & ~(Overflow | Carry);
        }
        if (variable || n != 1) {
            missing |= Overflow;
        }
        if (op.form == F::Shift && op.name != "sar" && (variable ? w < 32 : n >= w)) {
            missing |= Carry;
        }
        return missing;
    }
    return 0;
}
inline std::optional<uint32_t> x86_bad_flags(const AsmBlock& block) {
    using F = X86Form;
    constexpr unsigned reached = 32;
    std::vector<unsigned> state(block.steps.size());
    std::vector<uint32_t> work;
    auto merge = [&](uint32_t pc, unsigned missing) {
        unsigned mask = reached | missing;
        if (pc < state.size() && (state[pc] | mask) != state[pc]) {
            state[pc] |= mask;
            work.push_back(pc);
        }
    };
    merge(0, AllFlags);
    while (!work.empty()) {
        auto pc = work.back();
        work.pop_back();
        const auto& step = block.steps[pc];
        const auto& op = x86_instructions[step.opcode];
        auto args = std::span(block.step_operands).subspan(step.first, step.count);
        auto missing = state[pc] & AllFlags;
        if (missing & x86_flags_read(op)) {
            return pc;
        }
        if (op.form == F::Jump) {
            merge(static_cast<uint32_t>(args[0].value), missing);
            if (op.name == "jmp") {
                continue;
            }
        }
        merge(pc + 1, x86_undefined_after(op, args, missing));
    }
    return {};
}
} // namespace yugo::cfg
#endif
