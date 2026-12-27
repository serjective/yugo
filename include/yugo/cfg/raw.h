#ifndef YUGO_CFG_RAW_H
#define YUGO_CFG_RAW_H
#include "yugo/cfg.h"
#include <array>
#include <optional>

namespace yugo::cfg {
enum class RawShape {
    Void,
    Int,
    UInt,
    Byte,
    String,
    Bytes,
    T,
    PointerT,
    ConstPointerT,
    PointerU,
    ConstPointerU,
    VoidPointer,
    BytePointer,
    ConstBytePointer,
    UninitT,
    ManualT,
    InoutUninitT,
    InoutManualT,
    BorrowManualT,
    BorrowAllocator,
    RefT,
    MutRefT,
    LocalT,
    ReadSpanT,
    WriteSpanT,
    ByteSpan,
    BorrowU,
    InoutU,
    U32,
    U64,
    I64,
    Bool,
    AtomicT,
    BorrowAtomicT,
    InoutAtomicT,
    BorrowAtomicU32,
    CellT,
    BorrowCellT,
    InoutCellT,
    ExchangeT,
    U,
    F32,
    F32x4,
    UIntU32,
    U32F64F64,
    OutT
};
enum class RawConstraint { None, Copyable, Bitwise, Atomic, AtomicInteger, Integer, Floating };
struct RawContract {
    std::string_view name;
    unsigned generics = 0;
    RawConstraint constraint = RawConstraint::None;
    bool safe = false;
    RawShape result = RawShape::Void;
    std::vector<RawShape> parameters;
};
inline const RawContract& raw_contract(RawOp op) {
    using enum RawShape;
    switch (op) {
#define YUGO_RAW(op, name, decl, generics, constraint, safe, result, ...)                          \
    case RawOp::op: {                                                                              \
        static const RawContract contract{name, generics, RawConstraint::constraint,               \
                                          safe, result,   {__VA_ARGS__}};                          \
        return contract;                                                                           \
    }
#include "yugo/raw.def"
#undef YUGO_RAW
    case RawOp::None:
        break;
    }
    static const RawContract invalid;
    return invalid;
}
inline bool raw_float(RawOp op) {
    return op >= RawOp::FloatSqrt && op <= RawOp::FloatFromBits;
}
inline bool raw_view(RawOp op) {
    return (op >= RawOp::Ref && op <= RawOp::AnchoredWriteSpan) || op == RawOp::SliceRead ||
           op == RawOp::AtomicMutRef || op == RawOp::CellMutRef || op == RawOp::AnchoredLocal;
}
// A Local views storage allocated apart from its anchor (a region's chunks): replacing or
// moving the anchor's own storage leaves it valid, so the anchor's storage may hold it.
inline bool raw_detached(RawOp op) {
    return op == RawOp::AnchoredLocal;
}
inline bool raw_views(RawOp op) {
    return op == RawOp::Cast || op == RawOp::CastConst || op == RawOp::Initialize ||
           op == RawOp::Take || op == RawOp::Destroy || op == RawOp::Uninit ||
           op == RawOp::AnchoredRef || op == RawOp::AnchoredMutRef || op == RawOp::AnchoredTake ||
           op == RawOp::AnchoredLocal || op == RawOp::LocalShare;
}
inline bool raw_thin(RawOp op) {
    return op == RawOp::Cast || op == RawOp::CastConst || op == RawOp::Erase ||
           op == RawOp::FromVoid || op == RawOp::AsConst || op == RawOp::Prefetch ||
           op == RawOp::PrefetchWrite;
}
inline bool raw_any_scoped(RawOp op) {
    // Operations on thin pointer values never store their pointees.
    return raw_thin(op) || op == RawOp::Size || op == RawOp::Alignment || op == RawOp::Stride ||
           op == RawOp::SpanBase || op == RawOp::AnchoredReadSpan || op == RawOp::Initialize ||
           op == RawOp::Destroy || op == RawOp::AnchoredRef || op == RawOp::AnchoredMutRef ||
           op == RawOp::AnchoredTake || op == RawOp::AnchoredLocal || op == RawOp::LocalShare ||
           op == RawOp::Anchor;
}
inline bool raw_anchored(RawOp op) {
    return (op >= RawOp::AnchoredRef && op <= RawOp::AnchoredWriteSpan) ||
           op == RawOp::AnchoredLocal;
}
inline BorrowContract raw_borrow_contract(RawOp op) {
    if (op == RawOp::AnchoredTake || op == RawOp::Anchor) {
        return {{1}};
    }
    if (op == RawOp::Take) {
        return {{0}}; // A taken view keeps only its raw pointer's (trusted) provenance.
    }
    if (op == RawOp::LocalShare) {
        return {{0}}; // The shared view keeps the Local's own loans.
    }
    if (op == RawOp::Uninit) {
        BorrowContract independent;
        independent.independent = true;
        return independent;
    }
    return {raw_view(op) ? std::vector<BorrowSource>{raw_anchored(op) ? 1u : 0u}
                         : std::vector<BorrowSource>{}};
}
// C11 ordering codes accepted by each atomic operand. Loads cannot release,
// stores cannot acquire, and a failed compare-exchange is a load.
inline bool atomic_ordering_allowed(RawOp op, bool failure, uint64_t code) {
    bool load = op == RawOp::AtomicLoad || op == RawOp::AtomicLoadAt || failure;
    bool store = op == RawOp::AtomicStore || op == RawOp::AtomicStoreAt;
    return code == 0 || code == 5 || (code == 2 && !store) || (code == 3 && !load) ||
           (code == 4 && !load && !store);
}
inline bool raw_atomic_update(RawOp op) {
    return op >= RawOp::AtomicExchange && op <= RawOp::AtomicFetchMin;
}
inline bool raw_gpu_host(RawOp op) {
    return (op >= RawOp::GpuAvailable && op <= RawOp::GpuPointer) ||
           (op >= RawOp::GpuWaitProfiled && op <= RawOp::GpuTimingRange);
}
inline bool raw_gpu_atomic(RawOp op) {
    return op >= RawOp::GpuAtomic && op <= RawOp::GpuAtomicStore;
}
inline bool raw_matrix(RawOp op) {
    return op >= RawOp::GpuMatrixMultiply && op <= RawOp::GpuMatrixCoordinate;
}
// Operations whose threads wait for one another: the simulator runs their kernels' groups
// as interpreter threads, and their control flow must be uniform (E0609). A matrix
// coordinate is the calling lane's alone.
inline bool raw_subgroup(RawOp op) {
    return op == RawOp::MetalSimdSum || op == RawOp::GpuSubgroup ||
           op == RawOp::GpuSubgroupBallot || (raw_matrix(op) && op != RawOp::GpuMatrixCoordinate);
}
inline bool raw_collective(RawOp op) {
    return op == RawOp::GpuBarrier || raw_subgroup(op);
}
// These operations require whole subgroups even in a partial dispatch group.
inline bool raw_full_subgroup(RawOp op) {
    return raw_matrix(op);
}
inline bool raw_texture(RawOp op) {
    return op == RawOp::GpuTextureRead || op == RawOp::GpuTextureSample;
}
inline bool raw_device_only(RawOp op) {
    return op == RawOp::MetalSimdSum || (op >= RawOp::GpuAtomic && op <= RawOp::GpuAligned) ||
           raw_texture(op);
}
enum class GpuMatrixReduceKind : uint32_t { Sum, Minimum, Maximum };
enum class GpuSubgroupKind : uint32_t {
    Sum,
    Min,
    Max,
    And,
    Or,
    Xor,
    Broadcast,
    BroadcastFirst,
    Shuffle,
    ShuffleDown,
    ShuffleUp,
    ShuffleXor,
    InclusiveSum,
    ExclusiveSum
};
inline const char* gpu_subgroup_name(uint64_t kind) {
    static const char* names[] = {"sum",     "minimum",   "maximum",    "and",       "or",
                                  "xor",     "broadcast", "broadcast",  "shuffle",   "shuffle",
                                  "shuffle", "shuffle",   "prefix sum", "prefix sum"};
    return kind < 14 ? names[kind] : "operation";
}
enum class GpuAtomicKind : uint32_t { Add, Subtract, Min, Max, And, Or, Xor, Exchange };
inline bool raw_bits(RawOp op) {
    return op == RawOp::ReverseBits || (op >= RawOp::CountOnes && op <= RawOp::RotateRight);
}
inline bool raw_x86(RawOp op) {
    return (op >= RawOp::X86Crc32c && op <= RawOp::X86Rdtscp) ||
           (op >= RawOp::X86Sha256rnds2 && op <= RawOp::X86Sha256msg2);
}
inline bool raw_arm64(RawOp op) {
    return (op >= RawOp::Arm64Crc32 && op <= RawOp::Arm64Dsb) ||
           (op >= RawOp::Arm64Sha256h && op <= RawOp::Arm64Sha256su1);
}
// Numeric addresses become fixed only at load time and cannot be evaluated as constants.
inline bool raw_address_value(RawOp op) {
    return op == RawOp::Address || op == RawOp::FromAddress || op == RawOp::IsAligned;
}
inline bool raw_container(RawOp op) {
    return op == RawOp::ContainerOf || op == RawOp::ContainerOfConst;
}
inline std::optional<CpuFeature> raw_cpu_feature(RawOp op) {
    switch (op) {
    case RawOp::Arm64Sha256h:
    case RawOp::Arm64Sha256h2:
    case RawOp::Arm64Sha256su0:
    case RawOp::Arm64Sha256su1:
        return CpuFeature::Sha2;
    case RawOp::X86Sha256rnds2:
    case RawOp::X86Sha256msg1:
    case RawOp::X86Sha256msg2:
        return CpuFeature::Sha;
    case RawOp::X86Crc32c:
        return CpuFeature::Sse42;
    case RawOp::X86Pdep:
    case RawOp::X86Pext:
        return CpuFeature::Bmi2;
    case RawOp::X86Rdtscp:
        return CpuFeature::Rdtscp;
    case RawOp::Arm64Crc32:
    case RawOp::Arm64Crc32c:
        return CpuFeature::Crc;
    case RawOp::Arm64Sdot:
    case RawOp::Arm64Udot:
        return CpuFeature::Dotprod;
    case RawOp::Arm64Usdot:
    case RawOp::Arm64Smmla:
    case RawOp::Arm64Ummla:
    case RawOp::Arm64Usmmla:
        return CpuFeature::I8mm;
    case RawOp::Arm64Aese:
    case RawOp::Arm64Aesd:
    case RawOp::Arm64Aesmc:
    case RawOp::Arm64Aesimc:
    case RawOp::Arm64Pmull:
        return CpuFeature::Aes;
    default:
        return std::nullopt;
    }
}
inline Convention raw_convention(RawShape shape) {
    if (shape == RawShape::BorrowManualT || shape == RawShape::BorrowAllocator ||
        shape == RawShape::BorrowU || shape == RawShape::BorrowAtomicT ||
        shape == RawShape::BorrowAtomicU32 || shape == RawShape::BorrowCellT) {
        return Convention::Borrowing;
    }
    if (shape == RawShape::InoutU || shape == RawShape::InoutAtomicT ||
        shape == RawShape::InoutCellT) {
        return Convention::Inout;
    }
    if (shape == RawShape::OutT) {
        return Convention::Out;
    }
    return shape == RawShape::InoutUninitT || shape == RawShape::InoutManualT ? Convention::Inout
                                                                              : Convention::Owned;
}
inline bool raw_out(RawOp op, size_t i) {
    const auto& parameters = raw_contract(op).parameters;
    return i < parameters.size() && parameters[i] == RawShape::OutT;
}
inline bool raw_consumes(RawOp op, size_t operand) {
    return ((op == RawOp::Initialize || op == RawOp::Replace || op == RawOp::WriteUnaligned) &&
            operand == 1) ||
           ((op == RawOp::Manual || op == RawOp::AssumeInit || op == RawOp::ManualTake ||
             op == RawOp::ManualDestroy || op == RawOp::AtomicNew || op == RawOp::AtomicTake ||
             op == RawOp::CellNew || op == RawOp::CellTake) &&
            operand == 0) ||
           (op == RawOp::GpuDispatch && operand == 7) || (op == RawOp::GpuEncode && operand == 8);
}
// Signature matching uses the owning type universe; MIR never sees semantic IDs.
// Scalar IDs are the shared, stable builtin prefix. No types are created here.
template <class Types, class TypeId>
bool raw_matches(Types& types, TypeId actual, RawShape shape, TypeId t, TypeId u,
                 bool lowered_reference = false) {
    using Kind = decltype(types[actual].kind);
    using enum RawShape;
    if (!types.valid(actual)) {
        return false;
    }
    if (lowered_reference && raw_convention(shape) != Convention::Owned) {
        if (types[actual].kind != Kind::Reference ||
            types.pointer(actual).writable != exclusive(raw_convention(shape))) {
            return false;
        }
        actual = types.pointer(actual).element;
    }
    auto pointer = [&](TypeId element, bool writable) {
        return types[actual].kind == Kind::Pointer && types.pointer(actual).element == element &&
               types.pointer(actual).writable == writable;
    };
    auto cell = [&](TypeId element, bool atomic) {
        return types[actual].kind == Kind::Cell && types.cell(actual).element == element &&
               types.cell(actual).atomic == atomic;
    };
    switch (shape) {
    case Void:
        return actual.value == 1;
    case Int:
        return actual == types.named("Int");
    case UInt:
        return actual == types.named("UInt");
    case I64:
        return actual.value == 6;
    case U64:
        return actual.value == 10;
    case Byte:
        return actual.value == 7;
    case String:
        return actual.value == 13;
    case Bytes:
        return actual.value == 14;
    case U32:
        return actual.value == 9;
    case F32:
        return actual.value == 11;
    case F32x4: {
        if (types[actual].kind != Kind::Tuple) {
            return false;
        }
        const auto& fields = types.record(actual).fields;
        return fields.size() == 4 && fields[0].type.value == 11 && fields[1].type.value == 11 &&
               fields[2].type.value == 11 && fields[3].type.value == 11;
    }
    case UIntU32: {
        if (types[actual].kind != Kind::Tuple) {
            return false;
        }
        const auto& fields = types.record(actual).fields;
        return fields.size() == 2 && fields[0].type.value == 10 && fields[1].type.value == 9;
    }
    case U32F64F64: {
        if (types[actual].kind != Kind::Tuple) {
            return false;
        }
        const auto& fields = types.record(actual).fields;
        return fields.size() == 3 && fields[0].type.value == 9 && fields[1].type.value == 12 &&
               fields[2].type.value == 12;
    }
    case Bool:
        return actual.value == 2;
    case AtomicT:
    case BorrowAtomicT:
    case InoutAtomicT:
        return cell(t, true);
    case BorrowAtomicU32:
        return cell(TypeId{9}, true);
    case CellT:
    case BorrowCellT:
    case InoutCellT:
        return cell(t, false);
    case ExchangeT: {
        if (types[actual].kind != Kind::Tuple) {
            return false;
        }
        const auto& fields = types.record(actual).fields;
        return fields.size() == 2 && fields[0].type == t && fields[1].type.value == 2;
    }
    case T:
        return actual == t;
    case U:
    case BorrowU:
    case InoutU:
        return actual == u;
    case BorrowAllocator:
        return types[actual].kind == Kind::Owner &&
               types.owner(actual).kind == OwnerKind::Allocator;
    case RefT:
    case MutRefT:
    case LocalT:
        return types[actual].kind == Kind::Reference && types.pointer(actual).element == t &&
               types.pointer(actual).writable == (shape != RefT) &&
               types.pointer(actual).owning == (shape == LocalT);
    case ReadSpanT:
    case WriteSpanT:
        return types[actual].kind == Kind::Span && types.span(actual).element == t &&
               types.span(actual).writable == (shape == WriteSpanT);
    case ByteSpan:
        return types[actual].kind == Kind::Span && types.span(actual).element.value == 7 &&
               !types.span(actual).writable;
    case PointerT:
        return pointer(t, true);
    case ConstPointerT:
        return pointer(t, false);
    case PointerU:
        return pointer(u, true);
    case ConstPointerU:
        return pointer(u, false);
    case VoidPointer:
        return pointer(TypeId{1}, true);
    case BytePointer:
        return pointer(TypeId{7}, true);
    case ConstBytePointer:
        return pointer(TypeId{7}, false);
    case OutT:
        return actual == t;
    case UninitT:
    case ManualT:
    case BorrowManualT:
    case InoutUninitT:
    case InoutManualT:
        return types[actual].kind == Kind::ManualStorage &&
               types.manual_storage(actual).element == t &&
               types.manual_storage(actual).initialized ==
                   (shape == ManualT || shape == InoutManualT || shape == BorrowManualT);
    }
    return false;
}
} // namespace yugo::cfg
#endif
