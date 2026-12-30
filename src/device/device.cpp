#include "yugo/device.h"
#include "leaves.h"
#include "uniformity.h"
#include "yugo/cfg/device_builtins.h"
#include "yugo/cfg/matrix.h"
#include "yugo/cfg/raw.h"
#include "yugo/cfg/scalar.h"
#include "yugo/device_backend.h"
#include <algorithm>
#include <bit>
#include <map>
#include <optional>
#include <set>
#include <unordered_set>

namespace yugo::device {
namespace {
using mir::TypeKind;

constexpr uint8_t thread_bit = 1, device_bit = 2, group_bit = 4;
uint8_t space_bit(Space space) {
    return space == Space::Device ? device_bit : space == Space::Group ? group_bit : thread_bit;
}
// A variable's space once inference is done: unknown pointers are a thread's (null).
Space mask_space(uint8_t mask) {
    return mask == device_bit ? Space::Device : mask == group_bit ? Space::Group : Space::Thread;
}
const char* space_text(uint8_t bit) {
    return bit == device_bit  ? "GPU buffer memory"
           : bit == group_bit ? "group memory"
                              : "a thread's own memory";
}
constexpr uint32_t no_location = UINT32_MAX;

class Layer {
    const mir::Module& module_;
    Diagnostics& diagnostics_;
    const DeviceTarget* target_;
    const DeviceBackend* backend_;
    Leaves leaves_;
    Program program_;
    bool failed_ = false;
    size_t reported_ = 0;
    std::set<std::pair<uint32_t, std::string>> seen_;

    struct Reach {
        bool reached = false;
        uint32_t parent = 0;
        SourceSpan call;
        uint32_t kernel = 0;
        bool needs_texture = false; // This function or a callee reads or samples a texture.
    };
    std::vector<Reach> reach_;
    std::vector<uint32_t> order_;
    std::vector<uint8_t> contextual_;

    void report(std::string code, std::string message, SourceSpan span, uint32_t function,
                std::vector<std::string> notes = {}) {
        failed_ = true;
        if (!seen_.insert({function, message}).second || reported_ >= 32) {
            return;
        }
        ++reported_;
        std::vector<Label> labels;
        for (auto at = function; reach_[at].parent && labels.size() < 8; at = reach_[at].parent) {
            labels.push_back(
                {reach_[at].call, "called from " + module_.functions[reach_[at].parent].name});
        }
        const auto& kernel = module_.entries[reach_[function].kernel];
        auto from = kernel.stage == cfg::EntryStage::Compute
                        ? std::string("kernel ")
                        : std::string(cfg::entry_stage_name(kernel.stage)) + " function ";
        labels.push_back({kernel.span, "reached from " + from + kernel.name});
        diagnostics_.emit({Severity::Error,
                           std::move(code),
                           std::move(message),
                           span,
                           std::move(labels),
                           std::move(notes),
                           {}});
    }
    bool print_call(const mir::Instruction& in) const {
        if (in.op != mir::Op::Call || !in.callee) {
            return false;
        }
        const auto& name = module_.functions[in.callee.value].name;
        return name == "core.print_value" || name.starts_with("core.print_value<");
    }
    bool contextual(uint32_t function, uint32_t depth = 0) {
        if (contextual_.empty()) {
            contextual_.assign(module_.functions.size(), 0);
        }
        if (contextual_[function] || depth > 32) {
            return contextual_[function] == 2;
        }
        contextual_[function] = 1;
        for (const auto& block : module_.functions[function].blocks) {
            for (const auto& in : block.instructions) {
                bool slot = in.op == mir::Op::Raw && (in.raw == cfg::RawOp::ContextSlot ||
                                                      in.raw == cfg::RawOp::ContextClaimed);
                if (slot || (in.op == mir::Op::Call && in.callee &&
                             module_.functions[in.callee.value].name.starts_with("core.") &&
                             contextual(in.callee.value, depth + 1))) {
                    contextual_[function] = 2;
                    return true;
                }
            }
        }
        return false;
    }
    bool host_call(const mir::Instruction& in) {
        return in.op == mir::Op::Call && in.callee &&
               module_.functions[in.callee.value].name.starts_with("core.") &&
               contextual(in.callee.value);
    }
    bool leaf_call(const mir::Instruction& in) {
        if (print_call(in) || host_call(in)) {
            return true;
        }
        if (in.op != mir::Op::Call || !in.callee || !backend_) {
            return false;
        }
        const auto& callee = module_.functions[in.callee.value];
        return callee.device_builtin != cfg::DeviceBuiltin::None &&
               module_.types.scalar(callee.result) &&
               module_.types[callee.result].kind == mir::TypeKind::Float &&
               backend_->native_builtin(callee.device_builtin,
                                        cfg::float_format_of(module_.types, callee.result));
    }
    void partition() {
        reach_.assign(module_.functions.size(), {});
        std::vector<uint32_t> work;
        for (uint32_t k = 0; k < module_.entries.size(); ++k) {
            auto function = module_.entries[k].function.value;
            if (!reach_[function].reached) {
                reach_[function] = {true, 0, {}, k};
                work.push_back(function);
                order_.push_back(function);
            }
        }
        // The MIR table puts compute entries first. This LIFO traversal therefore
        // reaches every shader helper from a graphics root before processing kernels.
        // A helper shared with compute must obey the graphics-stage restrictions.
        while (!work.empty()) {
            auto function = work.back();
            work.pop_back();
            for (const auto& block : module_.functions[function].blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op != mir::Op::Call || !in.callee || leaf_call(in)) {
                        continue;
                    }
                    auto& target = reach_[in.callee.value];
                    if (!target.reached) {
                        target = {true, function, in.span, reach_[function].kernel};
                        work.push_back(in.callee.value);
                        order_.push_back(in.callee.value);
                    }
                }
            }
        }
        std::vector<uint8_t> color(module_.functions.size(), 0);
        for (auto root : order_) {
            if (color[root]) {
                continue;
            }
            struct Frame {
                uint32_t function;
                size_t block = 0, instruction = 0;
            };
            std::vector<Frame> stack{{root}};
            color[root] = 1;
            while (!stack.empty()) {
                auto& frame = stack.back();
                const auto& blocks = module_.functions[frame.function].blocks;
                if (frame.block >= blocks.size()) {
                    const bool needs_texture = reach_[frame.function].needs_texture;
                    color[frame.function] = 2;
                    stack.pop_back();
                    if (!stack.empty()) {
                        reach_[stack.back().function].needs_texture |= needs_texture;
                    }
                    continue;
                }
                const auto& instructions = blocks[frame.block].instructions;
                if (frame.instruction >= instructions.size()) {
                    ++frame.block;
                    frame.instruction = 0;
                    continue;
                }
                const auto& in = instructions[frame.instruction++];
                if (in.op == mir::Op::Raw && cfg::raw_texture(in.raw)) {
                    reach_[frame.function].needs_texture = true;
                }
                if (in.op != mir::Op::Call || !in.callee || leaf_call(in)) {
                    continue;
                }
                auto callee = in.callee.value;
                if (color[callee] == 1) {
                    std::string cycle;
                    for (const auto& member : stack) {
                        cycle += module_.functions[member.function].name + " -> ";
                    }
                    report("E0605", "device code cannot recurse", in.span, frame.function,
                           {cycle + module_.functions[callee].name,
                            "GPU threads have no call stack for recursion; use a loop"});
                } else if (!color[callee]) {
                    color[callee] = 1;
                    stack.push_back({callee});
                } else {
                    reach_[frame.function].needs_texture |= reach_[callee].needs_texture;
                }
            }
        }
    }

    std::string unsupported_type(mir::TypeId type, unsigned depth = 0) {
        if (depth > 32) {
            return "";
        }
        const auto& t = module_.types[type];
        switch (t.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::Integer:
        case TypeKind::Char:
        case TypeKind::String:
            return "";
        case TypeKind::Float:
            if (target_) {
                const auto& caps = target_->capabilities;
                switch (cfg::float_format_of(module_.types, type)) {
                case cfg::FloatFormat::Binary16:
                    return caps.f16 ? "" : "f16";
                case cfg::FloatFormat::BFloat16:
                    return caps.bf16 ? "" : "bf16";
                case cfg::FloatFormat::Binary32:
                    return "";
                case cfg::FloatFormat::Binary64:
                    return caps.f64 ? "" : "f64";
                }
            }
            return "";
        case TypeKind::Record:
        case TypeKind::Tuple: {
            const auto& record = module_.types.record(type);
            // Packed/aligned records and FixedColumns have no device layout; kernels take column spans.
            if (record.union_layout || record.c_layout.explicit_layout || record.alignment ||
                record.column_storage) {
                return t.name;
            }
            if (record.simd && module_.types.array(record.fields[0].type).count > 4) {
                return "vector:" + t.name;
            }
            for (const auto& field : record.fields) {
                if (auto inner = unsupported_type(field.type, depth + 1); !inner.empty()) {
                    return inner;
                }
            }
            return module_.types.needs_drop(type) ? t.name : "";
        }
        case TypeKind::Enum:
            if (module_.types.enumeration(type).representation) {
                return t.name; // Device code does not support @repr enums.
            }
            for (const auto& variant : module_.types.enumeration(type).variants) {
                if (variant.payload) {
                    if (auto inner = unsupported_type(variant.payload, depth + 1); !inner.empty()) {
                        return inner;
                    }
                }
            }
            return module_.types.needs_drop(type) ? t.name : "";
        case TypeKind::Array:
            return unsupported_type(module_.types.array(type).element, depth + 1);
        case TypeKind::Pointer:
        case TypeKind::Reference:
            return unsupported_type(module_.types.pointer(type).element, depth + 1);
        case TypeKind::Span:
            return unsupported_type(module_.types.span(type).element, depth + 1);
        case TypeKind::ManualStorage:
            return unsupported_type(module_.types.manual_storage(type).element, depth + 1);
        default:
            return t.name;
        }
    }
    static bool raw_allowed(cfg::RawOp op) {
        using enum cfg::RawOp;
        switch (op) {
        case Size:
        case Alignment:
        case Stride:
        case Cast:
        case CastConst:
        case Erase:
        case FromVoid:
        case AsConst:
        case Offset:
        case OffsetConst:
        case Initialize:
        case ReadCopy:
        case Take:
        case Replace:
        case Destroy:
        case Uninit:
        case Zeroed:
        case UninitPointer:
        case AssumeInit:
        case Manual:
        case ManualPointer:
        case ManualTake:
        case ManualDestroy:
        case ManualCopy:
        case ReadUnaligned:
        case WriteUnaligned:
        case Ref:
        case MutRef:
        case ReadSpan:
        case WriteSpan:
        case AnchoredRef:
        case AnchoredMutRef:
        case AnchoredReadSpan:
        case AnchoredWriteSpan:
        case AnchoredTake:
        case OffsetOf:
        case SliceRead:
        case SpanBase:
        case CountOnes:
        case LeadingZeros:
        case TrailingZeros:
        case ReverseBits:
        case ByteSwap:
        case RotateLeft:
        case RotateRight:
        case FloatSqrt:
        case FloatFma:
        case FloatFloor:
        case FloatCeil:
        case FloatTrunc:
        case FloatRound:
        case FloatRoundEven:
        case FloatAbs:
        case FloatCopySign:
        case FloatMinimum:
        case FloatMaximum:
        case FloatMinimumNumber:
        case FloatMaximumNumber:
        case FloatBits:
        case FloatFromBits:
        case GpuAtomic:
        case GpuAtomicCompareExchange:
        case GpuAtomicLoad:
        case GpuAtomicStore:
        case GpuBarrier:
        case MetalSimdSum:
        case GpuSubgroup:
        case GpuSubgroupBallot:
        case GpuMatrixMultiply:
        case GpuMatrixConvert:
        case GpuMatrixReduce:
        case GpuMatrixLoad:
        case GpuMatrixStore:
        case GpuMatrixCoordinate:
        case Prefetch:
        case PrefetchWrite:
        case GpuTextureRead:
        case GpuTextureSample:
        case GpuAligned:
            return true;
        default:
            return false;
        }
    }
    void check_matrix(uint32_t index, const mir::Instruction& in) {
        using enum cfg::RawOp;
        const auto& function = module_.functions[index];
        const auto& types = module_.types;
        const auto& caps = target_ ? target_->capabilities : reference_device_capabilities();
        auto target_name = target_ ? target_->name : std::string("the GPU");
        if (!caps.matrix.side) {
            report("E0604", "subgroup matrices are not available on " + target_name, in.span, index,
                   {"use a target with a matrix profile (metal3.1, sm_80), or plain loops"});
            return;
        }
        auto element = [&](mir::TypeId fragment) {
            return types.array(types.record(fragment).fields[0].type).element;
        };
        mir::TypeId t{in.element_type.value}, u{in.target_type.value};
        if (in.raw == GpuMatrixMultiply) {
            auto input = element(types.record(t).fields[0].type), output = element(u);
            auto format = [&](mir::TypeId type) {
                return cfg::matrix_element(cfg::float_format_of(types, type));
            };
            if (!cfg::matrix_supports(caps.matrix, format(input), format(output))) {
                report("E0604",
                       target_name + " does not multiply " + types[input].name +
                           " fragments into " + types[output].name + " accumulators",
                       in.span, index,
                       {"the target module's gpuMatrix constants name the pairs it multiplies"});
            }
        } else if (in.raw == GpuMatrixReduce) {
            auto kind = constant_integer(function, in.operands[0]);
            if (!kind || *kind > uint64_t(cfg::GpuMatrixReduceKind::Maximum)) {
                report("E0603", "a fragment reduction's kind must be a literal code from 0 to 2",
                       in.span, index);
            }
        } else if (in.raw == GpuMatrixCoordinate) {
            auto lanes = cfg::matrix_lane_elements(caps);
            auto k = constant_integer(function, in.operands[0]);
            if (!k || *k >= lanes) {
                report("E0603",
                       "a fragment coordinate's element must be a literal below " +
                           std::to_string(lanes),
                       in.span, index);
            }
        }
    }
    void check_subgroup(uint32_t index, const mir::Instruction& in) {
        using Kind = cfg::GpuSubgroupKind;
        const auto& function = module_.functions[index];
        const auto& types = module_.types;
        if (target_ && !target_->capabilities.simd_width) {
            report("E0604",
                   "subgroup operations need a fixed subgroup width; " + target_->name +
                       "'s varies",
                   in.span, index);
            return;
        }
        if (in.raw == cfg::RawOp::MetalSimdSum) {
            if (!target_ || target_->api != DeviceApi::Metal) {
                report("E0604", "metal.simd_sum requires a Metal GPU target", in.span, index,
                       {"use gpu.subgroup_sum for a portable reduction"});
            }
            return;
        }
        if (in.raw == cfg::RawOp::GpuSubgroupBallot) {
            return;
        }
        auto kind = constant_integer(function, in.operands[0]);
        if (!kind || *kind > uint64_t(Kind::ExclusiveSum)) {
            report("E0603", "a subgroup operation's kind must be a literal code from 0 to 13",
                   in.span, index);
            return;
        }
        mir::TypeId element{in.element_type.value};
        bool integer = types[element].kind == TypeKind::Integer && types.numeric(element).bits == 32;
        bool floating = element == mir::builtin(mir::Builtin::F32);
        // Widen narrow floats before reduction or each tree step would round to 16 bits.
        bool narrow = element == mir::builtin(mir::Builtin::F16) ||
                      element == mir::builtin(mir::Builtin::BF16);
        bool boolean = element == mir::builtin(mir::Builtin::Bool);
        auto k = Kind(*kind);
        bool sum = k == Kind::Sum || k == Kind::InclusiveSum || k == Kind::ExclusiveSum;
        bool choose = k == Kind::Min || k == Kind::Max;
        bool bitwise = k == Kind::And || k == Kind::Or || k == Kind::Xor;
        if (sum && narrow) {
            report("E0603",
                   std::string("subgroup ") + cfg::gpu_subgroup_name(*kind) + "s of '" +
                       types[element].name + "' values would round at every step",
                   in.span, index,
                   {"widen to f32 first: gpu.subgroup_sum(f32(value)), and narrow the result"});
            return;
        }
        bool valid = sum       ? integer || floating
                     : choose  ? integer || floating || narrow
                     : bitwise ? integer || boolean
                               : integer || floating || narrow || boolean;
        if (!valid) {
            report("E0603",
                   std::string("subgroup ") + cfg::gpu_subgroup_name(*kind) + " takes " +
                       (sum       ? "i32, u32 or f32"
                        : choose  ? "i32, u32, f32, f16 or bf16"
                        : bitwise ? "i32, u32 or Bool"
                                  : "i32, u32, f32, f16, bf16 or Bool") +
                       " values, not '" + types[element].name + "'",
                   in.span, index);
        }
    }
    static std::optional<uint64_t> constant_integer(const mir::Function& function,
                                                    LocalId local) {
        std::optional<uint64_t> value;
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.result == local) {
                    if (in.op != mir::Op::Constant || value) {
                        return std::nullopt;
                    }
                    value = in.integer;
                }
            }
        }
        return value;
    }
    void check_atomic(uint32_t index, const mir::Instruction& in) {
        using enum cfg::RawOp;
        using Kind = cfg::GpuAtomicKind;
        const auto& function = module_.functions[index];
        const auto& types = module_.types;
        mir::TypeId element{in.element_type.value};
        auto target_name = target_ ? target_->name : std::string("the GPU");
        std::optional<uint64_t> kind;
        if (in.raw == GpuAtomic) {
            kind = constant_integer(function, in.operands[0]);
            if (!kind || *kind > uint64_t(Kind::Exchange)) {
                report("E0603", "a GPU atomic's operation must be a literal code from 0 to 7",
                       in.span, index);
                return;
            }
        }
        static const char* names[] = {"add",  "subtract", "minimum", "maximum",
                                      "and", "or",       "xor",     "exchange"};
        if (element == mir::builtin(mir::Builtin::F32)) {
            if (kind && (*kind == uint64_t(Kind::And) || *kind == uint64_t(Kind::Or) ||
                         *kind == uint64_t(Kind::Xor))) {
                report("E0603", std::string("atomic ") + names[*kind] + " needs integer elements",
                       in.span, index);
            } else if (kind && (*kind == uint64_t(Kind::Min) || *kind == uint64_t(Kind::Max))) {
                report("E0604",
                       std::string("atomic ") + names[*kind] + " of f32 is not available on " +
                           target_name,
                       in.span, index, {"use a compare_exchange loop, or integer elements"});
            } else if (target_ && !target_->capabilities.f32_atomics) {
                report("E0604", "f32 atomics are not available on " + target_name, in.span, index);
            }
            return;
        }
        if (types[element].kind == TypeKind::Integer) {
            auto bits = types.numeric(element).bits;
            if (bits == 64) {
                if (target_ && target_->api == DeviceApi::Cuda &&
                    target_->capabilities.int64_atomics) {
                    return;
                }
                report("E0604",
                       target_ && !target_->capabilities.int64_atomics
                           ? "64-bit atomics are not available on " + target_name
                           : std::string("64-bit GPU atomics are not supported yet"),
                       in.span, index);
                return;
            }
            if (bits == 32) {
                return;
            }
        }
        report("E0603",
               "GPU atomics operate on i32, u32 and f32, not '" + types[element].name + "'",
               in.span, index);
    }
    static std::string unsupported_operation(mir::Op op) {
        switch (op) {
        case mir::Op::Constant:
        case mir::Op::Load:
        case mir::Op::Move:
        case mir::Op::Store:
        case mir::Op::Drop:
        case mir::Op::Unary:
        case mir::Op::Binary:
        case mir::Op::LaneUnary:
        case mir::Op::LaneBinary:
        case mir::Op::Cast:
        case mir::Op::Call:
        case mir::Op::SpanFromArray:
        case mir::Op::SpanSplit:
        case mir::Op::SpanReadOnly:
        case mir::Op::SpanReborrow:
        case mir::Op::SpanCount:
        case mir::Op::Trap:
        case mir::Op::Construct:
        case mir::Op::ArrayRepeat:
        case mir::Op::Variant:
        case mir::Op::Tag:
        case mir::Op::PlaceTag:
        case mir::Op::ExtractPayload:
        case mir::Op::Unpack:
        case mir::Op::Address:
        case mir::Op::Assert:
        case mir::Op::GpuNative:
        case mir::Op::Raw:
            return "";
        case mir::Op::Print:
            return "print is not available on the GPU";
        case mir::Op::FunctionAddress:
        case mir::Op::IndirectCall:
        case mir::Op::CallableConsume:
            return "function pointers and erased callables cannot run on the GPU";
        case mir::Op::DynamicBorrow:
        case mir::Op::DynamicErase:
        case mir::Op::DynamicUpcast:
        case mir::Op::DynamicCall:
            return "dynamic protocol values cannot run on the GPU";
        case mir::Op::ThreadSpawn:
        case mir::Op::ThreadJoin:
            return "threads cannot be started on the GPU";
        case mir::Op::GpuSubmit:
        case mir::Op::GpuHandle:
            return "a kernel cannot submit GPU work";
        case mir::Op::KernelReference:
            return "a kernel cannot dispatch kernels";
        case mir::Op::CoroutinePoll:
        case mir::Op::CoroutineContext:
        case mir::Op::CoroutineInput:
        case mir::Op::CoroutineYield:
        case mir::Op::CoroutineRequest:
            return "async functions and generators cannot run on the GPU";
        case mir::Op::Asm:
            return "inline assembly cannot run on the GPU";
        default:
            return "allocation, ARC owners, storage and guards are not available on the GPU";
        }
    }
    const std::string* literal(const mir::Function& function, LocalId local) {
        const std::string* text = nullptr;
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.result == local) {
                    if (in.op != mir::Op::Constant || text) {
                        return nullptr;
                    }
                    text = &module_.constant_text(in);
                }
            }
        }
        return text;
    }
    size_t native_bytes_ = 0;
    void check_native(uint32_t index, const mir::Instruction& in, cfg::EntryStage stage) {
        const auto* block = cfg::gpu_native(module_.functions[index], in);
        if (!block || block->dialect != cfg::GpuDialect::Msl) {
            report("E0617", "unsupported native GPU dialect", in.span, index);
        } else if (stage != cfg::EntryStage::Compute) {
            report("E0603", "gpu.native requires a compute kernel", in.span, index);
        } else if (module_.gpu_is_simulator) {
            report("E0617", "inline MSL cannot run in the GPU simulator", in.span, index,
                   {"select a Yugo fallback with const if target.gpu_is_simulator"});
        } else if (!target_ || target_->api != DeviceApi::Metal) {
            report("E0604", "inline MSL requires a Metal GPU target", in.span, index,
                   {"select this implementation with const if target.gpu_is_metal"});
        } else {
            // One helper per native site, shared by its address-space specializations.
            native_bytes_ += block->text.size() + 128 + 32 * block->names.size();
            if (native_bytes_ > 4 * 1024 * 1024) {
                report("E0900", "GPU templates exceed the 4 MiB program budget", in.span, index);
            }
        }
    }
    void profile(uint32_t index) {
        const auto& function = module_.functions[index];
        auto target_name = target_ ? target_->name : std::string("the GPU");
        const auto stage = module_.entries[reach_[index].kernel].stage;
        if (function.coroutine) {
            report("E0603", "async functions and generators cannot run on the GPU", function.span,
                   index);
            return;
        }
        for (const auto& parameter : function.parameters) {
            if (parameter.convention == mir::Convention::Out) {
                report("E0603", "out parameters cannot run on the GPU", function.span, index);
                return;
            }
        }
        for (size_t l = 1; l < function.locals.size(); ++l) {
            const auto& local = function.locals[l];
            auto rejected = unsupported_type(local.type);
            if (!rejected.empty() && module_.types[local.type].kind == TypeKind::Function) {
                report("E0603", "function pointers and erased callables cannot run on the GPU",
                       local.span, index,
                       {"pass a closure through a generic parameter (`F: Call<...>`) instead"});
            } else if (rejected == "f64") {
                report("E0604", "f64 is not available on " + target_name, local.span, index,
                       {"Metal GPUs have no double precision; use f32"});
            } else if (rejected.starts_with("vector:")) {
                report("E0604",
                       "'" + rejected.substr(7) + "' is not available on " + target_name +
                           ": GPU vectors hold 2 to 4 lanes",
                       local.span, index,
                       {"use vectors of at most 4 lanes, or an array, in device code"});
            } else if (rejected == "f16" || rejected == "bf16") {
                report(
                    "E0604", rejected + " is not available on " + target_name, local.span, index,
                    {"use f32 or choose a GPU target with " + rejected + " arithmetic (metal3.1)"});
            } else if (!rejected.empty()) {
                report("E0603", "values of type '" + rejected + "' cannot exist on the GPU",
                       local.span, index,
                       {"device code holds plain data, views and references; allocation, ARC "
                        "owners, destructors and dynamic values stay on the host"});
            }
        }
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                auto check_place = [&](const mir::Place& place) {
                    if (place.base.is_global()) {
                        report("E0603", "global variables are not available on the GPU", in.span,
                               index, {"pass the value to the kernel as an argument"});
                    }
                };
                check_place(in.place);
                if (print_call(in)) {
                    report("E0603", "print is not available on the GPU", in.span, index);
                    continue;
                }
                if (host_call(in)) {
                    report("E0603",
                           "'" + module_.functions[in.callee.value].name +
                               "' uses this thread's contextual handlers, which the GPU does "
                               "not have",
                           in.span, index,
                           {"core.Alloc, core.Log and core.Console are host-only; pass results "
                            "to the kernel instead"});
                    continue;
                }
                if (auto reason = unsupported_operation(in.op); !reason.empty()) {
                    report("E0603", reason, in.span, index);
                    continue;
                }
                if (in.tail) {
                    report("E0603", "guaranteed tail calls ('become') cannot run on the GPU",
                           in.span, index);
                    continue;
                }
                if (stage != cfg::EntryStage::Compute && in.op == mir::Op::Raw) {
                    const char* operation = in.raw == cfg::RawOp::GpuBarrier ? "barriers"
                                            : cfg::raw_matrix(in.raw)        ? "subgroup matrices"
                                            : cfg::raw_subgroup(in.raw)      ? "subgroup operations"
                                            : cfg::raw_gpu_atomic(in.raw)    ? "atomics"
                                                                             : nullptr;
                    if (operation) {
                        report("E0603",
                               std::string(operation) + " are not available in " +
                                   std::string(cfg::entry_stage_name(stage)) + " functions",
                               in.span, index);
                        continue;
                    }
                }
                if (in.op == mir::Op::GpuNative) {
                    check_native(index, in, stage);
                } else if (in.op == mir::Op::Raw && !raw_allowed(in.raw)) {
                    report("E0603",
                           std::string("'") + std::string(cfg::raw_contract(in.raw).name) +
                               "' is not available on the GPU",
                           in.span, index);
                } else if (in.op == mir::Op::Raw && cfg::raw_gpu_atomic(in.raw)) {
                    check_atomic(index, in);
                } else if (in.op == mir::Op::Raw && cfg::raw_matrix(in.raw)) {
                    check_matrix(index, in);
                } else if (in.op == mir::Op::Raw && cfg::raw_subgroup(in.raw)) {
                    check_subgroup(index, in);
                } else if (in.op == mir::Op::Call) {
                    const auto& callee = module_.functions[in.callee.value];
                    if (callee.external || callee.blocks.empty()) {
                        report("E0603",
                               "foreign function '" + callee.name + "' cannot run on the GPU",
                               in.span, index);
                    }
                } else if (in.op == mir::Op::Trap && !literal(function, in.operands[0])) {
                    report("E0603", "a GPU trap message must be a string literal", in.span, index);
                } else if (in.op == mir::Op::Constant && function.locals[in.result.value].type ==
                                                             mir::builtin(mir::Builtin::String)) {
                    // Literal trap messages stay on the host; other uses are checked below.
                } else if (in.op == mir::Op::Constant && function.locals[in.result.value].type ==
                                                             mir::builtin(mir::Builtin::Bytes)) {
                    report("E0603", "byte strings are not available on the GPU", in.span, index);
                }
            }
            const auto& terminator = block.terminator;
            if (terminator.kind == mir::TermKind::Suspend ||
                terminator.kind == mir::TermKind::Cancel) {
                report("E0603", "async functions and generators cannot run on the GPU",
                       terminator.span, index);
            }
        }
        // A StaticString may only feed traps: the device never holds text.
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == mir::Op::Trap) {
                    continue;
                }
                for (auto operand : in.operands) {
                    if (function.locals[operand.value].type == mir::builtin(mir::Builtin::String)) {
                        report("E0603", "strings are not available on the GPU", in.span, index,
                               {"only literal trap messages may appear in device code"});
                    }
                }
            }
        }
    }

    struct Var {
        uint32_t parent;
        uint8_t mask = 0;
        SourceSpan origins[3];
    };
    struct Analysis {
        uint32_t function;
        std::vector<Var> vars;
        std::vector<uint32_t> base;
        std::vector<uint32_t> location;
        uint32_t function_index = 0;
    };
    std::map<std::pair<uint32_t, std::vector<Space>>, uint32_t> instances_;
    struct Summary {
        std::vector<uint8_t> result;
        std::vector<uint8_t> parameters;
    };
    std::vector<Summary> summaries_;
    std::set<uint32_t> active_;

    uint32_t find(Analysis& a, uint32_t v) {
        while (a.vars[v].parent != v) {
            a.vars[v].parent = a.vars[a.vars[v].parent].parent;
            v = a.vars[v].parent;
        }
        return v;
    }
    void join(Analysis& a, uint32_t x, uint32_t y) {
        x = find(a, x);
        y = find(a, y);
        if (x == y) {
            return;
        }
        a.vars[y].parent = x;
        a.vars[x].mask |= a.vars[y].mask;
        for (size_t i = 0; i < 3; ++i) {
            if (a.vars[y].origins[i].file && !a.vars[x].origins[i].file) {
                a.vars[x].origins[i] = a.vars[y].origins[i];
            }
        }
    }
    void seed(Analysis& a, uint32_t v, uint8_t mask, SourceSpan origin) {
        v = find(a, v);
        a.vars[v].mask |= mask;
        for (size_t i = 0; i < 3; ++i) {
            if ((mask & (1u << i)) && !a.vars[v].origins[i].file) {
                a.vars[v].origins[i] = origin;
            }
        }
    }
    void unify(Analysis& a, mir::TypeId type, uint32_t x, unsigned ha, uint32_t y, unsigned hb) {
        const auto& types = module_.types;
        switch (types[type].kind) {
        case TypeKind::Pointer:
        case TypeKind::Reference:
        case TypeKind::Span:
            join(a, x, y);
            if (ha < pointee_depth && hb < pointee_depth) {
                unify(a, pointee(types, type), x + 1, ha + 1, y + 1, hb + 1);
            }
            break;
        case TypeKind::Record:
        case TypeKind::Tuple:
            for (const auto& field : types.record(type).fields) {
                unify(a, field.type, x, ha, y, hb);
                x += leaves_.count(field.type, ha);
                y += leaves_.count(field.type, hb);
            }
            break;
        case TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                if (variant.payload) {
                    unify(a, variant.payload, x, ha, y, hb);
                    x += leaves_.count(variant.payload, ha);
                    y += leaves_.count(variant.payload, hb);
                }
            }
            break;
        case TypeKind::Array:
            unify(a, types.array(type).element, x, ha, y, hb);
            break;
        case TypeKind::ManualStorage:
            unify(a, types.manual_storage(type).element, x, ha, y, hb);
            break;
        default:
            break;
        }
    }
    // Two pointer-like values whose pointees may differ in type (raw casts): their own
    // spaces join; pointees join only when the same type, and must otherwise hold no
    // pointers.
    void unify_pointer(Analysis& a, mir::TypeId xt, uint32_t x, unsigned hx, mir::TypeId yt,
                       uint32_t y, unsigned hy, SourceSpan span) {
        join(a, x, y);
        auto xe = pointee(module_.types, xt), ye = pointee(module_.types, yt);
        if (hx >= pointee_depth || hy >= pointee_depth) {
            return;
        }
        if (xe == ye) {
            unify(a, xe, x + 1, hx + 1, y + 1, hy + 1);
        } else if (leaves_.count(xe, hx + 1) || leaves_.count(ye, hy + 1)) {
            report("E0606",
                   "a raw cast between pointers to values holding pointers hides "
                   "their GPU address spaces",
                   span, a.function);
        }
    }
    struct PlaceInfo {
        mir::TypeId type;
        uint32_t start = 0;
        unsigned hops = 0;
        uint32_t location = no_location;
        bool valid = true;
    };
    PlaceInfo resolve(Analysis& a, const mir::Place& place, SourceSpan span) {
        const auto& function = module_.functions[a.function];
        PlaceInfo info;
        auto local = place.base.local().value;
        info.type = function.locals[local].type;
        info.start = a.base[local];
        if (a.location[local] != no_location) {
            info.hops = 1;
            info.location = a.location[local];
        }
        const auto& types = module_.types;
        for (const auto& projection : place.projections) {
            switch (projection.kind) {
            case mir::ProjectionKind::Field:
                info.start += leaves_.offset(info.type, projection.field, info.hops);
                info.type = types.record(info.type).fields[projection.field].type;
                break;
            case mir::ProjectionKind::Payload:
                info.start += leaves_.offset(info.type, projection.field, info.hops);
                info.type = types.enumeration(info.type).variants[projection.field].payload;
                break;
            case mir::ProjectionKind::Index:
                info.type = types.array(info.type).element;
                break;
            case mir::ProjectionKind::Dereference:
            case mir::ProjectionKind::SpanIndex:
                if (info.hops >= pointee_depth) {
                    report("E0606", "pointers nested more than 6 deep cannot run on the GPU", span,
                           a.function);
                    info.valid = false;
                    return info;
                }
                info.location = info.start;
                info.type = pointee(types, info.type);
                info.start += 1;
                info.hops += 1;
                break;
            default:
                info.valid = false;
                return info;
            }
        }
        return info;
    }
    void location_seed(Analysis& a, uint32_t var, const PlaceInfo& place, SourceSpan span) {
        if (place.location == no_location) {
            seed(a, var, thread_bit, span);
        } else {
            join(a, var, place.location);
        }
    }
    void unify_instruction(Analysis& a, const mir::Instruction& in) {
        const auto& function = module_.functions[a.function];
        const auto& types = module_.types;
        auto type = [&](LocalId local) { return function.locals[local.value].type; };
        auto at = [&](LocalId local) { return a.base[local.value]; };
        switch (in.op) {
        case mir::Op::Load:
        case mir::Op::Move:
        case mir::Op::SpanReborrow: {
            auto place = resolve(a, in.place, in.span);
            if (place.valid) {
                unify(a, type(in.result), at(in.result), 0, place.start, place.hops);
            }
            break;
        }
        case mir::Op::Store: {
            auto place = resolve(a, in.place, in.span);
            if (place.valid) {
                unify(a, place.type, place.start, place.hops, at(in.operands[0]), 0);
            }
            break;
        }
        case mir::Op::Address: {
            auto place = resolve(a, in.place, in.span);
            if (place.valid) {
                location_seed(a, at(in.result), place, in.span);
                unify(a, place.type, at(in.result) + 1, 1, place.start, place.hops);
            }
            break;
        }
        case mir::Op::SpanFromArray: {
            auto array = types.pointer(type(in.operands[0])).element;
            join(a, at(in.result), at(in.operands[0]));
            unify(a, types.array(array).element, at(in.result) + 1, 1, at(in.operands[0]) + 1, 1);
            break;
        }
        case mir::Op::Construct: {
            auto result = type(in.result);
            if (types[result].kind == TypeKind::Array) {
                for (auto operand : in.operands) {
                    unify(a, types.array(result).element, at(in.result), 0, at(operand), 0);
                }
                break;
            }
            for (size_t i = 0; i < in.operands.size(); ++i) {
                auto field = types.record(result).fields[i].type;
                unify(a, field, at(in.result) + leaves_.offset(result, i, 0), 0, at(in.operands[i]),
                      0);
            }
            break;
        }
        case mir::Op::ArrayRepeat:
            unify(a, types.array(type(in.result)).element, at(in.result), 0, at(in.operands[0]), 0);
            break;
        case mir::Op::Unpack: {
            auto source = type(in.operands[0]);
            for (size_t i = 0; i < in.outputs.size(); ++i) {
                unify(a, types.record(source).fields[i].type, at(in.outputs[i]), 0,
                      at(in.operands[0]) + leaves_.offset(source, i, 0), 0);
            }
            break;
        }
        case mir::Op::Variant: {
            auto result = type(in.result);
            auto payload = types.enumeration(result).variants[in.variant].payload;
            auto start = at(in.result) + leaves_.offset(result, in.variant, 0);
            for (size_t i = 0; payload && i < in.operands.size(); ++i) {
                unify(a, types.record(payload).fields[i].type,
                      start + leaves_.offset(payload, i, 0), 0, at(in.operands[i]), 0);
            }
            break;
        }
        case mir::Op::ExtractPayload: {
            auto source = type(in.operands[0]);
            unify(a, type(in.result), at(in.result), 0,
                  at(in.operands[0]) + leaves_.offset(source, in.variant, 0), 0);
            break;
        }
        case mir::Op::SpanSplit: {
            auto result = type(in.result);
            for (size_t i = 0; i < 2; ++i) {
                unify(a, type(in.operands[0]), at(in.result) + leaves_.offset(result, i, 0), 0,
                      at(in.operands[0]), 0);
            }
            break;
        }
        case mir::Op::SpanReadOnly:
            unify_pointer(a, type(in.result), at(in.result), 0, type(in.operands[0]),
                          at(in.operands[0]), 0, in.span);
            break;
        case mir::Op::Raw:
            unify_raw(a, in);
            break;
        default:
            break;
        }
    }
    void unify_raw(Analysis& a, const mir::Instruction& in) {
        const auto& function = module_.functions[a.function];
        auto type = [&](size_t operand) {
            return function.locals[in.operands[operand].value].type;
        };
        auto at = [&](LocalId local) { return a.base[local.value]; };
        mir::TypeId element{in.element_type.value};
        using enum cfg::RawOp;
        switch (in.raw) {
        case Cast:
        case CastConst:
        case Erase:
        case FromVoid:
        case AsConst:
        case Offset:
        case OffsetConst:
        case Ref:
        case MutRef:
        case ReadSpan:
        case WriteSpan:
        case AnchoredRef:
        case AnchoredMutRef:
        case AnchoredReadSpan:
        case AnchoredWriteSpan:
        case SliceRead:
        case SpanBase:
        case UninitPointer:
        case ManualPointer: {
            auto result = function.locals[in.result.value].type;
            auto source = type(0);
            if (in.raw == UninitPointer || in.raw == ManualPointer) {
                join(a, at(in.result), at(in.operands[0]));
                unify(a, element, at(in.result) + 1, 1, at(in.operands[0]) + 1, 1);
                break;
            }
            unify_pointer(a, result, at(in.result), 0, source, at(in.operands[0]), 0, in.span);
            break;
        }
        case Initialize:
        case Replace:
        case WriteUnaligned:
            unify(a, element, at(in.operands[0]) + 1, 1, at(in.operands[1]), 0);
            break;
        case ReadCopy:
        case Take:
        case ReadUnaligned:
        case AnchoredTake:
            unify(a, element, at(in.result), 0, at(in.operands[0]) + 1, 1);
            break;
        case AssumeInit:
        case Manual:
        case ManualTake:
            unify(a, element, at(in.result), 0, at(in.operands[0]), 0);
            break;
        case ManualCopy:
            unify(a, element, at(in.result), 0, at(in.operands[0]) + 1, 1);
            break;
        default:
            break;
        }
    }
    uint8_t mask(Analysis& a, uint32_t v) {
        return a.vars[find(a, v)].mask;
    }
    uint32_t analyze(uint32_t function_index, const std::vector<Space>& spaces) {
        auto key = std::make_pair(function_index, spaces);
        if (auto found = instances_.find(key); found != instances_.end()) {
            return found->second;
        }
        if (!active_.insert(function_index).second || instances_.size() >= 4096) {
            report("E0606", "too many address-space specializations of device code",
                   module_.functions[function_index].span, function_index);
            return UINT32_MAX;
        }
        const auto& function = module_.functions[function_index];
        Analysis a;
        a.function = function_index;
        a.base.assign(function.locals.size(), 0);
        a.location.assign(function.locals.size(), no_location);
        uint32_t next = 0;
        auto allocate = [&](size_t count) {
            auto first = next;
            for (size_t i = 0; i < count; ++i) {
                a.vars.push_back({next++, 0, {}});
            }
            return first;
        };
        size_t parameters = function.parameters.size();
        std::vector<uint32_t> argument_base(parameters + 1, 0);
        for (size_t p = 1; p <= parameters; ++p) {
            const auto& local = function.locals[p];
            if (local.convention == mir::Convention::Owned) {
                a.base[p] = allocate(leaves_.count(local.type, 0));
                argument_base[p] = a.base[p];
            } else {
                // The callee sees the caller's reference: one location leaf, then the value's.
                auto reference = allocate(1 + leaves_.count(local.type, 1));
                a.location[p] = reference;
                a.base[p] = reference + 1;
                argument_base[p] = reference;
            }
        }
        size_t argument_leaves = next;
        for (size_t l = parameters + 1; l < function.locals.size(); ++l) {
            a.base[l] = allocate(leaves_.count(function.locals[l].type, 0));
        }
        if (spaces.size() != argument_leaves) {
            active_.erase(function_index);
            return UINT32_MAX;
        }
        for (uint32_t v = 0; v < argument_leaves; ++v) {
            seed(a, v, space_bit(spaces[v]), function.span);
        }
        LocalId returned;
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                unify_instruction(a, in);
            }
            if (block.terminator.kind == mir::TermKind::Return && block.terminator.value) {
                if (returned) {
                    unify(a, function.result, a.base[returned.value], 0,
                          a.base[block.terminator.value.value], 0);
                } else {
                    returned = block.terminator.value;
                }
            }
        }
        Instance instance;
        instance.function = FunctionId{function_index};
        // Calls apply their callee instance once every argument's spaces are known; any
        // argument leaf no seed reaches is a Thread pointer (null or never set).
        struct Pending {
            uint32_t block, index;
        };
        std::vector<Pending> pending;
        for (uint32_t b = 0; b < function.blocks.size(); ++b) {
            for (uint32_t i = 0; i < function.blocks[b].instructions.size(); ++i) {
                const auto& in = function.blocks[b].instructions[i];
                if (in.op == mir::Op::Call && !leaf_call(in)) {
                    pending.push_back({b, i});
                }
            }
        }
        while (!pending.empty() && !failed_) {
            bool progress = false;
            for (size_t p = 0; p < pending.size();) {
                const auto& in = function.blocks[pending[p].block].instructions[pending[p].index];
                const auto& callee = module_.functions[in.callee.value];
                bool known = true;
                for (auto operand : in.operands) {
                    auto count = leaves_.count(function.locals[operand.value].type, 0);
                    for (size_t leaf = 0; leaf < count && known; ++leaf) {
                        auto m = mask(a, a.base[operand.value] + leaf);
                        known = m == thread_bit || m == device_bit || m == group_bit;
                    }
                }
                if (!known) {
                    ++p;
                    continue;
                }
                std::vector<Space> argument_spaces;
                for (auto operand : in.operands) {
                    auto count = leaves_.count(function.locals[operand.value].type, 0);
                    for (size_t leaf = 0; leaf < count; ++leaf) {
                        argument_spaces.push_back(
                            mask_space(mask(a, a.base[operand.value] + leaf)));
                    }
                }
                auto target = analyze(in.callee.value, argument_spaces);
                if (target == UINT32_MAX) {
                    active_.erase(function_index);
                    return UINT32_MAX;
                }
                instance.callees[(uint64_t(pending[p].block) << 32) | pending[p].index] = target;
                instance.may_trap |= program_.instances[target].may_trap;
                const auto& summary = summaries_[target];
                size_t at = 0;
                for (auto operand : in.operands) {
                    auto count = leaves_.count(function.locals[operand.value].type, 0);
                    for (size_t leaf = 0; leaf < count; ++leaf, ++at) {
                        if (summary.parameters[at]) {
                            seed(a, a.base[operand.value] + leaf, summary.parameters[at], in.span);
                        }
                    }
                }
                if (in.result) {
                    auto count = leaves_.count(callee.result, 0);
                    for (size_t leaf = 0; leaf < count && leaf < summary.result.size(); ++leaf) {
                        if (summary.result[leaf]) {
                            seed(a, a.base[in.result.value] + leaf, summary.result[leaf], in.span);
                        }
                    }
                }
                pending.erase(pending.begin() + p);
                progress = true;
            }
            if (!progress) {
                // Default the first blocked call's unknown argument leaves to Thread.
                const auto& in = function.blocks[pending[0].block].instructions[pending[0].index];
                for (auto operand : in.operands) {
                    auto count = leaves_.count(function.locals[operand.value].type, 0);
                    for (size_t leaf = 0; leaf < count; ++leaf) {
                        if (!mask(a, a.base[operand.value] + leaf)) {
                            seed(a, a.base[operand.value] + leaf, thread_bit, in.span);
                        }
                    }
                }
            }
        }
        for (uint32_t v = 0; v < a.vars.size(); ++v) {
            auto root = find(a, v);
            const auto& var = a.vars[root];
            if (std::popcount(var.mask) < 2) {
                continue;
            }
            failed_ = true;
            if (reported_ < 32 && seen_.insert({function_index, "address-space conflict"}).second) {
                ++reported_;
                uint8_t first = var.mask & -var.mask, second = (var.mask & ~first) & -(var.mask & ~first);
                auto origin = [&](uint8_t bit) { return var.origins[std::countr_zero(bit)]; };
                diagnostics_.emit(
                    {Severity::Error,
                     "E0606",
                     "a value in " + function.name + " would point into both " +
                         space_text(second) + " and " + space_text(first),
                     origin(second).file ? origin(second) : function.span,
                     {{origin(first), std::string("points into ") + space_text(first) + " here"}},
                     {"a GPU pointer, reference or span refers to one address space; copy "
                      "the values into one place first"},
                     {}});
            }
            break;
        }
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == mir::Op::Raw &&
                    (in.raw == cfg::RawOp::GpuMatrixLoad || in.raw == cfg::RawOp::GpuMatrixStore)) {
                    auto pointer = in.operands[in.raw == cfg::RawOp::GpuMatrixLoad ? 0 : 1];
                    if (mask(a, a.base[pointer.value]) & thread_bit) {
                        report("E0603",
                               "fragment loads and stores need GPU buffer or group memory, not a "
                               "thread's own memory",
                               in.span, function_index);
                    }
                    continue;
                }
                if (in.op != mir::Op::Raw || !cfg::raw_gpu_atomic(in.raw)) {
                    continue;
                }
                auto pointer = in.operands[in.raw == cfg::RawOp::GpuAtomic ? 1 : 0];
                auto space = mask(a, a.base[pointer.value]);
                if (space & thread_bit) {
                    report("E0603",
                           "GPU atomics need GPU buffer or group memory, not a thread's own memory",
                           in.span, function_index,
                           {"atomics on a thread's locals synchronize nothing; use plain reads "
                            "and writes"});
                } else if ((space & group_bit) && target_ &&
                           mir::TypeId{in.element_type.value} == mir::builtin(mir::Builtin::F32) &&
                           !target_->capabilities.f32_group_atomics) {
                    report("E0604", "f32 atomics in group memory are not available on " + target_->name,
                           in.span, function_index,
                           {"use i32 or u32 group atomics, or f32 atomics in a GPU buffer"});
                }
            }
        }
        // By-reference parameters record their reference's leaves (its location first).
        instance.spaces.resize(function.locals.size());
        for (size_t l = 1; l < function.locals.size(); ++l) {
            bool reference = a.location[l] != no_location;
            auto first = reference ? a.location[l] : a.base[l];
            auto count = reference ? 1 + leaves_.count(function.locals[l].type, 1)
                                   : leaves_.count(function.locals[l].type, 0);
            for (size_t leaf = 0; leaf < count; ++leaf) {
                instance.spaces[l].push_back(mask_space(mask(a, first + leaf)));
            }
        }
        instance.may_trap |= traps(function);
        Summary summary;
        if (returned) {
            auto count = leaves_.count(function.result, 0);
            for (size_t leaf = 0; leaf < count; ++leaf) {
                summary.result.push_back(mask(a, a.base[returned.value] + leaf));
            }
        }
        for (uint32_t v = 0; v < argument_leaves; ++v) {
            summary.parameters.push_back(mask(a, v));
        }
        active_.erase(function_index);
        auto index = static_cast<uint32_t>(program_.instances.size());
        program_.instances.push_back(std::move(instance));
        summaries_.push_back(std::move(summary));
        instances_.emplace(key, index);
        return index;
    }
    bool cast_traps(mir::TypeId from, mir::TypeId to) const {
        const auto& types = module_.types;
        if (from == to || types.floating(to)) {
            return false;
        }
        if (to == mir::builtin(mir::Builtin::Char) || types.floating(from)) {
            return true;
        }
        auto target = types.numeric(to);
        bool source_signed = types[from].kind == TypeKind::Integer && types.numeric(from).is_signed;
        unsigned source_bits = types[from].kind == TypeKind::Bool   ? 1
                               : types[from].kind == TypeKind::Char ? 21
                                                                    : types.numeric(from).bits;
        bool fits = source_signed ? target.is_signed && source_bits <= target.bits
                                  : source_bits <= target.bits - (target.is_signed ? 1 : 0);
        return !fits;
    }
    bool constant_operation_safe(const mir::Function& function, const mir::Instruction& in,
                                 const std::vector<std::optional<uint64_t>>& constants) const {
        const auto& value = constants[in.operands[1].value];
        if (!value) {
            return false;
        }
        auto numeric = module_.types.numeric(function.locals[in.operands[0].value].type);
        auto mask = numeric.bits == 64 ? ~uint64_t(0) : (uint64_t(1) << numeric.bits) - 1;
        auto divisor = *value & mask;
        if (in.binary == mir::Binary::ShiftLeft || in.binary == mir::Binary::ShiftRight) {
            return divisor < numeric.bits;
        }
        return divisor != 0 && !(numeric.is_signed && divisor == mask);
    }
    bool place_traps(const mir::Function& function, const mir::Place& place,
                     const std::vector<std::optional<uint64_t>>& constants) const {
        if (place.projections.empty() || place.base.is_global()) {
            return false;
        }
        const auto& types = module_.types;
        auto type = function.locals[place.base.local().value].type;
        for (const auto& projection : place.projections) {
            switch (projection.kind) {
            case mir::ProjectionKind::Field:
                type = types.record(type).fields[projection.field].type;
                break;
            case mir::ProjectionKind::Payload:
                type = types.enumeration(type).variants[projection.field].payload;
                break;
            case mir::ProjectionKind::Index: {
                const auto& value = constants[projection.index.value];
                if (!value || *value >= types.array(type).count) {
                    return true;
                }
                type = types.array(type).element;
                break;
            }
            default:
                return true;
            }
        }
        return false;
    }
    bool traps(const mir::Function& function) const {
        auto constants = constant_locals(function);
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (place_traps(function, in.place, constants)) {
                    return true;
                }
                switch (in.op) {
                case mir::Op::Trap:
                case mir::Op::Assert:
                    return true;
                case mir::Op::Cast:
                    if (in.checked && cast_traps(function.locals[in.operands[0].value].type,
                                                 function.locals[in.result.value].type)) {
                        return true;
                    }
                    break;
                case mir::Op::Unary:
                    if (in.unary == mir::Unary::Negate && in.checked &&
                        !module_.types.floating(function.locals[in.operands[0].value].type)) {
                        return true;
                    }
                    break;
                case mir::Op::Binary:
                    // Float operations and comparisons never trap; `checked` matters only to
                    // integer + - *.
                    if (module_.types.floating(function.locals[in.operands[0].value].type)) {
                        break;
                    }
                    switch (in.binary) {
                    case mir::Binary::Add:
                    case mir::Binary::Subtract:
                    case mir::Binary::Multiply:
                        if (in.checked) {
                            return true;
                        }
                        break;
                    case mir::Binary::Divide:
                    case mir::Binary::Remainder:
                    case mir::Binary::ShiftLeft:
                    case mir::Binary::ShiftRight:
                        if (!constant_operation_safe(function, in, constants)) {
                            return true;
                        }
                        break;
                    default:
                        break;
                    }
                    break;
                case mir::Op::Raw:
                    if (!cfg::raw_float(in.raw) && !cfg::raw_bits(in.raw) &&
                        !cfg::raw_matrix(in.raw) && !cfg::raw_texture(in.raw) &&
                        in.raw != cfg::RawOp::GpuAligned) {
                        return true;
                    }
                    break;
                case mir::Op::SpanSplit:
                    return true;
                default:
                    break;
                }
            }
        }
        return false;
    }

  public:
    Layer(const mir::Module& module, Diagnostics& diagnostics)
        : module_(module), diagnostics_(diagnostics), target_(module.device_target()),
          backend_(target_ ? device_backend(*target_) : nullptr), leaves_(module.types, false) {}
    void check_graphics_limits(const mir::Entry& entry) {
        const auto& caps = target_ ? target_->capabilities : reference_device_capabilities();
        auto target_name = target_ ? target_->name : std::string("the GPU");
        auto stage = std::string(cfg::entry_stage_name(entry.stage));
        auto fail = [&](std::string message, std::vector<std::string> notes = {}) {
            report("E0604", std::move(message), entry.span, entry.function.value, std::move(notes));
        };
        if (!caps.max_varying_components) {
            fail(stage + " functions are not available on " + target_name,
                 {"use metal3.1 for Metal or vulkan1.3 for SPIR-V export"});
            return;
        }
        const auto& types = module_.types;
        auto lanes = [&](mir::TypeId type) -> uint64_t {
            if (types[type].kind == mir::TypeKind::Record && types.record(type).simd) {
                return types.array(types.record(type).fields[0].type).count;
            }
            return 1;
        };
        uint64_t components = 0;
        for (const auto& varying : entry.varyings) {
            components += lanes(types.record(entry.stage_struct).fields[varying.field].type);
        }
        if (components > caps.max_varying_components) {
            fail(types[entry.stage_struct].name + " has " + std::to_string(components) +
                 " varying components; " + target_name + " interpolates at most " +
                 std::to_string(caps.max_varying_components));
        }
        if (entry.stage == cfg::EntryStage::Fragment) {
            bool single = types[entry.output].kind != mir::TypeKind::Record ||
                          types.record(entry.output).simd;
            uint64_t targets = single ? 1 : types.record(entry.output).fields.size();
            auto limit = caps.max_color_attachments;
            if (targets > limit) {
                fail(types[entry.output].name + " writes " + std::to_string(targets) +
                     " color attachments (the " + target_name + " limit is " +
                     std::to_string(limit) + ")");
            }
        }
    }
    std::unique_ptr<Program> run() {
        partition();
        for (auto function : order_) {
            profile(function);
        }
        for (const auto& entry : module_.entries) {
            if (entry.stage != cfg::EntryStage::Fragment &&
                reach_[entry.function.value].needs_texture) {
                report("E0603", "texture operations require a fragment shader", entry.span,
                       entry.function.value);
            }
            if (entry.stage != cfg::EntryStage::Compute) {
                check_graphics_limits(entry);
            }
        }
        if (failed_) {
            return nullptr;
        }
        mir::LayoutTable layouts(module_.types, module_.target);
        for (const auto& kernel : module_.entries) {
            std::vector<Space> spaces;
            const auto& function = module_.functions[kernel.function.value];
            uint64_t group_bytes = 0;
            size_t fixed = kernel.stage == cfg::EntryStage::Fragment ? 2 : 1;
            for (size_t p = 1; p <= function.parameters.size(); ++p) {
                auto count = leaves_.count(function.locals[p].type, 0);
                bool group = p > fixed && kernel.parameters[p - fixed - 1].group();
                spaces.insert(spaces.end(), count, group ? Space::Group : Space::Device);
                if (group) {
                    auto field = module_.types.record(function.locals[p].type).fields[0].type;
                    auto layout = layouts.layout(module_.types.pointer(field).element).value();
                    auto stride = (layout.size + layout.alignment - 1) / layout.alignment *
                                  layout.alignment;
                    auto bytes = kernel.parameters[p - fixed - 1].count >
                                         UINT64_MAX / std::max<uint64_t>(stride, 1)
                                     ? UINT64_MAX
                                     : stride * kernel.parameters[p - fixed - 1].count;
                    group_bytes = (group_bytes + 15) / 16 * 16;
                    group_bytes = bytes > UINT64_MAX - group_bytes ? UINT64_MAX : group_bytes + bytes;
                }
            }
            if (target_ && group_bytes > target_->capabilities.max_group_memory) {
                failed_ = true;
                diagnostics_.emit({Severity::Error,
                                   "E0604",
                                   "kernel " + kernel.name + " needs " + std::to_string(group_bytes) +
                                       " bytes of group memory; " + target_->name + " has " +
                                       std::to_string(target_->capabilities.max_group_memory),
                                   kernel.span,
                                   {},
                                   {"group parameters' elements times their counts (each array "
                                    "aligned to 16 bytes) must fit the GPU's group memory"},
                                   {}});
                continue;
            }
            auto instance = analyze(kernel.function.value, spaces);
            if (instance == UINT32_MAX || failed_) {
                return nullptr;
            }
            program_.entries.push_back(instance);
        }
        if (failed_ || !check_uniformity(module_, program_, diagnostics_)) {
            return nullptr;
        }
        program_.symbols = entry_symbols(module_);
        return std::make_unique<Program>(std::move(program_));
    }
};
}

std::vector<std::string> entry_symbols(const mir::Module& module) {
    std::vector<std::string> symbols;
    std::unordered_set<std::string> taken;
    for (size_t k = 0; k < module.entries.size(); ++k) {
        const auto& entry = module.entries[k];
        auto symbol = "yugo_" + std::string(cfg::entry_stage_name(entry.stage)) + "_";
        for (char c : entry.name) {
            bool plain = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
            symbol += plain ? c : '_';
        }
        while (!taken.insert(symbol).second) {
            symbol += "_" + std::to_string(k);
        }
        symbols.push_back(std::move(symbol));
    }
    return symbols;
}
std::vector<std::optional<uint64_t>> constant_locals(const mir::Function& function) {
    std::vector<std::optional<uint64_t>> values(function.locals.size());
    std::vector<uint8_t> definitions(function.locals.size());
    auto define = [&](LocalId local) {
        if (local && local.value < definitions.size() && definitions[local.value] < 2) {
            ++definitions[local.value];
        }
    };
    for (size_t p = 1; p <= function.parameters.size() && p < definitions.size(); ++p) {
        definitions[p] = 2;
    }
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            define(in.result);
            for (auto output : in.outputs) {
                define(output);
            }
            if (in.op == mir::Op::Constant && in.result) {
                values[in.result.value] = in.integer;
            }
            // A store to the local itself, or its address taken, may assign it again.
            if ((in.op == mir::Op::Store || in.op == mir::Op::Address) &&
                !in.place.base.is_global() &&
                (in.op == mir::Op::Address || in.place.projections.empty())) {
                define(in.place.base.local());
                define(in.place.base.local());
            }
        }
    }
    for (size_t l = 0; l < values.size(); ++l) {
        if (definitions[l] != 1) {
            values[l].reset();
        }
    }
    return values;
}
size_t pointer_leaves(const mir::Types& types, mir::TypeId type) {
    return Leaves(types, false).count(type, 0);
}
std::unique_ptr<Program> prepare(const mir::Module& module, Diagnostics& diagnostics) {
    return Layer(module, diagnostics).run();
}
}
