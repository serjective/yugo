#include "affine_updates.h"
#include "buffer_loops.h"
#include "c_abi.h"
#include "column_parameters.h"
#include "constant_switches.h"
#include "cursor_bounds.h"
#include "debug_info.h"
#include "lane_loops.h"
#include "pointer_guards.h"
#include "sysv_abi.h"
#include "temporary_slots.h"
#include "yugo/backend.h"
#include "yugo/cfg/initialization.h"
#include "yugo/cfg/raw.h"
#include "yugo/cfg/scalar.h"
#include "yugo/cfg/x86_asm.h"
#include "yugo/environment.h"
#include "yugo/gpu_profiles.h"
#include "yugo/machine_code.h"
#include "yugo/runtime.h"
#include "yugo/sha256.h"
#include "yugo/stack_report.h"
#include "yugo/system_host.h"
#include "yugo/threads.h"
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <functional>
#include <llvm/ADT/DenseMap.h>
#include <llvm/ADT/SmallPtrSet.h>
#include <llvm/ADT/SmallVector.h>
#include <llvm/Analysis/ValueTracking.h>
#include <llvm/BinaryFormat/Dwarf.h>
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/Bitcode/BitcodeWriter.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DiagnosticHandler.h>
#include <llvm/IR/DiagnosticInfo.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/InlineAsm.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/IntrinsicsAArch64.h>
#include <llvm/IR/IntrinsicsX86.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/MDBuilder.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/PassTimingInfo.h>
#include <llvm/IR/Verifier.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/Error.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/SourceMgr.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Transforms/IPO/AlwaysInliner.h>
#include <llvm/Transforms/IPO/GlobalDCE.h>
#include <llvm/Transforms/Utils/ModuleUtils.h>
#include <llvm/Transforms/Utils/SplitModule.h>
#include <map>
#include <memory>
#include <pthread.h>
#include <set>
#include <thread>
#include <tuple>
#include <unordered_set>

namespace yugo {
namespace {
// A chain of single-use internal callees can make bottom-up inlining repeatedly
// simplify the same growing body. Give LLVM's cost-ordered module inliner an early
// opportunity only on deep chains; normal programs keep the default pipeline.
bool deep_single_use_chain(llvm::Module& module) {
    for (auto& function : module) {
        llvm::SmallPtrSet<llvm::Function*, 32> seen;
        auto* current = &function;
        for (unsigned depth = 0; depth < 64; ++depth) {
            if (current->isDeclaration() || !current->hasLocalLinkage() || !current->hasOneUse() ||
                !seen.insert(current).second) {
                break;
            }
            auto* call = llvm::dyn_cast<llvm::CallBase>(*current->user_begin());
            if (!call || call->getCalledFunction() != current) {
                break;
            }
            if (depth == 63) {
                return true;
            }
            current = call->getFunction();
        }
    }
    return false;
}
std::string owner_family(mir::OwnerKind kind) {
    switch (kind) {
    // Both families share one block layout and the atomic runtime entry points.
    case mir::OwnerKind::Shared:
    case mir::OwnerKind::AtomicShared:
        return "shared";
    case mir::OwnerKind::Unique:
        return "unique";
    case mir::OwnerKind::Weak:
    case mir::OwnerKind::AtomicWeak:
        return "weak";
    case mir::OwnerKind::Storage:
        return "storage";
    case mir::OwnerKind::Kutu:
        return "kutu";
    case mir::OwnerKind::Mutex:
        return "mutex";
    case mir::OwnerKind::Thread:
        return "thread";
    case mir::OwnerKind::Allocator:
    case mir::OwnerKind::Arena:
        return "allocator";
    }
    llvm_unreachable("invalid owner kind");
}
std::string guard_family(mir::GuardKind kind) {
    switch (kind) {
    case mir::GuardKind::KutuRead:
        return "kutu_read";
    case mir::GuardKind::KutuWrite:
        return "kutu_write";
    case mir::GuardKind::Mutex:
        return "mutex_guard";
    case mir::GuardKind::ScopedThread:
        return "scoped_thread";
    case mir::GuardKind::GpuPending:
        return "gpu_pending";
    }
    llvm_unreachable("invalid guard kind");
}
// LLVM does not split aggregate phis; their hidden constant tags prevent jump
// threading from removing redundant Optional tests after inlining.
class SplitAggregatePhis : public llvm::PassInfoMixin<SplitAggregatePhis> {
  public:
    llvm::PreservedAnalyses run(llvm::Function& function, llvm::FunctionAnalysisManager&) {
        bool changed = false;
        for (auto& block : function) {
            if (block.isEHPad()) {
                continue;
            }
            llvm::SmallVector<llvm::PHINode*, 4> phis;
            for (auto& phi : block.phis()) {
                if (phi.getType()->isAggregateType()) {
                    phis.push_back(&phi);
                }
            }
            for (auto phi : phis) {
                changed |= split(phi);
            }
        }
        if (!changed) {
            return llvm::PreservedAnalyses::all();
        }
        llvm::PreservedAnalyses kept;
        kept.preserveSet<llvm::CFGAnalyses>();
        return kept;
    }

  private:
    using Path = llvm::SmallVector<unsigned, 4>;
    static constexpr size_t limit = 8;
    static bool leaves(llvm::Type* type, Path& path, llvm::SmallVectorImpl<Path>& out) {
        if (auto structure = llvm::dyn_cast<llvm::StructType>(type)) {
            for (unsigned i = 0; i < structure->getNumElements(); ++i) {
                path.push_back(i);
                if (!leaves(structure->getElementType(i), path, out)) {
                    return false;
                }
                path.pop_back();
            }
            return true;
        }
        if (auto array = llvm::dyn_cast<llvm::ArrayType>(type)) {
            if (array->getNumElements() > limit) {
                return false;
            }
            for (unsigned i = 0; i < array->getNumElements(); ++i) {
                path.push_back(i);
                if (!leaves(array->getElementType(), path, out)) {
                    return false;
                }
                path.pop_back();
            }
            return true;
        }
        if (out.size() == limit) {
            return false;
        }
        out.push_back(path);
        return true;
    }
    static bool split(llvm::PHINode* phi) {
        llvm::SmallVector<Path, limit> paths;
        Path path;
        if (!leaves(phi->getType(), path, paths) || paths.empty()) {
            return false;
        }
        for (auto& incoming : phi->incoming_values()) {
            // A value an invoke defines exists only on its normal edge, not before it.
            if (auto instruction = llvm::dyn_cast<llvm::Instruction>(incoming);
                instruction && instruction->isTerminator()) {
                return false;
            }
        }
        llvm::SmallVector<llvm::PHINode*, limit> parts;
        for (auto& leaf : paths) {
            parts.push_back(llvm::PHINode::Create(
                llvm::ExtractValueInst::getIndexedType(phi->getType(), leaf),
                phi->getNumIncomingValues(), phi->getName() + ".part", phi->getIterator()));
        }
        // One extract per predecessor: a block may reach the phi on several edges.
        llvm::DenseMap<llvm::BasicBlock*, llvm::SmallVector<llvm::Value*, limit>> extracted;
        for (unsigned i = 0; i < phi->getNumIncomingValues(); ++i) {
            auto value = phi->getIncomingValue(i);
            auto from = phi->getIncomingBlock(i);
            auto [found, fresh] = extracted.try_emplace(from);
            if (fresh) {
                llvm::IRBuilder<> builder(from->getTerminator());
                for (auto& leaf : paths) {
                    auto part = llvm::FindInsertedValue(value, leaf);
                    found->second.push_back(part ? part : builder.CreateExtractValue(value, leaf));
                }
            }
            for (size_t k = 0; k < paths.size(); ++k) {
                parts[k]->addIncoming(found->second[k], from);
            }
        }
        llvm::IRBuilder<> builder(phi->getParent(), phi->getParent()->getFirstInsertionPt());
        llvm::Value* rebuilt = llvm::PoisonValue::get(phi->getType());
        for (size_t k = 0; k < paths.size(); ++k) {
            rebuilt = builder.CreateInsertValue(rebuilt, parts[k], paths[k]);
        }
        rebuilt->takeName(phi);
        phi->replaceAllUsesWith(rebuilt);
        phi->eraseFromParent();
        return true;
    }
};
class Emitter {
    const mir::Module& source_;
    const Sources& sources_;
    Diagnostics& diagnostics_;
    // MIR owns layout; LLVM struct layouts are checked against it, never trusted.
    mir::LayoutTable layouts_;
    std::unordered_map<uint32_t, bool> large_;
    std::unordered_map<llvm::Type*, bool> wide_abi_values_;
    std::unique_ptr<llvm_backend::DebugEmitter> debug_;
    llvm::LLVMContext context_;
    llvm::Module module_{"yugo", context_};
    llvm::IRBuilder<> builder_{context_};
    std::unique_ptr<llvm::TargetMachine> target_;
    // Another machine like target_: each code generation thread needs its own.
    std::function<std::unique_ptr<llvm::TargetMachine>()> make_target_;
    bool fullfp16_ = false;
    bool abi_exhausted_ = false;
    bool sign_return_address_ = false, branch_targets_ = false, strict_align_ = false;
    TrapMessages trap_messages_ = TrapMessages::Full;
    std::vector<llvm::Type*> types_;
    std::vector<llvm::Function*> functions_;
    size_t functions_emitted_ = 0;
    std::optional<uint32_t> unit_;
    enum class Emission { Define, Shared, Declare, Available };
    Emission emission(const mir::Function& fn) const {
        if (!unit_ || fn.external) {
            return Emission::Define;
        }
        if (!fn.exported && (fn.unit_kind == cfg::UnitKind::Instance ||
                             fn.inline_policy == cfg::InlinePolicy::Always)) {
            return Emission::Shared;
        }
        auto owner = fn.unit_kind == cfg::UnitKind::Declaration ? fn.owner : 0;
        if (owner == *unit_) {
            return Emission::Define;
        }
        return optimizing_ && cfg::inlinable_across_units(fn) ? Emission::Available
                                                              : Emission::Declare;
    }
    bool owns(const mir::Global& global) const {
        return !unit_ || global.owner == *unit_;
    }
    // Declare foreign globals only on first use so unrelated modules cannot change
    // this object.
    llvm::GlobalVariable* global(uint32_t g) {
        if (!globals_[g]) {
            declare_global(g);
        }
        return globals_[g];
    }
    void declare_global(uint32_t g) {
        const auto& global = source_.globals[g];
        auto storage_type = type(global.type);
        if (global.external) {
            globals_[g] = new llvm::GlobalVariable(module_, storage_type, false,
                                                   llvm::GlobalValue::ExternalLinkage, nullptr,
                                                   global.symbol);
            return;
        }
        bool fixed = source_.statics[g].present;
        globals_[g] = new llvm::GlobalVariable(
            module_, fixed ? static_type(mir::GlobalId{g}, storage_type) : storage_type,
            fixed && !global.mutable_global && !mir::holds_cell(source_.types, global.type),
            llvm::GlobalValue::ExternalLinkage, nullptr,
            global.exported ? global.symbol : global_symbol(global));
        if (!global.exported) {
            globals_[g]->setVisibility(llvm::GlobalValue::HiddenVisibility);
        }
        if (!fixed) {
            global_ready_[g] = new llvm::GlobalVariable(module_, builder_.getInt8Ty(), false,
                                                        llvm::GlobalValue::ExternalLinkage, nullptr,
                                                        global_symbol(global, "ready"));
            global_ready_[g]->setVisibility(llvm::GlobalValue::HiddenVisibility);
        }
    }
    // Use a file owned by this unit so debug information is independent of other modules.
    FileId compile_unit_file() const {
        FileId root;
        if (source_.main && source_.functions[source_.main.value].span.file) {
            root = source_.functions[source_.main.value].span.file;
        } else if (sources_.size()) {
            root = FileId{1};
        }
        if (!unit_ || *unit_ == 0) {
            return root;
        }
        FileId first;
        auto consider = [&](FileId file) {
            if (file && file.value <= sources_.size() &&
                (!first || sources_.file(file).name < sources_.file(first).name)) {
                first = file;
            }
        };
        for (size_t f = 1; f < source_.functions.size(); ++f) {
            const auto& function = source_.functions[f];
            if (emission(function) == Emission::Define && !function.blocks.empty()) {
                consider(function.span.file);
            }
        }
        for (size_t g = 1; g < source_.globals.size(); ++g) {
            if (!source_.globals[g].external && owns(source_.globals[g])) {
                consider(source_.globals[g].span.file);
            }
        }
        return first ? first : root;
    }
    void link_across_units(llvm::GlobalValue* value) const {
        value->setLinkage(llvm::GlobalValue::ExternalLinkage);
        value->setVisibility(llvm::GlobalValue::HiddenVisibility);
    }
    // Each MIR function's emitted name, kept because inlining and GlobalDCE delete functions
    // and leave functions_ dangling (a later function may reuse the address).
    std::vector<std::string> function_names_;
    // Glue numbering must follow emission order: MIR type IDs depend on cached analysis
    // coverage, but output bytes must not.
    uint32_t glue_count_ = 0;
    std::vector<llvm::GlobalVariable*> witnesses_;
    std::vector<bool> witness_descriptors_;
    std::unordered_map<uint32_t, llvm::GlobalVariable*> owner_types_;
    uint32_t owner_type_count_ = 0;
    std::vector<llvm::GlobalVariable*> globals_, global_ready_;
    std::unordered_map<uint32_t, llvm::Function*> thread_invokers_;
    std::array<llvm::Function*, 4> byte_helpers_{};
    llvm::Function* utf8_helper_ = nullptr;
    llvm::Function* utf8_count_helper_ = nullptr;
    std::unordered_map<std::string, llvm::Constant*> trap_strings_;
    std::unordered_map<uint32_t, llvm::Constant*> blob_strings_;
    std::unordered_map<std::string, llvm::Constant*> trap_sites_;
    std::string runtime_without_runtime_;
    std::vector<llvm::Function*> drop_functions_;
    std::vector<llvm::Function*> retain_functions_;
    const mir::Function* function_ = nullptr;
    const mir::Function* machine_root_ = nullptr;
    MachineABI* machine_abi_ = nullptr;
    bool machine_annotations_ = false;
    PointerGuards pointer_guards_;
    std::vector<llvm::Value*> locals_;
    std::unordered_map<uint64_t, llvm::Value*> column_parameter_spans_;
    std::vector<bool> ssa_locals_;
    std::vector<bool> unmentioned_;
    struct FieldHome {
        mir::LocalId owner;
        uint32_t field = 0;
        bool payload = false;
        uint32_t variant = 0;
        bool moved = false;
    };
    std::vector<FieldHome> homes_;
    // UINT32_MAX marks locals without out slots; flags are null for slots without drop glue.
    std::vector<uint32_t> out_first_;
    std::vector<llvm::Value*> out_flags_;
    std::vector<llvm::Value*> ssa_values_;
    llvm::Value* coroutine_context_ = nullptr;
    llvm::Value* coroutine_output_ = nullptr;
    mir::TypeId coroutine_poll_;
    std::vector<llvm::Value*> live_;
    std::vector<llvm::BasicBlock*> blocks_;
    // Locals defined exactly once by an integer constant. Atomic orderings passed
    // directly as literals then lower to a single instruction even at O0.
    std::vector<std::optional<uint64_t>> constants_;

    llvm::IntegerType* word_type() {
        return builder_.getIntNTy(source_.target.layout.integers.size_bits);
    }
    llvm::ConstantInt* word_constant(uint64_t value) {
        return llvm::ConstantInt::get(word_type(), value);
    }
    // Runtime sizes and byte helpers keep their fixed-width ABI on ILP32.
    llvm::Value* wide_count(llvm::Value* value) {
        return builder_.CreateSExtOrTrunc(value, builder_.getInt64Ty());
    }
    llvm::Value* native_count(llvm::Value* value) {
        return builder_.CreateTruncOrBitCast(value, word_type());
    }
    unsigned field_element(mir::TypeId id, size_t field) {
        const auto& positions = layouts_.field_positions(id);
        return field < positions.size() ? positions[field] : static_cast<unsigned>(field);
    }
    llvm::Type* type(mir::TypeId id) {
        if (types_[id.value]) {
            return types_[id.value];
        }
        const auto& source = source_.types[id];
        llvm::Type* result = nullptr;
        switch (source.kind) {
        case mir::TypeKind::Never:
        case mir::TypeKind::Void:
            result = builder_.getVoidTy();
            break;
        case mir::TypeKind::Bool:
            result = builder_.getInt1Ty();
            break;
        case mir::TypeKind::Char:
        case mir::TypeKind::Integer:
            result = builder_.getIntNTy(source_.types.numeric(id).bits);
            break;
        case mir::TypeKind::Float:
            switch (cfg::float_format_of(source_.types, id)) {
            case cfg::FloatFormat::Binary16:
                result = builder_.getHalfTy();
                break;
            case cfg::FloatFormat::BFloat16:
                // X86 legalization promotes bfloat arguments and copies through f32,
                // quieting signalling NaNs and losing copysign bits. Keep storage and
                // the private Yugo ABI as bits; arithmetic widens explicitly below.
                result = is_x86(source_.target.architecture)
                             ? static_cast<llvm::Type*>(builder_.getInt16Ty())
                             : builder_.getBFloatTy();
                break;
            case cfg::FloatFormat::Binary32:
                result = builder_.getFloatTy();
                break;
            case cfg::FloatFormat::Binary64:
                result = builder_.getDoubleTy();
                break;
            }
            break;
        case mir::TypeKind::Reference:
        case mir::TypeKind::Owner:
            if (source_.types.dynamic_payload(id)) {
                result =
                    llvm::StructType::get(context_, {builder_.getPtrTy(), builder_.getPtrTy()});
            } else {
                result = builder_.getPtrTy();
            }
            break;
        case mir::TypeKind::Dynamic:
            // Only borrowed parameter descriptors have this internal ABI shape.
            result = llvm::StructType::get(context_, {builder_.getPtrTy(), builder_.getPtrTy()});
            break;
        case mir::TypeKind::Pointer:
        case mir::TypeKind::Function:
        case mir::TypeKind::Guard:
            result = builder_.getPtrTy();
            break;
        case mir::TypeKind::String:
        case mir::TypeKind::Span:
            result = llvm::StructType::get(
                context_, {builder_.getPtrTy(),
                           builder_.getIntNTy(source_.target.layout.integers.size_bits)});
            break;
        case mir::TypeKind::ManualStorage:
            result = type(source_.types.manual_storage(id).element);
            break;
        case mir::TypeKind::Cell: {
            // Atomic instructions need byte-sized integers, so an atomic Bool is i8.
            auto cell = source_.types.cell(id);
            result = cell.atomic && cell.element == mir::builtin(mir::Builtin::Bool)
                         ? builder_.getInt8Ty()
                         : type(cell.element);
            if (cell.atomic && padded_atomic(cell.element)) {
                result = llvm::StructType::get(context_, {result, storage(0, 8)});
            }
            break;
        }
        case mir::TypeKind::Array: {
            auto array = source_.types.array(id);
            result = llvm::ArrayType::get(type(array.element), array.count);
            break;
        }
        case mir::TypeKind::Coroutine: {
            // Opaque frame bytes; slots are addressed at their MIR layout offsets.
            const auto& frame = source_.types.coroutine(id);
            result = storage(frame.size, frame.alignment);
            break;
        }
        case mir::TypeKind::Enum: {
            if (auto representation = source_.types.enumeration(id).representation) {
                result = type(representation);
                break;
            }
            if (auto shape = enum_shape(id); shape.kind == cfg::EnumShape::Kind::Niche) {
                result = type(source_.types.enumeration(id).variants[shape.dataful].payload);
                break;
            }
            auto payload = source_.types.payload_layout(id, source_.target);
            result = llvm::StructType::get(
                context_, {builder_.getInt32Ty(), storage(payload->size, payload->alignment)});
            break;
        }
        case mir::TypeKind::Record:
        case mir::TypeKind::Tuple: {
            if (source_.types.record(id).c_layout.opaque) {
                result = llvm::StructType::create(context_, source.name);
                break;
            }
            if (source_.types.record(id).union_layout ||
                source_.types.record(id).c_layout.explicit_layout) {
                auto layout = source_.types.layout(id, source_.target).value();
                result = storage(layout.size, layout.alignment);
                break;
            }
            if (source_.types.record(id).simd) {
                // Bool vector lanes must be bytes: LLVM i1 vectors are bit-packed.
                auto lanes = source_.types.array(source_.types.record(id).fields[0].type);
                auto lane = source_.types[lanes.element].kind == mir::TypeKind::Bool
                                ? builder_.getInt8Ty()
                                : type(lanes.element);
                result = llvm::FixedVectorType::get(lane, static_cast<unsigned>(lanes.count));
                break;
            }
            auto record = llvm::StructType::create(context_, source.name);
            types_[id.value] = record;
            const auto& declared = source_.types.record(id).fields;
            std::vector<llvm::Type*> fields;
            for (auto index : layouts_.field_order(id)) {
                fields.push_back(type(declared[index].type));
            }
            // @align(N): a trailing zero-length element of that alignment raises the struct's
            // and rounds its size, leaving field indices and offsets unchanged.
            if (auto alignment = source_.types.record(id).alignment) {
                fields.push_back(storage(0, alignment));
            }
            record->setBody(fields);
            return record;
        }
        default:
            return nullptr;
        }
        return types_[id.value] = result;
    }
    bool padded_atomic(mir::TypeId element) {
        return source_.target.layout.integer(64).alignment < 8 && type(element)->isIntegerTy(64);
    }
    // AArch64 integers wider than i128 remain 16-aligned; i64 vectors provide larger
    // storage alignments.
    llvm::Type* storage(uint64_t size, uint32_t alignment) {
        llvm::Type* unit = alignment <= 16
                               ? static_cast<llvm::Type*>(builder_.getIntNTy(alignment * 8))
                               : llvm::FixedVectorType::get(builder_.getInt64Ty(), alignment / 8);
        if (alignment == 8 && source_.target.layout.integer(64).alignment < 8) {
            unit = llvm::FixedVectorType::get(builder_.getInt32Ty(), 2);
        }
        return llvm::ArrayType::get(unit, size / alignment);
    }
    bool bool_vector(mir::TypeId id) {
        if (source_.types[id].kind != mir::TypeKind::Record || !source_.types.record(id).simd) {
            return false;
        }
        auto lanes = source_.types.array(source_.types.record(id).fields[0].type);
        return lanes.element == mir::builtin(mir::Builtin::Bool);
    }
    // Bool lanes must use byte accesses: i1 accesses prevent vector register promotion.
    bool bool_lane(const mir::Place& place) {
        auto n = place.projections.size();
        if (n < 2 || place.projections[n - 1].kind != mir::ProjectionKind::Index ||
            place.projections[n - 2].kind != mir::ProjectionKind::Field) {
            return false;
        }
        mir::Place vector = place;
        vector.projections.resize(n - 2);
        return bool_vector(mir::place_type(source_, *function_, vector));
    }
    bool large(mir::TypeId id) {
        if (auto found = large_.find(id.value); found != large_.end()) {
            return found->second;
        }
        auto layout = layouts_.layout(id);
        bool result = layout && (layout->size > 64 || value_leaves(id, 0) > 8);
        large_.emplace(id.value, result);
        return result;
    }
    // Count tagged-enum payload fields, not storage words: packing small fields into
    // register words would add shifts and masks to every read and write.
    uint64_t value_leaves(mir::TypeId id, unsigned depth) {
        if (depth > 32) {
            return 9;
        }
        const auto kind = source_.types[id].kind;
        if (kind == mir::TypeKind::Void) {
            return 0;
        }
        if (kind == mir::TypeKind::Enum && !source_.types.enumeration(id).representation &&
            enum_shape(id).kind != cfg::EnumShape::Kind::Niche) {
            uint64_t largest = 0;
            for (const auto& variant : source_.types.enumeration(id).variants) {
                if (variant.payload) {
                    largest = std::max(largest, value_leaves(variant.payload, depth + 1));
                }
                if (largest > 8) {
                    break;
                }
            }
            return 1 + largest;
        }
        if (kind == mir::TypeKind::Record || kind == mir::TypeKind::Tuple) {
            const auto& record = source_.types.record(id);
            if (!record.c_layout.opaque && !record.union_layout &&
                !record.c_layout.explicit_layout && !record.simd) {
                uint64_t leaves = 0;
                for (const auto& field : record.fields) {
                    leaves += value_leaves(field.type, depth + 1);
                    if (leaves > 8) {
                        return leaves;
                    }
                }
                return leaves;
            }
        }
        if (kind == mir::TypeKind::Array) {
            const auto& array = source_.types.array(id);
            auto inner = value_leaves(array.element, depth + 1);
            return inner && array.count > 8 / inner ? 9 : inner * array.count;
        }
        return scalar_leaves(type(id), depth);
    }
    static uint64_t scalar_leaves(llvm::Type* type, unsigned depth) {
        if (depth > 32) {
            return 9;
        }
        if (auto structure = llvm::dyn_cast<llvm::StructType>(type)) {
            uint64_t leaves = 0;
            for (auto element : structure->elements()) {
                leaves += scalar_leaves(element, depth + 1);
                if (leaves > 8) {
                    return leaves;
                }
            }
            return leaves;
        }
        if (auto array = llvm::dyn_cast<llvm::ArrayType>(type)) {
            auto inner = scalar_leaves(array->getElementType(), depth + 1);
            return inner && array->getNumElements() > 8 / inner ? 9
                                                                : inner * array->getNumElements();
        }
        return 1;
    }
    void copy_value(llvm::Value* destination, llvm::Value* source, mir::TypeId id,
                    uint64_t alignment = 0) {
        auto layout = *layouts_.layout(id);
        auto align = llvm::Align(alignment ? std::min<uint64_t>(alignment, layout.alignment)
                                           : layout.alignment);
        builder_.CreateMemCpy(destination, align, source, align, layout.size);
    }
    void store_local(llvm::Value* pointer, mir::LocalId from, mir::TypeId id) {
        if (from.value < homes_.size() && homes_[from.value].owner && !homes_[from.value].moved) {
            return;
        }
        if (large(id) && !ssa_locals_[from.value]) {
            copy_value(pointer, locals_[from.value], id);
        } else {
            builder_.CreateStore(value(from), pointer);
        }
    }
    llvm::Value* value(mir::LocalId id) {
        if (ssa_locals_[id.value]) {
            // Blocks are emitted in reverse post-order, so a definition precedes every use
            // it dominates; only uses in unreachable blocks find none.
            auto found = ssa_values_[id.value];
            return found ? found : llvm::PoisonValue::get(type(function_->locals[id.value].type));
        }
        return builder_.CreateLoad(type(function_->locals[id.value].type), locals_[id.value]);
    }
    llvm::Value* c_load(llvm::Value* pointer, mir::TypeId id, mir::CPlaceAccess access) {
        if (!access.field.bitfield) {
            auto load = builder_.CreateLoad(type(id), pointer);
            load->setAlignment(
                llvm::Align(std::min(access.alignment, layouts_.layout(id)->alignment)));
            load->setVolatile(access.field.volatile_access);
            return load;
        }
        auto field = access.field;
        auto wide = builder_.getInt128Ty();
        llvm::Value* bits = llvm::ConstantInt::get(wide, 0);
        unsigned bytes = (field.bit_offset + field.bit_width + 7) / 8;
        for (unsigned i = 0; i < bytes; ++i) {
            auto address = builder_.CreateGEP(builder_.getInt8Ty(), pointer, builder_.getInt64(i));
            auto byte = builder_.CreateLoad(builder_.getInt8Ty(), address);
            byte->setAlignment(llvm::Align(1));
            bits =
                builder_.CreateOr(bits, builder_.CreateShl(builder_.CreateZExt(byte, wide), i * 8));
        }
        bits = builder_.CreateLShr(bits, field.bit_offset);
        bits = builder_.CreateTrunc(bits, builder_.getIntNTy(field.bit_width));
        return builder_.CreateIntCast(bits, type(id), source_.types.numeric(id).is_signed);
    }
    void c_store(llvm::Value* pointer, mir::TypeId id, llvm::Value* value,
                 mir::CPlaceAccess access) {
        if (!access.field.bitfield) {
            auto store = builder_.CreateStore(value, pointer);
            store->setAlignment(
                llvm::Align(std::min(access.alignment, layouts_.layout(id)->alignment)));
            store->setVolatile(access.field.volatile_access);
            return;
        }
        auto field = access.field;
        auto wide = builder_.getInt128Ty();
        auto bits = builder_.CreateShl(builder_.CreateZExt(value, wide), field.bit_offset);
        unsigned bytes = (field.bit_offset + field.bit_width + 7) / 8;
        for (unsigned i = 0; i < bytes; ++i) {
            auto begin = std::max<unsigned>(field.bit_offset, i * 8) - i * 8;
            auto end = std::min<unsigned>(field.bit_offset + field.bit_width, (i + 1) * 8) - i * 8;
            auto mask = uint8_t(((1u << end) - 1) & ~((1u << begin) - 1));
            auto address = builder_.CreateGEP(builder_.getInt8Ty(), pointer, builder_.getInt64(i));
            llvm::Value* byte =
                builder_.CreateTrunc(builder_.CreateLShr(bits, i * 8), builder_.getInt8Ty());
            byte = builder_.CreateAnd(byte, builder_.getInt8(mask));
            if (mask != 255) {
                auto old = builder_.CreateLoad(builder_.getInt8Ty(), address);
                old->setAlignment(llvm::Align(1));
                byte = builder_.CreateOr(
                    byte, builder_.CreateAnd(builder_.CreateFreeze(old), builder_.getInt8(~mask)));
            }
            builder_.CreateStore(byte, address)->setAlignment(llvm::Align(1));
        }
    }
    llvm::Value* dynamic_pair(llvm::Value* data, llvm::Value* witness) {
        auto pair = llvm::StructType::get(context_, {builder_.getPtrTy(), builder_.getPtrTy()});
        auto result = builder_.CreateInsertValue(llvm::UndefValue::get(pair), data, 0);
        return builder_.CreateInsertValue(result, witness, 1);
    }
    llvm::Value* dynamic_address(const mir::Place& place, SourceSpan span) {
        if (place.projections.empty()) {
            return builder_.CreateLoad(type(function_->locals[place.base.value].type),
                                       locals_[place.base.value]);
        }
        auto parent = place;
        auto projection = parent.projections.back();
        parent.projections.pop_back();
        auto parent_type = mir::place_type(source_, *function_, parent);
        llvm::Value* descriptor = builder_.CreateLoad(type(parent_type), address(parent, span));
        if (projection.kind == mir::ProjectionKind::OwnerPayload) {
            auto payload = erased_payload(builder_.CreateExtractValue(descriptor, 0),
                                          builder_.CreateExtractValue(descriptor, 1));
            descriptor = builder_.CreateInsertValue(descriptor, payload, 0);
        }
        return descriptor;
    }
    static std::string global_symbol(const mir::Global& global, std::string_view role = {}) {
        auto name = role.empty() ? global.name : global.name + "." + std::string(role);
        return stable_symbol(name, "global:" + name);
    }
    llvm::GlobalVariable* witness_table(mir::WitnessId id) {
        if (!id) {
            return nullptr;
        }
        if (witnesses_.empty()) {
            witnesses_.resize(source_.witnesses.size());
            witness_descriptors_.assign(source_.witnesses.size(), false);
        }
        if (auto table = witnesses_[id.value]) {
            return table;
        }
        const auto& witness = source_.witnesses[id.value];
        auto type = llvm::ArrayType::get(builder_.getPtrTy(),
                                         witness.methods.size() + witness.ancestors.size());
        auto table = new llvm::GlobalVariable(
            module_, type, true, llvm::GlobalValue::InternalLinkage, nullptr, witness.symbol);
        witnesses_[id.value] = table;
        std::vector<llvm::Constant*> entries{llvm::ConstantPointerNull::get(builder_.getPtrTy())};
        for (size_t slot = 1; slot < witness.methods.size(); ++slot) {
            entries.push_back(declared(witness.methods[slot].value));
        }
        for (auto ancestor : witness.ancestors) {
            entries.push_back(ancestor ? static_cast<llvm::Constant*>(witness_table(ancestor))
                                       : llvm::ConstantPointerNull::get(builder_.getPtrTy()));
        }
        table->setInitializer(llvm::ConstantArray::get(type, entries));
        return table;
    }
    llvm::GlobalVariable* owner_type_global(mir::TypeId element) {
        if (auto found = owner_types_.find(element.value); found != owner_types_.end()) {
            return found->second;
        }
        auto layout = source_.types.layout(element, source_.target).value();
        auto descriptor = llvm::StructType::get(
            context_, {builder_.getInt64Ty(), builder_.getInt64Ty(), builder_.getPtrTy()});
        auto global = new llvm::GlobalVariable(
            module_, descriptor, true, llvm::GlobalValue::InternalLinkage, nullptr,
            "yugo_owner_type_" + std::to_string(++owner_type_count_));
        global->setAlignment(llvm::Align(8));
        // Recursive element drop glue can request this same descriptor again.
        owner_types_.emplace(element.value, global);
        llvm::Constant* destroy = llvm::ConstantPointerNull::get(builder_.getPtrTy());
        if (source_.types.needs_drop(element)) {
            destroy = drop_function(element);
        }
        global->setInitializer(
            llvm::ConstantStruct::get(descriptor, {builder_.getInt64(layout.size),
                                                   builder_.getInt64(layout.alignment), destroy}));
        return global;
    }
    // Erasing an owner with `witness` makes the table's first entry (null otherwise) the
    // concrete type's descriptor, and its ancestors' tables', which upcasts switch to.
    void witness_descriptor(mir::WitnessId witness) {
        if (!witness || (!witness_descriptors_.empty() && witness_descriptors_[witness.value])) {
            return;
        }
        auto table = witness_table(witness);
        witness_descriptors_[witness.value] = true;
        auto entries = llvm::cast<llvm::ConstantArray>(table->getInitializer());
        std::vector<llvm::Constant*> slots;
        for (unsigned i = 0; i < entries->getNumOperands(); ++i) {
            slots.push_back(entries->getOperand(i));
        }
        slots[0] = owner_type_global(source_.witnesses[witness.value].concrete);
        table->setInitializer(llvm::ConstantArray::get(entries->getType(), slots));
        for (auto ancestor : source_.witnesses[witness.value].ancestors) {
            witness_descriptor(ancestor);
        }
    }
    llvm::Value* owner_descriptor(mir::TypeId owner, llvm::Value* witness) {
        if (!source_.types.dynamic_payload(owner)) {
            return owner_type_global(source_.types.owner(owner).element);
        }
        auto load = builder_.CreateAlignedLoad(
            builder_.getPtrTy(), witness, llvm::Align(module_.getDataLayout().getPointerSize()));
        for (auto kind : {llvm::LLVMContext::MD_invariant_load, llvm::LLVMContext::MD_nonnull,
                          llvm::LLVMContext::MD_noundef}) {
            load->setMetadata(kind, llvm::MDNode::get(context_, {}));
        }
        return load;
    }
    // Control blocks have a separate alias class so payload stores cannot invalidate
    // loaded headers.
    llvm::LoadInst* control_field(llvm::Type* type, llvm::Value* control, uint64_t offset) {
        auto field = builder_.CreateConstInBoundsGEP1_64(builder_.getInt8Ty(), control, offset);
        auto load = builder_.CreateAlignedLoad(
            type, field, llvm::commonAlignment(llvm::Align(YUGO_CONTROL_ALIGNMENT), offset));
        load->setMetadata(llvm::LLVMContext::MD_noundef, llvm::MDNode::get(context_, {}));
        if (type->isPointerTy()) {
            // A live owner always has its payload allocation (make_owner).
            load->setMetadata(llvm::LLVMContext::MD_nonnull, llvm::MDNode::get(context_, {}));
        }
        load->setMetadata(llvm::LLVMContext::MD_tbaa, control_tbaa_);
        return load;
    }
    void control_store(llvm::Value* control, uint64_t offset, llvm::Value* value) {
        auto field = builder_.CreateConstInBoundsGEP1_64(builder_.getInt8Ty(), control, offset);
        auto store = builder_.CreateAlignedStore(
            value, field, llvm::commonAlignment(llvm::Align(YUGO_CONTROL_ALIGNMENT), offset));
        store->setMetadata(llvm::LLVMContext::MD_tbaa, control_tbaa_);
    }
    // Plain Shared and Weak handles stay on one thread (they are never Send or Sync), so
    // their counts need no atomics: generated code updates them in place and calls the
    // runtime only for what is rare. The instrumented runtime counts every retain and
    // release, so it keeps the calls.
    bool inline_counts(mir::OwnerKind kind) const {
        return (kind == mir::OwnerKind::Shared || kind == mir::OwnerKind::Weak) &&
               source_.target.runtime != RuntimeFlavor::Instrumented;
    }
    static uint64_t count_offset(mir::OwnerKind kind) {
        return cfg::weak_family(kind) ? YUGO_SHARED_WEAK_OFFSET : YUGO_SHARED_STRONG_OFFSET;
    }
    // count += 1. A count of zero, or of 2^31 and above, is a contract failure, which
    // the runtime's retain reports (memory.cpp, retain).
    void inline_retain(llvm::Value* handle, uint64_t offset, const std::string& runtime_retain) {
        auto function = builder_.GetInsertBlock()->getParent();
        auto fast = llvm::BasicBlock::Create(context_, "retain", function);
        auto invalid = llvm::BasicBlock::Create(context_, "retain.invalid", function);
        auto done = llvm::BasicBlock::Create(context_, "retained", function);
        auto count = control_field(builder_.getInt32Ty(), handle, offset);
        auto valid = builder_.CreateICmpULT(builder_.CreateSub(count, builder_.getInt32(1)),
                                            builder_.getInt32(0x7fffffffu));
        builder_.CreateCondBr(valid, fast, invalid,
                              llvm::MDBuilder(context_).createLikelyBranchWeights());
        builder_.SetInsertPoint(fast);
        control_store(handle, offset, builder_.CreateAdd(count, builder_.getInt32(1)));
        builder_.CreateBr(done);
        // For these counts the runtime's retain always ends the process, so nothing follows
        // it. That lets a later release of the same handle see a count of at least two.
        builder_.SetInsertPoint(invalid);
        runtime(runtime_retain, builder_.getVoidTy(), {handle});
        builder_.CreateUnreachable();
        builder_.SetInsertPoint(done);
    }
    // count -= 1 while other handles remain; the last one (and a count already zero, a
    // contract failure) goes to the runtime's release, which destroys and frees.
    template <class Final> void inline_release(llvm::Value* handle, uint64_t offset, Final last) {
        auto function = builder_.GetInsertBlock()->getParent();
        auto fast = llvm::BasicBlock::Create(context_, "release", function);
        auto final_block = llvm::BasicBlock::Create(context_, "release.last", function);
        auto done = llvm::BasicBlock::Create(context_, "released", function);
        auto count = control_field(builder_.getInt32Ty(), handle, offset);
        builder_.CreateCondBr(builder_.CreateICmpUGE(count, builder_.getInt32(2)), fast,
                              final_block);
        builder_.SetInsertPoint(fast);
        control_store(handle, offset, builder_.CreateSub(count, builder_.getInt32(1)));
        builder_.CreateBr(done);
        builder_.SetInsertPoint(final_block);
        last();
        builder_.CreateBr(done);
        builder_.SetInsertPoint(done);
    }
    // A storage count or capacity: below 2^63, since storage capacity is at most INT64_MAX.
    llvm::Value* storage_word(llvm::Value* storage, uint64_t offset) {
        auto load = control_field(builder_.getInt64Ty(), storage, offset);
        load->setMetadata(llvm::LLVMContext::MD_range,
                          llvm::MDBuilder(context_).createRange(
                              llvm::APInt(64, 0), llvm::APInt(64, uint64_t{1} << 63)));
        return load;
    }
    llvm::Value* owner_payload(mir::TypeId element, llvm::Value* control) {
        auto layout = source_.types.layout(element, source_.target).value();
        return builder_.CreateConstInBoundsGEP1_64(builder_.getInt8Ty(), control,
                                                   yugo_owner_payload_offset(layout.alignment));
    }
    // An erased owner's payload address: its alignment is its witness table's descriptor's
    // (owner_descriptor), and yugo_owner_payload_offset of a power of two is the larger of
    // it and the header size. Both loads read constant tables.
    llvm::Value* erased_payload(llvm::Value* control, llvm::Value* witness) {
        auto descriptor = builder_.CreateAlignedLoad(builder_.getPtrTy(), witness, llvm::Align(8));
        auto field = builder_.CreateConstInBoundsGEP1_64(builder_.getInt8Ty(), descriptor, 8);
        auto alignment = builder_.CreateAlignedLoad(builder_.getInt64Ty(), field, llvm::Align(8));
        for (auto load : {descriptor, alignment}) {
            load->setMetadata(llvm::LLVMContext::MD_invariant_load,
                              llvm::MDNode::get(context_, {}));
            load->setMetadata(llvm::LLVMContext::MD_noundef, llvm::MDNode::get(context_, {}));
        }
        descriptor->setMetadata(llvm::LLVMContext::MD_nonnull, llvm::MDNode::get(context_, {}));
        auto offset = builder_.CreateBinaryIntrinsic(llvm::Intrinsic::umax, alignment,
                                                     builder_.getInt64(YUGO_SHARED_CONTROL_SIZE));
        return builder_.CreateInBoundsGEP(builder_.getInt8Ty(), control, offset);
    }
    llvm::Constant* system_allocator_record() {
        require_runtime_symbol("_yugo_rt_system_allocator_record");
        return module_.getOrInsertGlobal("_yugo_rt_system_allocator_record", builder_.getInt8Ty());
    }
    llvm::Constant* context_installed() {
        require_runtime_symbol("_yugo_rt_context_installed");
        return module_.getOrInsertGlobal("_yugo_rt_context_installed", builder_.getInt8Ty());
    }
    // Only hosted system allocations with malloc-compatible alignment can be inlined.
    // Instrumented builds keep runtime calls so every allocation is counted.
    bool direct_malloc() const {
        const auto& target = source_.target;
        return target.has_runtime() && target.uses_libc() &&
               target.layout.data_pointer.bits == 64 &&
               (target.os == OperatingSystem::MacOS || target.os == OperatingSystem::Linux) &&
               target.runtime != RuntimeFlavor::Instrumented;
    }
    llvm::Value* libc(std::string_view symbol, llvm::Type* result,
                      std::vector<llvm::Value*> arguments) {
        std::vector<llvm::Type*> parameters;
        for (auto argument : arguments) {
            parameters.push_back(argument->getType());
        }
        auto callee = module_.getOrInsertFunction(
            llvm::StringRef(symbol), llvm::FunctionType::get(result, parameters, false));
        if (auto function = llvm::dyn_cast<llvm::Function>(callee.getCallee())) {
            function->addFnAttr(llvm::Attribute::NoUnwind);
        }
        return builder_.CreateCall(callee, arguments);
    }
    llvm::Value* owner_allocate(mir::OwnerKind kind, mir::TypeId element, llvm::Value* allocator) {
        auto layout = source_.types.layout(element, source_.target).value();
        bool counted = cfg::shared_family(kind) || kind == mir::OwnerKind::Unique;
        auto call = [&] {
            if (counted) {
                return runtime("_yugo_rt_" + owner_family(kind) + "_allocate", builder_.getPtrTy(),
                               {allocator, owner_type_global(element)});
            }
            llvm::Value* destroy = llvm::ConstantPointerNull::get(builder_.getPtrTy());
            if (source_.types.needs_drop(element)) {
                destroy = drop_function(element);
            }
            return runtime("_yugo_rt_" + owner_family(kind) + "_allocate", builder_.getPtrTy(),
                           {allocator, builder_.getInt64(layout.size),
                            builder_.getInt64(layout.alignment), destroy});
        };
        auto offset = yugo_owner_payload_offset(layout.alignment);
        if (!counted || !direct_malloc() || layout.alignment > 16 ||
            layout.size > uint64_t(PTRDIFF_MAX) - offset) {
            return call();
        }
        auto function = builder_.GetInsertBlock()->getParent();
        auto system = llvm::BasicBlock::Create(context_, "owner.malloc", function);
        auto control = llvm::BasicBlock::Create(context_, "owner.control", function);
        auto other = llvm::BasicBlock::Create(context_, "owner.runtime", function);
        auto done = llvm::BasicBlock::Create(context_, "owner.allocated", function);
        builder_.CreateCondBr(builder_.CreateICmpEQ(allocator, system_allocator_record()), system,
                              other);
        builder_.SetInsertPoint(system);
        auto block = libc("malloc", builder_.getPtrTy(), {word_constant(offset + layout.size)});
        builder_.CreateCondBr(builder_.CreateIsNotNull(block), control, done);
        builder_.SetInsertPoint(control);
        control_store(block, YUGO_SHARED_STRONG_OFFSET, builder_.getInt32(1));
        control_store(block, YUGO_SHARED_WEAK_OFFSET, builder_.getInt32(1));
        control_store(block, YUGO_OWNER_ALLOCATOR_OFFSET, allocator);
        builder_.CreateBr(done);
        builder_.SetInsertPoint(other);
        auto handle = call();
        builder_.CreateBr(done);
        builder_.SetInsertPoint(done);
        auto result = builder_.CreatePHI(builder_.getPtrTy(), 3);
        result->addIncoming(llvm::ConstantPointerNull::get(builder_.getPtrTy()), system);
        result->addIncoming(block, control);
        result->addIncoming(handle, other);
        return result;
    }
    void unique_free(llvm::Value* handle, llvm::Value* descriptor) {
        if (!direct_malloc()) {
            runtime("_yugo_rt_unique_release_moved", builder_.getVoidTy(), {handle, descriptor});
            return;
        }
        auto allocator = control_field(builder_.getPtrTy(), handle, YUGO_OWNER_ALLOCATOR_OFFSET);
        auto function = builder_.GetInsertBlock()->getParent();
        auto system = llvm::BasicBlock::Create(context_, "unique.free", function);
        auto other = llvm::BasicBlock::Create(context_, "unique.runtime", function);
        auto done = llvm::BasicBlock::Create(context_, "unique.freed", function);
        builder_.CreateCondBr(builder_.CreateICmpEQ(allocator, system_allocator_record()), system,
                              other);
        builder_.SetInsertPoint(system);
        libc("free", builder_.getVoidTy(), {handle});
        builder_.CreateBr(done);
        builder_.SetInsertPoint(other);
        runtime("_yugo_rt_unique_release_moved", builder_.getVoidTy(), {handle, descriptor});
        builder_.CreateBr(done);
        builder_.SetInsertPoint(done);
    }
    llvm::Value* payload_data(mir::OwnerKind kind, llvm::Value* control) {
        assert(kind == mir::OwnerKind::Kutu || kind == mir::OwnerKind::Mutex);
        (void)kind;
        return control_field(builder_.getPtrTy(), control, YUGO_PAYLOAD_DATA_OFFSET);
    }
    llvm::Value* storage_data(mir::TypeId element, llvm::Value* storage) {
        auto layout = source_.types.layout(element, source_.target).value();
        return builder_.CreateConstInBoundsGEP1_64(builder_.getInt8Ty(), storage,
                                                   yugo_storage_data_offset(layout.alignment));
    }
    void require_runtime_symbol(std::string_view symbol) {
        if (source_.target.has_runtime() || !runtime_without_runtime_.empty()) {
            return;
        }
        auto entry = runtime_export(symbol);
        if (!entry || !source_.target.allows(entry->feature)) {
            runtime_without_runtime_ = std::string(symbol);
        }
    }
    llvm::Value* runtime(std::string_view symbol, llvm::Type* result,
                         std::vector<llvm::Value*> arguments) {
        require_runtime_symbol(symbol);
        std::vector<llvm::Type*> parameters;
        for (auto argument : arguments) {
            parameters.push_back(argument->getType());
        }
        auto callee = module_.getOrInsertFunction(
            llvm::StringRef(symbol), llvm::FunctionType::get(result, parameters, false));
        // Runtime callbacks never unwind; failures trap.
        if (auto function = llvm::dyn_cast<llvm::Function>(callee.getCallee())) {
            function->addFnAttr(llvm::Attribute::NoUnwind);
        }
        return builder_.CreateCall(callee, arguments);
    }
    // Copy and drop walk the same representation. Copy retains handles only; it
    // never invokes a user destructor or copies an owner's payload.
    llvm::Function* lifetime_function(mir::TypeId id, bool retaining) {
        auto& cache = retaining ? retain_functions_ : drop_functions_;
        if (cache[id.value]) {
            return cache[id.value];
        }
        llvm::IRBuilderBase::InsertPointGuard insertion(builder_);
        // Lifetime glue has no source body and therefore no debug location.
        builder_.SetCurrentDebugLocation(llvm::DebugLoc());
        auto signature =
            llvm::FunctionType::get(builder_.getVoidTy(), {builder_.getPtrTy()}, false);
        auto function = llvm::Function::Create(
            signature, llvm::Function::InternalLinkage,
            std::string(retaining ? "yugo_retain_" : "yugo_drop_") + std::to_string(++glue_count_),
            module_);
        cache[id.value] = function;
        glue_location(function);
        builder_.SetInsertPoint(llvm::BasicBlock::Create(context_, "entry", function));
        auto pointer = function->getArg(0);
        if (source_.types[id].kind == mir::TypeKind::Owner) {
            auto kind = source_.types.owner(id).kind;
            auto family = owner_family(kind);
            auto handle = builder_.CreateLoad(builder_.getPtrTy(), pointer);
            auto element = source_.types.owner(id).element;
            if (kind == mir::OwnerKind::Allocator) {
                // The system allocator lives for the whole process; its handles are copied
                // and dropped without a runtime call. Testing for its handle first lets a
                // known one fold away.
                auto counted = llvm::BasicBlock::Create(context_, "counted", function);
                auto done = llvm::BasicBlock::Create(context_, "done", function);
                if (source_.target.allows(RuntimeFeature::Allocation)) {
                    auto flagged = llvm::BasicBlock::Create(context_, "flagged", function);
                    builder_.CreateCondBr(builder_.CreateICmpEQ(handle, system_allocator_record()),
                                          done, flagged);
                    builder_.SetInsertPoint(flagged);
                }
                auto immortal =
                    control_field(builder_.getInt8Ty(), handle, YUGO_ALLOCATOR_IMMORTAL_OFFSET);
                builder_.CreateCondBr(builder_.CreateICmpNE(immortal, builder_.getInt8(0)), done,
                                      counted);
                builder_.SetInsertPoint(counted);
                runtime("_yugo_rt_" + family + (retaining ? "_retain" : "_release"),
                        builder_.getVoidTy(), {handle});
                builder_.CreateBr(done);
                builder_.SetInsertPoint(done);
            } else if (kind == mir::OwnerKind::Unique && !retaining && direct_malloc() &&
                       source_.types.layout(element, source_.target)) {
                if (source_.types.needs_drop(element)) {
                    auto destroy = drop_function(element);
                    builder_.CreateCall(destroy, {owner_payload(element, handle)});
                }
                unique_free(handle, owner_type_global(element));
            } else if (!retaining && (cfg::shared_family(kind) || kind == mir::OwnerKind::Unique ||
                                      cfg::weak_family(kind))) {
                llvm::Value* witness = nullptr;
                if (source_.types.dynamic_payload(id)) {
                    witness = builder_.CreateLoad(builder_.getPtrTy(),
                                                  builder_.CreateStructGEP(type(id), pointer, 1));
                }
                auto release = [&] {
                    runtime("_yugo_rt_" + family + "_release", builder_.getVoidTy(),
                            {handle, owner_descriptor(id, witness)});
                };
                if (inline_counts(kind)) {
                    inline_release(handle, count_offset(kind), release);
                } else {
                    release();
                }
            } else if (kind == mir::OwnerKind::Storage) {
                assert(!retaining);
                runtime("_yugo_rt_storage_release", builder_.getVoidTy(),
                        {handle, owner_type_global(element)});
            } else if (retaining && inline_counts(kind)) {
                inline_retain(handle, count_offset(kind), "_yugo_rt_" + family + "_retain");
            } else {
                runtime("_yugo_rt_" + family + (retaining ? "_retain" : "_release"),
                        builder_.getVoidTy(), {handle});
            }
        } else if (source_.types[id].kind == mir::TypeKind::Coroutine) {
            // A suspended frame is cancelled in place; a completed one holds nothing.
            assert(!retaining);
            const auto& frame = source_.types.coroutine(id);
            auto output = builder_.CreateAlloca(type(frame.poll), nullptr, "cancelled");
            auto state = builder_.CreateLoad(builder_.getInt32Ty(), pointer);
            auto cancel = llvm::BasicBlock::Create(context_, "cancel", function);
            auto settled = llvm::BasicBlock::Create(context_, "settled", function);
            auto end = llvm::BasicBlock::Create(context_, "end", function);
            builder_.CreateCondBr(builder_.CreateICmpULT(state, builder_.getInt32(frame_running)),
                                  cancel, settled);
            builder_.SetInsertPoint(settled);
            guard(builder_.CreateICmpEQ(state, builder_.getInt32(frame_running)), {},
                  YUGO_TRAP_STATE,
                  std::string(cfg::coroutine_article(frame.kind)) +
                      cfg::coroutine_policy(frame.kind).noun + " was dropped while it is running");
            builder_.CreateBr(end);
            builder_.SetInsertPoint(cancel);
            builder_.CreateCall(declared(frame.body.value),
                                {pointer, llvm::ConstantPointerNull::get(builder_.getPtrTy()),
                                 builder_.getInt1(true), output});
            builder_.CreateBr(end);
            builder_.SetInsertPoint(end);
        } else if (source_.types[id].kind == mir::TypeKind::Cell) {
            assert(!retaining && !source_.types.cell(id).atomic);
            builder_.CreateCall(lifetime_function(source_.types.cell(id).element, false),
                                {pointer});
        } else if (source_.types[id].kind == mir::TypeKind::Reference &&
                   source_.types.pointer(id).owning) {
            // A Local destroys its payload where it is; the region keeps the memory.
            assert(!retaining);
            auto element = source_.types.pointer(id).element;
            builder_.CreateCall(lifetime_function(element, false),
                                {builder_.CreateLoad(builder_.getPtrTy(), pointer)});
        } else if (source_.types[id].kind == mir::TypeKind::Guard) {
            assert(!retaining);
            // A pending GPU submission's drop waits for it (the GPU runtime's batch record).
            auto kind = source_.types.guard(id).kind;
            runtime(kind == mir::GuardKind::GpuPending
                        ? std::string("_yugo_gpu_pending_release")
                        : "_yugo_rt_" + guard_family(kind) + "_release",
                    builder_.getVoidTy(), {builder_.CreateLoad(builder_.getPtrTy(), pointer)});
        } else if (source_.types[id].kind == mir::TypeKind::Record ||
                   source_.types[id].kind == mir::TypeKind::Tuple) {
            const auto& record = source_.types.record(id);
            if (record.destructor && !retaining) {
                builder_.CreateCall(declared(record.destructor.value), {pointer});
            }
            for (size_t i = record.fields.size(); i > 0; --i) {
                auto field = record.fields[i - 1];
                if (source_.types.needs_drop(field.type)) {
                    auto address =
                        builder_.CreateStructGEP(type(id), pointer, field_element(id, i - 1));
                    builder_.CreateCall(lifetime_function(field.type, retaining), {address});
                }
            }
        } else if (source_.types[id].kind == mir::TypeKind::Enum) {
            auto tag = stored_case(id, pointer);
            auto payload = payload_address(id, pointer);
            auto end = llvm::BasicBlock::Create(context_, "end", function);
            auto invalid = llvm::BasicBlock::Create(context_, "invalid", function);
            auto selection = builder_.CreateSwitch(tag, invalid);
            const auto& variants = source_.types.enumeration(id).variants;
            for (uint32_t i = 0; i < variants.size(); ++i) {
                auto branch =
                    llvm::BasicBlock::Create(context_, "case." + variants[i].name, function);
                selection->addCase(builder_.getInt32(i), branch);
                builder_.SetInsertPoint(branch);
                if (source_.types.needs_drop(variants[i].payload)) {
                    builder_.CreateCall(lifetime_function(variants[i].payload, retaining),
                                        {payload});
                }
                builder_.CreateBr(end);
            }
            builder_.SetInsertPoint(invalid);
            trap({}, YUGO_TRAP_ENUM_PAYLOAD, "invalid enum tag");
            builder_.SetInsertPoint(end);
        } else if (source_.types[id].kind == mir::TypeKind::Array) {
            auto array = source_.types.array(id);
            auto entry = builder_.GetInsertBlock();
            auto test = llvm::BasicBlock::Create(context_, "test", function);
            auto body = llvm::BasicBlock::Create(context_, "element", function);
            auto end = llvm::BasicBlock::Create(context_, "end", function);
            builder_.CreateBr(test);
            builder_.SetInsertPoint(test);
            auto remaining = builder_.CreatePHI(builder_.getInt64Ty(), 2);
            remaining->addIncoming(builder_.getInt64(array.count), entry);
            builder_.CreateCondBr(builder_.CreateICmpNE(remaining, builder_.getInt64(0)), body,
                                  end);
            builder_.SetInsertPoint(body);
            auto index = builder_.CreateSub(remaining, builder_.getInt64(1));
            auto address =
                builder_.CreateInBoundsGEP(type(id), pointer, {builder_.getInt64(0), index});
            builder_.CreateCall(lifetime_function(array.element, retaining), {address});
            remaining->addIncoming(index, builder_.GetInsertBlock());
            builder_.CreateBr(test);
            builder_.SetInsertPoint(end);
        }
        builder_.CreateRetVoid();
        return function;
    }
    llvm::Function* drop_function(mir::TypeId id) {
        return lifetime_function(id, false);
    }
    void mark_live(mir::LocalId local, bool live) {
        if (live_[local.value]) {
            builder_.CreateStore(builder_.getInt1(live), live_[local.value]);
        }
    }
    void drop_local(mir::LocalId local) {
        if (!live_[local.value]) {
            return;
        }
        auto function = builder_.GetInsertBlock()->getParent();
        auto drop = llvm::BasicBlock::Create(context_, "drop", function);
        auto end = llvm::BasicBlock::Create(context_, "drop.end", function);
        builder_.CreateCondBr(builder_.CreateLoad(builder_.getInt1Ty(), live_[local.value]), drop,
                              end);
        builder_.SetInsertPoint(drop);
        mark_live(local, false);
        builder_.CreateCall(drop_function(function_->locals[local.value].type),
                            {locals_[local.value]});
        builder_.CreateBr(end);
        builder_.SetInsertPoint(end);
    }
    void out_slots() {
        out_first_.assign(function_->locals.size(), UINT32_MAX);
        out_flags_.clear();
        for (size_t p = 0; p < function_->parameters.size(); ++p) {
            if (function_->parameters[p].convention != mir::Convention::Out) {
                continue;
            }
            auto type = function_->locals[p + 1].type;
            auto fields = cfg::out_fields(source_.types, type);
            out_first_[p + 1] = static_cast<uint32_t>(out_flags_.size());
            for (uint32_t s = 0; s < std::max<uint32_t>(1, fields); ++s) {
                auto slot = fields ? source_.types.record(type).fields[s].type : type;
                llvm::Value* flag = nullptr;
                if (source_.types.needs_drop(slot)) {
                    flag = builder_.CreateAlloca(builder_.getInt1Ty(), nullptr,
                                                 function_->locals[p + 1].name + ".slot" +
                                                     std::to_string(s));
                    builder_.CreateStore(builder_.getInt1(false), flag);
                }
                out_flags_.push_back(flag);
            }
        }
    }
    void out_drop(mir::LocalId local, uint32_t s, SourceSpan span) {
        auto flag = out_flags_[out_first_[local.value] + s];
        if (!flag) {
            return;
        }
        auto type = function_->locals[local.value].type;
        mir::Place place{local, {}};
        if (cfg::out_fields(source_.types, type)) {
            place.projections.push_back({mir::ProjectionKind::Field, s, {}});
        }
        auto pointer = address(place, span);
        auto function = builder_.GetInsertBlock()->getParent();
        auto drop = llvm::BasicBlock::Create(context_, "slot.drop", function);
        auto end = llvm::BasicBlock::Create(context_, "slot.end", function);
        builder_.CreateCondBr(builder_.CreateLoad(builder_.getInt1Ty(), flag), drop, end);
        builder_.SetInsertPoint(drop);
        builder_.CreateStore(builder_.getInt1(false), flag);
        builder_.CreateCall(drop_function(mir::place_type(source_, *function_, place)), {pointer});
        builder_.CreateBr(end);
        builder_.SetInsertPoint(end);
    }
    bool out_slots_of(const mir::Place& place, uint32_t& first, uint32_t& count) {
        if (!place.base.is_local() || !place.base || out_first_[place.base.value] == UINT32_MAX) {
            return false;
        }
        auto fields = cfg::out_fields(source_.types, function_->locals[place.base.value].type);
        if (place.projections.empty()) {
            first = 0;
            count = std::max<uint32_t>(1, fields);
            return true;
        }
        if (fields && place.projections.size() == 1 &&
            place.projections[0].kind == mir::ProjectionKind::Field) {
            first = place.projections[0].field;
            count = 1;
            return true;
        }
        return false;
    }
    void out_mark(mir::LocalId local, uint32_t first, uint32_t count) {
        for (uint32_t s = first; s < first + count; ++s) {
            if (auto flag = out_flags_[out_first_[local.value] + s]) {
                builder_.CreateStore(builder_.getInt1(true), flag);
            }
        }
    }
    llvm::FunctionCallee trap_callee(llvm::StringRef symbol, llvm::FunctionType* signature) {
        auto callee = module_.getOrInsertFunction(symbol, signature);
        if (auto function = llvm::dyn_cast<llvm::Function>(callee.getCallee())) {
            function->addFnAttr(llvm::Attribute::NoReturn);
            function->addFnAttr(llvm::Attribute::NoUnwind);
            function->addFnAttr(llvm::Attribute::Cold);
        }
        return callee;
    }
    llvm::Constant* trap_string(std::string_view text) {
        auto [found, added] = trap_strings_.try_emplace(std::string(text), nullptr);
        if (added) {
            auto value = llvm::ConstantDataArray::getString(context_, text);
            auto global = new llvm::GlobalVariable(module_, value->getType(), true,
                                                   llvm::GlobalValue::PrivateLinkage, value,
                                                   "yugo.trap_text");
            global->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
            global->setAlignment(llvm::Align(1));
            found->second = global;
        }
        return found->second;
    }
    llvm::Constant* trap_site(SourceSpan span, uint32_t kind, uint32_t operands,
                              std::string_view message) {
        bool located = span.file && trap_messages_ != TrapMessages::None;
        auto position = located ? sources_.position(span) : SourcePosition{};
        auto file = located ? sources_.output_name(span.file) : std::string();
        auto text = trap_messages_ == TrapMessages::Full ? std::string(message) : std::string();
        uint32_t line = located ? position.line : 0, column = located ? position.column : 0;
        auto key = std::to_string(kind) + ":" + std::to_string(operands) + ":" +
                   std::to_string(line) + ":" + std::to_string(column) + ":" +
                   std::to_string(file.size()) + ":" + file + text;
        if (auto found = trap_sites_.find(key); found != trap_sites_.end()) {
            return found->second;
        }
        auto i32 = builder_.getInt32Ty();
        auto type = llvm::StructType::get(
            context_, {i32, i32, i32, i32, builder_.getPtrTy(), builder_.getPtrTy()});
        auto value = llvm::ConstantStruct::get(
            type, {builder_.getInt32(kind), builder_.getInt32(operands), builder_.getInt32(line),
                   builder_.getInt32(column), trap_string(file), trap_string(text)});
        auto site = new llvm::GlobalVariable(module_, type, true, llvm::GlobalValue::PrivateLinkage,
                                             value, "yugo.trap_site");
        trap_sites_.emplace(std::move(key), site);
        site->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
        site->setAlignment(llvm::Align(8));
        // One section for every site, rather than one each under -fdata-sections.
        site->setSection(".rodata.yugo_trap_sites");
        return site;
    }
    void environment_trap(SourceSpan span, uint32_t kind, uint32_t operands,
                          std::string_view message, llvm::Value* a, llvm::Value* b) {
        // A standalone module has no trap reporter. Lower directly to Wasm unreachable
        // unless the caller explicitly asks to retain source metadata.
        if (source_.target.is_wasm() && trap_messages_ == TrapMessages::None) {
            builder_.CreateIntrinsic(llvm::Intrinsic::trap, {});
            return;
        }
        auto site = trap_site(span, kind, operands, message);
        auto signature = llvm::FunctionType::get(
            builder_.getVoidTy(),
            {builder_.getPtrTy(), builder_.getInt64Ty(), builder_.getInt64Ty()}, false);
        builder_.CreateCall(trap_callee("yugo_env_trap", signature), {site, a, b});
    }
    void trap(SourceSpan span, uint32_t kind, std::string_view message) {
        if (!source_.target.has_runtime()) {
            environment_trap(span, kind, YUGO_OPERANDS_NONE, message, builder_.getInt64(0),
                             builder_.getInt64(0));
            builder_.CreateUnreachable();
            return;
        }
        auto signature = llvm::FunctionType::get(builder_.getVoidTy(),
                                                 {builder_.getPtrTy(), builder_.getInt32Ty(),
                                                  builder_.getInt32Ty(), builder_.getPtrTy()},
                                                 false);
        auto callee = trap_callee("_yugo_rt_trap", signature);
        auto position = sources_.position(span);
        auto file = span.file ? sources_.output_name(span.file) : "<unknown>";
        builder_.CreateCall(callee,
                            {builder_.CreateGlobalString(file), builder_.getInt32(position.line),
                             builder_.getInt32(position.column),
                             builder_.CreateGlobalString(llvm::StringRef(message))});
        builder_.CreateUnreachable();
    }
    void assert_values(const mir::Instruction& in) {
        auto function = builder_.GetInsertBlock()->getParent();
        auto fail = llvm::BasicBlock::Create(context_, "assert", function);
        auto pass = llvm::BasicBlock::Create(context_, "checked", function);
        builder_.CreateCondBr(builder_.CreateNot(value(in.operands[0])), fail, pass,
                              llvm::MDBuilder(context_).createUnlikelyBranchWeights());
        builder_.SetInsertPoint(fail);
        auto type = function_->locals[in.operands[1].value].type;
        uint32_t kind = 0;
        auto widen = [&](llvm::Value* operand) -> llvm::Value* {
            if (source_.types.floating(type)) {
                if (brain_bits(type)) {
                    operand = widen_brain(operand);
                }
                if (!operand->getType()->isDoubleTy()) {
                    operand = builder_.CreateFPExt(operand, builder_.getDoubleTy());
                }
                return builder_.CreateBitCast(operand, builder_.getInt64Ty());
            }
            return builder_.CreateIntCast(operand, builder_.getInt64Ty(), kind == 0);
        };
        if (source_.types.floating(type)) {
            kind = 4;
        } else if (type == mir::builtin(mir::Builtin::Bool)) {
            kind = 2;
        } else if (type == mir::builtin(mir::Builtin::Char)) {
            kind = 3;
        } else {
            kind = source_.types.numeric(type).is_signed ? 0 : 1;
        }
        if (!source_.target.has_runtime()) {
            // The runtime's comparison kinds 0-4 are YUGO_OPERANDS_SIGNED..FLOAT.
            environment_trap(in.span, YUGO_TRAP_ASSERT, kind + 1, in.text,
                             widen(value(in.operands[1])), widen(value(in.operands[2])));
            builder_.CreateUnreachable();
            builder_.SetInsertPoint(pass);
            return;
        }
        auto signature = llvm::FunctionType::get(
            builder_.getVoidTy(),
            {builder_.getPtrTy(), builder_.getInt32Ty(), builder_.getInt32Ty(), builder_.getPtrTy(),
             builder_.getInt32Ty(), builder_.getInt64Ty(), builder_.getInt64Ty()},
            false);
        auto callee = trap_callee("_yugo_rt_assert_failed", signature);
        auto position = sources_.position(in.span);
        auto file = in.span.file ? sources_.output_name(in.span.file) : "<unknown>";
        builder_.CreateCall(callee,
                            {builder_.CreateGlobalString(file), builder_.getInt32(position.line),
                             builder_.getInt32(position.column),
                             builder_.CreateGlobalString(in.text), builder_.getInt32(kind),
                             widen(value(in.operands[1])), widen(value(in.operands[2]))});
        builder_.CreateUnreachable();
        builder_.SetInsertPoint(pass);
    }
    llvm::Value* case_index(mir::TypeId id, llvm::Value* stored) {
        const auto& data = source_.types.enumeration(id);
        const auto& raw = data.raw_values;
        auto width = llvm::cast<llvm::IntegerType>(stored->getType());
        bool dense = true;
        for (size_t i = 0; i < raw.size() && dense; ++i) {
            dense = llvm::APInt(width->getBitWidth(), raw[0] + i) ==
                    llvm::APInt(width->getBitWidth(), raw[i]);
        }
        if (dense) {
            auto index =
                raw[0] ? builder_.CreateSub(stored, llvm::ConstantInt::get(width, raw[0])) : stored;
            return builder_.CreateZExtOrTrunc(index, builder_.getInt32Ty());
        }
        auto function = builder_.GetInsertBlock()->getParent();
        auto done = llvm::BasicBlock::Create(context_, "case.index", function);
        auto selection = builder_.CreateSwitch(stored, done, static_cast<unsigned>(raw.size()));
        std::vector<llvm::BasicBlock*> cases;
        for (size_t i = 0; i < raw.size(); ++i) {
            auto block = llvm::BasicBlock::Create(context_, "case.raw", function);
            selection->addCase(llvm::ConstantInt::get(width, raw[i]), block);
            builder_.SetInsertPoint(block);
            builder_.CreateBr(done);
            cases.push_back(block);
        }
        builder_.SetInsertPoint(done);
        auto index =
            builder_.CreatePHI(builder_.getInt32Ty(), static_cast<unsigned>(raw.size()) + 1);
        // Bits that are no case cannot be a value of the enum; they read as its count.
        index->addIncoming(builder_.getInt32(static_cast<uint32_t>(raw.size())),
                           selection->getParent());
        for (size_t i = 0; i < cases.size(); ++i) {
            index->addIncoming(builder_.getInt32(static_cast<uint32_t>(i)), cases[i]);
        }
        return index;
    }
    cfg::EnumShape enum_shape(mir::TypeId id) {
        return layouts_.enum_shape(id).value();
    }
    llvm::Value* payload_address(mir::TypeId id, llvm::Value* pointer) {
        if (enum_shape(id).kind != cfg::EnumShape::Kind::Tagged) {
            return pointer;
        }
        return builder_.CreateStructGEP(type(id), pointer, 1);
    }
    llvm::Value* niche_case(const cfg::EnumShape& shape, llvm::Value* word) {
        return builder_.CreateSelect(builder_.CreateIsNull(word), builder_.getInt32(shape.empty),
                                     builder_.getInt32(shape.dataful));
    }
    llvm::Value* niche_address(const cfg::EnumShape& shape, llvm::Value* pointer) {
        return builder_.CreateConstInBoundsGEP1_64(builder_.getInt8Ty(), pointer,
                                                   shape.niche_offset);
    }
    llvm::Value* stored_case(mir::TypeId id, llvm::Value* pointer) {
        auto shape = enum_shape(id);
        if (shape.kind == cfg::EnumShape::Kind::Represented) {
            return case_index(id, builder_.CreateLoad(type(id), pointer));
        }
        if (shape.kind == cfg::EnumShape::Kind::Niche) {
            return niche_case(
                shape, builder_.CreateLoad(builder_.getPtrTy(), niche_address(shape, pointer)));
        }
        return builder_.CreateLoad(builder_.getInt32Ty(),
                                   builder_.CreateStructGEP(type(id), pointer, 0));
    }
    llvm::Value* value_case(mir::TypeId id, llvm::Value* value) {
        auto shape = enum_shape(id);
        if (shape.kind == cfg::EnumShape::Kind::Represented) {
            return case_index(id, value);
        }
        if (shape.kind == cfg::EnumShape::Kind::Niche) {
            auto current = source_.types.enumeration(id).variants[shape.dataful].payload;
            for (unsigned depth = 0; !value->getType()->isPointerTy() && depth < 256; ++depth) {
                auto kind = source_.types[current].kind;
                if (kind == mir::TypeKind::Array) {
                    value = builder_.CreateExtractValue(value, 0);
                    current = source_.types.array(current).element;
                } else if (kind == mir::TypeKind::Record || kind == mir::TypeKind::Tuple) {
                    const auto& fields = source_.types.record(current).fields;
                    unsigned field = 0;
                    while (field < fields.size() && !layouts_.niche(fields[field].type)) {
                        ++field;
                    }
                    value = builder_.CreateExtractValue(value, field_element(current, field));
                    current = fields[field].type;
                } else {
                    value = builder_.CreateExtractValue(value, 0);
                }
            }
            return niche_case(shape, value);
        }
        return builder_.CreateExtractValue(value, 0);
    }
    // Store a computed case only after its payload: a niche enum represents the empty
    // case by clearing a word of that payload.
    void store_case(mir::TypeId id, llvm::Value* pointer, llvm::Value* index) {
        auto shape = enum_shape(id);
        if (shape.kind == cfg::EnumShape::Kind::Represented) {
            assert(llvm::isa<llvm::ConstantInt>(index));
            auto raw = source_.types.enumeration(id)
                           .raw_values[llvm::cast<llvm::ConstantInt>(index)->getZExtValue()];
            builder_.CreateStore(llvm::ConstantInt::get(type(id), raw), pointer);
            return;
        }
        if (shape.kind == cfg::EnumShape::Kind::Niche) {
            auto address = niche_address(shape, pointer);
            auto null = llvm::ConstantPointerNull::get(builder_.getPtrTy());
            if (auto constant = llvm::dyn_cast<llvm::ConstantInt>(index)) {
                if (constant->getZExtValue() == shape.empty) {
                    builder_.CreateStore(null, address);
                }
                return;
            }
            auto stored = builder_.CreateLoad(builder_.getPtrTy(), address);
            builder_.CreateStore(
                builder_.CreateSelect(builder_.CreateICmpEQ(index, builder_.getInt32(shape.empty)),
                                      null, stored),
                address);
            return;
        }
        builder_.CreateStore(index, builder_.CreateStructGEP(type(id), pointer, 0));
    }
    void store_case(mir::TypeId id, llvm::Value* pointer, uint32_t index) {
        store_case(id, pointer, builder_.getInt32(index));
    }
    void guard(llvm::Value* invalid, SourceSpan span, uint32_t kind, std::string_view message) {
        auto function = builder_.GetInsertBlock()->getParent();
        auto fail = llvm::BasicBlock::Create(context_, "trap", function);
        auto pass = llvm::BasicBlock::Create(context_, "checked", function);
        builder_.CreateCondBr(invalid, fail, pass,
                              llvm::MDBuilder(context_).createUnlikelyBranchWeights());
        builder_.SetInsertPoint(fail);
        trap(span, kind, message);
        builder_.SetInsertPoint(pass);
    }
    llvm::Value* cached_column_span(const mir::Place& place) {
        if (!place.base.is_local() || place.projections.size() != 1 ||
            place.projections[0].kind != mir::ProjectionKind::Field) {
            return nullptr;
        }
        auto key = (uint64_t(place.base.value) << 32) | place.projections[0].field;
        auto found = column_parameter_spans_.find(key);
        return found == column_parameter_spans_.end() ? nullptr : found->second;
    }
    llvm::Value* span_descriptor(const mir::Place& place, SourceSpan span) {
        if (auto cached = cached_column_span(place)) {
            return cached;
        }
        auto span_type = mir::place_type(source_, *function_, place);
        return builder_.CreateLoad(type(span_type), address(place, span));
    }
    llvm::Value* address(const mir::Place& place, SourceSpan span) {
        llvm::Value* pointer;
        mir::TypeId current;
        if (place.base.is_global()) {
            const auto& global = source_.globals[place.base.value];
            pointer = this->global(place.base.value);
            if (!global.external && global_ready_[place.base.value]) {
                auto ready =
                    builder_.CreateLoad(builder_.getInt8Ty(), global_ready_[place.base.value]);
                ready->setAtomic(llvm::AtomicOrdering::Acquire);
                guard(builder_.CreateICmpEQ(ready, builder_.getInt8(0)), span, YUGO_TRAP_RUNTIME,
                      "global '" + global.name + "' accessed before initialization completed");
            }
            current = global.type;
        } else {
            pointer = locals_[place.base.value];
            current = function_->locals[place.base.value].type;
        }
        mir::Place prefix{place.base, {}};
        for (auto projection : place.projections) {
            if (projection.kind == mir::ProjectionKind::Field) {
                if (source_.types.record(current).c_layout.explicit_layout) {
                    pointer = builder_.CreateGEP(builder_.getInt8Ty(), pointer,
                                                 builder_.getInt64(source_.types.record(current)
                                                                       .fields[projection.field]
                                                                       .c_layout.offset));
                }
                // Union members and a simd vector's lanes start at the record's address.
                if (!source_.types.record(current).union_layout &&
                    !source_.types.record(current).c_layout.explicit_layout &&
                    !source_.types.record(current).simd) {
                    pointer = builder_.CreateStructGEP(type(current), pointer,
                                                       field_element(current, projection.field));
                }
                current = source_.types.record(current).fields[projection.field].type;
            } else if (projection.kind == mir::ProjectionKind::Payload) {
                auto tag = stored_case(current, pointer);
                guard(builder_.CreateICmpNE(tag, builder_.getInt32(projection.field)), span,
                      YUGO_TRAP_ENUM_PAYLOAD, "invalid enum payload access");
                pointer = payload_address(current, pointer);
                current = source_.types.enumeration(current).variants[projection.field].payload;
            } else if (projection.kind == mir::ProjectionKind::SpanIndex) {
                auto descriptor = cached_column_span(prefix);
                if (!descriptor) {
                    descriptor = builder_.CreateLoad(type(current), pointer);
                }
                auto scalar = source_.types.numeric(function_->locals[projection.index.value].type);
                auto index = builder_.CreateIntCast(value(projection.index), builder_.getInt64Ty(),
                                                    scalar.is_signed);
                if (!projection.in_range) {
                    guard(builder_.CreateICmpUGE(
                              index, wide_count(builder_.CreateExtractValue(descriptor, 1))),
                          span, YUGO_TRAP_BOUNDS, "span index out of bounds");
                }
                current = source_.types.span(current).element;
                pointer = builder_.CreateInBoundsGEP(
                    type(current), builder_.CreateExtractValue(descriptor, 0), index);
            } else if (projection.kind == mir::ProjectionKind::GuardPayload) {
                auto guard = source_.types.guard(current);
                pointer = payload_data(cfg::guard_owner(guard.kind),
                                       builder_.CreateLoad(builder_.getPtrTy(), pointer));
                current = guard.element;
            } else if (projection.kind == mir::ProjectionKind::OwnerPayload) {
                auto owner = source_.types.owner(current);
                if (source_.types.dynamic_payload(current)) {
                    auto erased = builder_.CreateLoad(type(current), pointer);
                    pointer = erased_payload(builder_.CreateExtractValue(erased, 0),
                                             builder_.CreateExtractValue(erased, 1));
                } else {
                    pointer = owner_payload(owner.element,
                                            builder_.CreateLoad(builder_.getPtrTy(), pointer));
                }
                current = owner.element;
            } else if (projection.kind == mir::ProjectionKind::Dereference) {
                pointer =
                    c_load(pointer, current, mir::c_place_access(source_, *function_, prefix));
                // A raw operation still needs unsafe in Collect. This check improves
                // diagnostics; it does not make an arbitrary address valid.
                if (!prefix.projections.empty() || !pointer_guards_.checked(prefix.base.local())) {
                    guard(builder_.CreateIsNull(pointer), span, YUGO_TRAP_NULL_POINTER,
                          "null pointer");
                }
                current = source_.types.pointer(current).element;
            } else {
                auto array = source_.types.array(current);
                auto index_type = function_->locals[projection.index.value].type;
                auto scalar = source_.types.numeric(index_type);
                if (auto constant = constants_[projection.index.value];
                    constant && *constant < array.count &&
                    !(scalar.is_signed && (*constant >> (scalar.bits - 1)) & 1)) {
                    pointer = builder_.CreateInBoundsGEP(
                        type(current), pointer,
                        {builder_.getInt64(0), builder_.getInt64(*constant)});
                    current = array.element;
                    prefix.projections.push_back(projection);
                    continue;
                }
                auto index = builder_.CreateIntCast(value(projection.index), builder_.getInt64Ty(),
                                                    scalar.is_signed);
                if (!projection.in_range) {
                    guard(builder_.CreateICmpUGE(index, builder_.getInt64(array.count)), span,
                          YUGO_TRAP_BOUNDS, "index out of bounds");
                }
                pointer = builder_.CreateInBoundsGEP(type(current), pointer,
                                                     {builder_.getInt64(0), index});
                current = array.element;
            }
            prefix.projections.push_back(projection);
        }
        return pointer;
    }
    llvm::Value* integer_binary(const mir::Instruction& in, mir::TypeId operand_type,
                                llvm::Value* lhs, llvm::Value* rhs) {
        if (lhs->getType()->isPointerTy()) {
            return in.binary == mir::Binary::Equal ? builder_.CreateICmpEQ(lhs, rhs)
                                                   : builder_.CreateICmpNE(lhs, rhs);
        }
        auto scalar = source_.types.numeric(operand_type);
        auto op = in.binary;
        auto llvm_type = lhs->getType();
        auto zero = llvm::ConstantInt::get(llvm_type, 0);
        if (in.checked && (op == mir::Binary::Add || op == mir::Binary::Subtract ||
                           op == mir::Binary::Multiply)) {
            llvm::Intrinsic::ID intrinsic;
            if (op == mir::Binary::Add) {
                intrinsic = scalar.is_signed ? llvm::Intrinsic::sadd_with_overflow
                                             : llvm::Intrinsic::uadd_with_overflow;
            } else if (op == mir::Binary::Subtract) {
                intrinsic = scalar.is_signed ? llvm::Intrinsic::ssub_with_overflow
                                             : llvm::Intrinsic::usub_with_overflow;
            } else {
                intrinsic = scalar.is_signed ? llvm::Intrinsic::smul_with_overflow
                                             : llvm::Intrinsic::umul_with_overflow;
            }
            auto result = builder_.CreateIntrinsic(intrinsic, {llvm_type}, {lhs, rhs});
            guard(builder_.CreateExtractValue(result, 1), in.span, YUGO_TRAP_OVERFLOW,
                  "integer overflow");
            return builder_.CreateExtractValue(result, 0);
        }
        switch (op) {
        case mir::Binary::Add:
            return builder_.CreateAdd(lhs, rhs);
        case mir::Binary::Subtract:
            return builder_.CreateSub(lhs, rhs);
        case mir::Binary::Multiply:
            return builder_.CreateMul(lhs, rhs);
        case mir::Binary::Divide:
        case mir::Binary::Remainder:
            guard(builder_.CreateICmpEQ(rhs, zero), in.span, YUGO_TRAP_DIVISION_BY_ZERO,
                  "division by zero");
            if (scalar.is_signed) {
                auto min =
                    llvm::ConstantInt::get(context_, llvm::APInt::getSignedMinValue(scalar.bits));
                auto minus_one = llvm::ConstantInt::getSigned(llvm_type, -1);
                guard(builder_.CreateAnd(builder_.CreateICmpEQ(lhs, min),
                                         builder_.CreateICmpEQ(rhs, minus_one)),
                      in.span, YUGO_TRAP_DIVISION_OVERFLOW, "integer division overflow");
            }
            if (op == mir::Binary::Divide) {
                return scalar.is_signed ? builder_.CreateSDiv(lhs, rhs)
                                        : builder_.CreateUDiv(lhs, rhs);
            }
            return scalar.is_signed ? builder_.CreateSRem(lhs, rhs) : builder_.CreateURem(lhs, rhs);
        case mir::Binary::Equal:
            return builder_.CreateICmpEQ(lhs, rhs);
        case mir::Binary::NotEqual:
            return builder_.CreateICmpNE(lhs, rhs);
        case mir::Binary::Less:
            return scalar.is_signed ? builder_.CreateICmpSLT(lhs, rhs)
                                    : builder_.CreateICmpULT(lhs, rhs);
        case mir::Binary::LessEqual:
            return scalar.is_signed ? builder_.CreateICmpSLE(lhs, rhs)
                                    : builder_.CreateICmpULE(lhs, rhs);
        case mir::Binary::Greater:
            return scalar.is_signed ? builder_.CreateICmpSGT(lhs, rhs)
                                    : builder_.CreateICmpUGT(lhs, rhs);
        case mir::Binary::GreaterEqual:
            return scalar.is_signed ? builder_.CreateICmpSGE(lhs, rhs)
                                    : builder_.CreateICmpUGE(lhs, rhs);
        case mir::Binary::BitAnd:
            return builder_.CreateAnd(lhs, rhs);
        case mir::Binary::BitOr:
            return builder_.CreateOr(lhs, rhs);
        case mir::Binary::BitXor:
            return builder_.CreateXor(lhs, rhs);
        case mir::Binary::ShiftLeft:
        case mir::Binary::ShiftRight:
            guard(builder_.CreateICmpUGE(rhs, llvm::ConstantInt::get(llvm_type, scalar.bits)),
                  in.span, YUGO_TRAP_SHIFT, "invalid shift count");
            if (op == mir::Binary::ShiftLeft) {
                return builder_.CreateShl(lhs, rhs);
            }
            return scalar.is_signed ? builder_.CreateAShr(lhs, rhs) : builder_.CreateLShr(lhs, rhs);
        }
        return nullptr;
    }
    bool narrow_float(mir::TypeId type) const {
        return source_.types.floating(type) &&
               cfg::narrow_float(cfg::float_format_of(source_.types, type));
    }
    bool brain_bits(mir::TypeId id) const {
        return is_x86(source_.target.architecture) && id == mir::builtin(mir::Builtin::BF16);
    }
    llvm::Type* lane_shape(llvm::Type* scalar, llvm::Type* shape) {
        if (auto vector = llvm::dyn_cast<llvm::VectorType>(shape)) {
            return llvm::VectorType::get(scalar, vector->getElementCount());
        }
        return scalar;
    }
    llvm::Value* widen_brain(llvm::Value* bits) {
        auto integer = lane_shape(builder_.getInt32Ty(), bits->getType());
        auto single = lane_shape(builder_.getFloatTy(), bits->getType());
        return builder_.CreateBitCast(builder_.CreateShl(builder_.CreateZExt(bits, integer), 16),
                                      single);
    }
    llvm::Value* sign_bits(llvm::Value* x, llvm::Value* flip, llvm::Value* sign_source) {
        auto i16 = builder_.getInt16Ty();
        auto bits = builder_.CreateBitCast(x, i16);
        llvm::Value* result;
        if (flip) {
            result = builder_.CreateXor(bits, flip);
        } else {
            result = builder_.CreateAnd(bits, builder_.getInt16(0x7fff));
            if (sign_source) {
                auto sign = builder_.CreateAnd(builder_.CreateBitCast(sign_source, i16),
                                               builder_.getInt16(0x8000));
                result = builder_.CreateOr(result, sign);
            }
        }
        return builder_.CreateBitCast(result, x->getType());
    }
    // Promoted llvm.fma would round twice. The binary64 product is exact; rounding its
    // sum to odd before fptrunc gives one correctly rounded 16-bit result.
    llvm::Value* fma16(llvm::Value* x, llvm::Value* y, llvm::Value* z, llvm::Type* type) {
        bool brain = type->isIntegerTy(16);
        if (brain) {
            x = widen_brain(x);
            y = widen_brain(y);
            z = widen_brain(z);
        }
        auto f64 = builder_.getDoubleTy();
        auto i64 = builder_.getInt64Ty();
        auto a = builder_.CreateFPExt(x, f64), b = builder_.CreateFPExt(y, f64);
        auto c = builder_.CreateFPExt(z, f64);
        auto product = builder_.CreateFMul(a, b);
        auto sum = builder_.CreateFAdd(product, c);
        auto back = builder_.CreateFSub(sum, product);
        auto error =
            builder_.CreateFAdd(builder_.CreateFSub(product, builder_.CreateFSub(sum, back)),
                                builder_.CreateFSub(c, back));
        auto zero = llvm::ConstantFP::get(f64, 0.0);
        auto bits = builder_.CreateBitCast(sum, i64);
        // An infinite or NaN sum has a NaN error, which compares unordered: no nudge.
        auto inexact = builder_.CreateFCmpONE(error, zero);
        auto even = builder_.CreateICmpEQ(builder_.CreateAnd(bits, builder_.getInt64(1)),
                                          builder_.getInt64(0));
        auto outward = builder_.CreateICmpEQ(builder_.CreateFCmpOGT(error, zero),
                                             builder_.CreateFCmpOGT(sum, zero));
        auto step =
            builder_.CreateSelect(outward, builder_.getInt64(1), builder_.getInt64(UINT64_MAX));
        auto odd = builder_.CreateSelect(builder_.CreateAnd(inexact, even),
                                         builder_.CreateAdd(bits, step), bits);
        auto result = builder_.CreateBitCast(odd, f64);
        return brain || type->isBFloatTy() ? round_to_brain(result)
                                           : builder_.CreateFPTrunc(result, type);
    }
    // LLVM 22 bfloat expansion can turn NaNs into -0. Preserve their sign and high payload
    // explicitly; binary64 first rounds to odd in binary32 to avoid double rounding.
    llvm::Value* round_to_brain(llvm::Value* value) {
        auto f32 = lane_shape(builder_.getFloatTy(), value->getType());
        auto i32 = lane_shape(builder_.getInt32Ty(), value->getType());
        auto integer = [&](uint64_t n) { return llvm::ConstantInt::get(i32, n); };
        llvm::Value* single;
        if (value->getType()->getScalarType()->isDoubleTy()) {
            auto rounded = builder_.CreateFPTrunc(value, f32);
            auto bits = builder_.CreateBitCast(rounded, i32);
            auto back = builder_.CreateFPExt(rounded, value->getType());
            // Unordered (NaN) compares false: no nudge.
            auto inexact = builder_.CreateFCmpONE(back, value);
            auto even = builder_.CreateICmpEQ(builder_.CreateAnd(bits, integer(1)), integer(0));
            auto outward =
                builder_.CreateFCmpOGT(builder_.CreateUnaryIntrinsic(llvm::Intrinsic::fabs, value),
                                       builder_.CreateUnaryIntrinsic(llvm::Intrinsic::fabs, back));
            auto step = builder_.CreateSelect(outward, integer(1), integer(UINT32_MAX));
            single = builder_.CreateSelect(builder_.CreateAnd(inexact, even),
                                           builder_.CreateAdd(bits, step), bits);
        } else {
            auto wide = value->getType() == f32 ? value : builder_.CreateFPExt(value, f32);
            single = builder_.CreateBitCast(wide, i32);
        }
        auto nan = builder_.CreateFCmpUNO(builder_.CreateBitCast(single, f32),
                                          builder_.CreateBitCast(single, f32));
        auto lsb = builder_.CreateAnd(builder_.CreateLShr(single, 16), integer(1));
        auto nearest = builder_.CreateLShr(
            builder_.CreateAdd(single, builder_.CreateAdd(lsb, integer(0x7fff))), 16);
        auto quiet = builder_.CreateOr(builder_.CreateLShr(single, 16), integer(0x40));
        auto bits16 = builder_.CreateTrunc(builder_.CreateSelect(nan, quiet, nearest),
                                           lane_shape(builder_.getInt16Ty(), value->getType()));
        return brain_bits(mir::builtin(mir::Builtin::BF16))
                   ? bits16
                   : builder_.CreateBitCast(bits16,
                                            lane_shape(builder_.getBFloatTy(), value->getType()));
    }
    llvm::Value* binary(const mir::Instruction& in, mir::TypeId operand_type, llvm::Value* lhs,
                        llvm::Value* rhs) {
        if (!source_.types.floating(operand_type)) {
            return integer_binary(in, operand_type, lhs, rhs);
        }
        bool brain = brain_bits(operand_type);
        if (brain) {
            lhs = widen_brain(lhs);
            rhs = widen_brain(rhs);
        }
        auto rounded = [&](llvm::Value* value) { return brain ? round_to_brain(value) : value; };
        switch (in.binary) {
        case mir::Binary::Add:
            return rounded(builder_.CreateFAdd(lhs, rhs));
        case mir::Binary::Subtract:
            return rounded(builder_.CreateFSub(lhs, rhs));
        case mir::Binary::Multiply:
            return rounded(builder_.CreateFMul(lhs, rhs));
        case mir::Binary::Divide:
            return rounded(builder_.CreateFDiv(lhs, rhs));
        case mir::Binary::Equal:
            return builder_.CreateFCmpOEQ(lhs, rhs);
        case mir::Binary::NotEqual:
            return builder_.CreateFCmpUNE(lhs, rhs);
        case mir::Binary::Less:
            return builder_.CreateFCmpOLT(lhs, rhs);
        case mir::Binary::LessEqual:
            return builder_.CreateFCmpOLE(lhs, rhs);
        case mir::Binary::Greater:
            return builder_.CreateFCmpOGT(lhs, rhs);
        case mir::Binary::GreaterEqual:
            return builder_.CreateFCmpOGE(lhs, rhs);
        default:
            return nullptr;
        }
    }
    llvm::Value* cast(const mir::Instruction& in, mir::TypeId from, mir::TypeId to,
                      llvm::Value* operand) {
        if (from == to) {
            return operand;
        }
        bool from_float = source_.types.floating(from), to_float = source_.types.floating(to);
        auto source = source_.types.numeric(from), target = source_.types.numeric(to);
        if (brain_bits(from)) {
            operand = widen_brain(operand);
        }
        if (!in.checked) {
            return builder_.CreateIntCast(operand, type(to), source.is_signed);
        }
        if (to == mir::builtin(mir::Builtin::Char)) {
            auto wide = builder_.CreateIntCast(operand, builder_.getIntNTy(65), source.is_signed);
            auto constant = [&](uint64_t value) {
                return llvm::ConstantInt::get(wide->getType(), value);
            };
            auto surrogate = builder_.CreateAnd(builder_.CreateICmpUGE(wide, constant(0xd800)),
                                                builder_.CreateICmpULE(wide, constant(0xdfff)));
            auto invalid =
                builder_.CreateOr(builder_.CreateICmpUGT(wide, constant(0x10ffff)), surrogate);
            guard(invalid, in.span, YUGO_TRAP_CONVERSION,
                  "Char conversion requires a Unicode scalar");
            return builder_.CreateIntCast(operand, type(to), false);
        }
        if (to_float) {
            if (from_float) {
                if (from != to && to == mir::builtin(mir::Builtin::BF16)) {
                    return round_to_brain(operand);
                }
                if (from != to && narrow_float(from) && narrow_float(to) &&
                    !operand->getType()->isFloatTy()) {
                    // bf16 -> f16 through the exact binary32 value: one rounding.
                    operand = builder_.CreateFPExt(operand, builder_.getFloatTy());
                }
                return builder_.CreateFPCast(operand, type(to));
            }
            if (brain_bits(to)) {
                return runtime(
                    source.is_signed ? "_yugo_rt_i64_to_bf16" : "_yugo_rt_u64_to_bf16",
                    builder_.getInt16Ty(),
                    {builder_.CreateIntCast(operand, builder_.getInt64Ty(), source.is_signed)});
            }
            return source.is_signed ? builder_.CreateSIToFP(operand, type(to))
                                    : builder_.CreateUIToFP(operand, type(to));
        }
        if (from_float) {
            // Widen before testing bounds; no LLVM float-to-int poison is reachable.
            auto wide = builder_.CreateFPCast(operand, builder_.getDoubleTy());
            auto lower = llvm::ConstantFP::get(
                builder_.getDoubleTy(), target.is_signed ? -std::ldexp(1.0, target.bits - 1) : 0);
            auto upper = llvm::ConstantFP::get(
                builder_.getDoubleTy(), std::ldexp(1.0, target.bits - (target.is_signed ? 1 : 0)));
            // The value truncated toward zero must fit: -0.5 becomes 0, as 255.5 becomes 255.
            auto truncated = builder_.CreateUnaryIntrinsic(llvm::Intrinsic::trunc, wide);
            auto valid = builder_.CreateAnd(builder_.CreateFCmpOGE(truncated, lower),
                                            builder_.CreateFCmpOLT(wide, upper));
            guard(builder_.CreateNot(valid), in.span, YUGO_TRAP_CONVERSION,
                  "numeric conversion out of range");
            return target.is_signed ? builder_.CreateFPToSI(operand, type(to))
                                    : builder_.CreateFPToUI(operand, type(to));
        }
        // Compare in an extra bit so signedness changes cannot reinterpret a bound.
        auto wide_type = builder_.getIntNTy(65);
        auto wide = builder_.CreateIntCast(operand, wide_type, source.is_signed);
        auto lower = target.is_signed ? llvm::APInt::getSignedMinValue(target.bits).sext(65)
                                      : llvm::APInt(65, 0);
        auto upper = target.is_signed ? llvm::APInt::getSignedMaxValue(target.bits).zext(65)
                                      : llvm::APInt::getMaxValue(target.bits).zext(65);
        auto invalid = builder_.CreateOr(
            builder_.CreateICmpSLT(wide, llvm::ConstantInt::get(context_, lower)),
            builder_.CreateICmpSGT(wide, llvm::ConstantInt::get(context_, upper)));
        guard(invalid, in.span, YUGO_TRAP_CONVERSION, "numeric conversion out of range");
        return builder_.CreateIntCast(operand, type(to), source.is_signed);
    }
    void print(const mir::Instruction& in) {
        auto argument = value(in.operands[0]);
        auto source = function_->locals[in.operands[0].value].type;
        std::string symbol;
        std::vector<llvm::Value*> arguments;
        if (source == mir::builtin(mir::Builtin::String)) {
            symbol = "_yugo_rt_print_string";
            arguments = {builder_.CreateExtractValue(argument, 0),
                         wide_count(builder_.CreateExtractValue(argument, 1))};
        } else if (source == mir::builtin(mir::Builtin::Bool)) {
            symbol = "_yugo_rt_print_bool";
            arguments = {builder_.CreateZExt(argument, builder_.getInt8Ty())};
        } else if (source == mir::builtin(mir::Builtin::Char)) {
            symbol = "_yugo_rt_print_char";
            arguments = {argument};
        } else if (source_.types.floating(source)) {
            auto format = cfg::float_format_of(source_.types, source);
            auto bits = builder_.CreateBitCast(
                argument, builder_.getIntNTy(argument->getType()->getPrimitiveSizeInBits()));
            symbol = "_yugo_rt_print_float";
            arguments = {builder_.CreateZExt(bits, builder_.getInt64Ty()),
                         builder_.getInt32(static_cast<uint32_t>(format))};
        } else {
            auto sign = source_.types.numeric(source).is_signed;
            symbol = sign ? "_yugo_rt_print_i64" : "_yugo_rt_print_u64";
            arguments = {builder_.CreateIntCast(argument, builder_.getInt64Ty(), sign)};
        }
        runtime(symbol, builder_.getVoidTy(), std::move(arguments));
    }
    llvm::Function* thread_invoker(mir::TypeId callable) {
        if (auto found = thread_invokers_.find(callable.value); found != thread_invokers_.end()) {
            return found->second;
        }
        llvm::IRBuilderBase::InsertPointGuard insertion(builder_);
        builder_.SetCurrentDebugLocation(llvm::DebugLoc());
        auto ptr = builder_.getPtrTy();
        auto signature = llvm::FunctionType::get(builder_.getVoidTy(), {ptr, ptr, ptr}, false);
        auto thunk =
            llvm::Function::Create(signature, llvm::Function::InternalLinkage,
                                   "yugo_thread_invoke_" + std::to_string(++glue_count_), module_);
        thread_invokers_[callable.value] = thunk;
        glue_location(thunk);
        builder_.SetInsertPoint(llvm::BasicBlock::Create(context_, "entry", thunk));
        const auto& callback = source_.types.function(callable);
        auto input = type(callback.parameters[0]);
        auto plan = abi_signature(callback.result, {{"", "_", callback.parameters[0]}});
        // The input buffer is the callback's to consume; a large result goes straight out.
        auto argument =
            plan.parameters[0].by_address
                ? thunk->getArg(1)
                : static_cast<llvm::Value*>(builder_.CreateLoad(input, thunk->getArg(1)));
        auto destination = plan.result.by_address ? thunk->getArg(2) : nullptr;
        auto result = abi_call(plan, thunk->getArg(0), {argument}, destination);
        if (!destination) {
            builder_.CreateStore(result, thunk->getArg(2));
        }
        builder_.CreateRetVoid();
        return thunk;
    }
    // Kernel profiles cannot use FP/SIMD registers. In little-endian words, the
    // has-zero-byte test may falsely flag bytes only above the first match; big-endian
    // targets must use the byte loop.
    llvm::Function* byte_helper(cfg::RawOp op) {
        using enum cfg::RawOp;
        auto slot = static_cast<size_t>(op) - static_cast<size_t>(BytesEqual);
        if (byte_helpers_[slot]) {
            return byte_helpers_[slot];
        }
        llvm::IRBuilderBase::InsertPointGuard insertion(builder_);
        builder_.SetCurrentDebugLocation(llvm::DebugLoc());
        auto ptr = builder_.getPtrTy();
        auto i64 = builder_.getInt64Ty();
        auto i8 = builder_.getInt8Ty();
        bool comparison = op == BytesEqual || op == CompareBytes;
        std::vector<llvm::Type*> parameters = comparison
                                                  ? std::vector<llvm::Type*>{ptr, i64, ptr, i64}
                                                  : std::vector<llvm::Type*>{ptr, i64, i64};
        if (op == FindByte) {
            parameters.push_back(i8);
        }
        auto result = op == BytesEqual ? builder_.getInt1Ty() : i64;
        const char* names[] = {"yugo_bytes_equal", "yugo_compare_bytes", "yugo_find_byte",
                               "yugo_find_non_ascii"};
        auto function =
            llvm::Function::Create(llvm::FunctionType::get(result, parameters, false),
                                   llvm::Function::InternalLinkage, names[slot], module_);
        function->setMemoryEffects(llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref));
        function->addFnAttr(llvm::Attribute::NoUnwind);
        function->addFnAttr(llvm::Attribute::WillReturn);
        function->addFnAttr(llvm::Attribute::NoSync);
        function->addFnAttr(llvm::Attribute::NoFree);
        // Inlining duplicates these helpers without a measured throughput benefit.
        function->addFnAttr(llvm::Attribute::NoInline);
        byte_helpers_[slot] = function;
        glue_location(function);
        bool words = !module_.getDataLayout().isBigEndian();
        bool vectors = words && source_.target.simd;
        auto block = [&](const char* name) {
            return llvm::BasicBlock::Create(context_, name, function);
        };
        auto load = [&](llvm::Type* type, llvm::Value* base, llvm::Value* at) {
            return builder_.CreateAlignedLoad(type, builder_.CreateGEP(i8, base, at),
                                              llvm::MaybeAlign(1));
        };
        auto constant = [&](uint64_t value) { return builder_.getInt64(value); };
        auto entry = block("entry");
        auto wide_check = block("wide"), wide = block("wide.step"), word_check = block("word"),
             word = block("word.step"), byte_check = block("byte"), byte = block("byte.step"),
             done = block("done");
        builder_.SetInsertPoint(entry);
        auto first = function->getArg(0);
        llvm::Value *second = nullptr, *count = nullptr, *start = constant(0), *pattern = nullptr;
        llvm::Value* needle = nullptr;
        llvm::BasicBlock* mismatch = nullptr;
        if (comparison) {
            second = function->getArg(2);
            auto a = function->getArg(1), b = function->getArg(3);
            if (op == BytesEqual) {
                mismatch = block("unequal");
                count = a;
                auto same = block("same");
                builder_.CreateCondBr(builder_.CreateICmpNE(a, b), mismatch, same);
                builder_.SetInsertPoint(same);
            } else {
                count = builder_.CreateBinaryIntrinsic(llvm::Intrinsic::umin, a, b);
            }
        } else {
            count = function->getArg(1);
            start = function->getArg(2);
            if (op == FindByte) {
                needle = function->getArg(3);
                pattern = builder_.CreateMul(builder_.CreateZExt(needle, i64),
                                             constant(0x0101010101010101));
            }
        }
        auto entered = builder_.GetInsertBlock();
        builder_.CreateBr(wide_check);
        // At least `bytes` left; never on big-endian targets, whose word steps are then dead.
        auto left = [&](llvm::Value* at, uint64_t bytes) -> llvm::Value* {
            return words ? builder_.CreateICmpUGE(builder_.CreateSub(count, at), constant(bytes))
                         : builder_.getFalse();
        };
        auto flags = [&](llvm::Value* word) -> llvm::Value* {
            auto highs = constant(0x8080808080808080);
            if (op == FindNonAscii) {
                return builder_.CreateAnd(word, highs);
            }
            auto bits = builder_.CreateXor(word, pattern);
            return builder_.CreateAnd(
                builder_.CreateAnd(builder_.CreateSub(bits, constant(0x0101010101010101)),
                                   builder_.CreateNot(bits)),
                highs);
        };
        auto position = [&](llvm::Value* at, llvm::Value* flagged) {
            auto zeros =
                builder_.CreateBinaryIntrinsic(llvm::Intrinsic::cttz, flagged, builder_.getTrue());
            return builder_.CreateAdd(at, builder_.CreateLShr(zeros, constant(3)));
        };
        auto differs = [&](llvm::Value* at, llvm::BasicBlock* from,
                           llvm::PHINode* bytes_at) -> llvm::BasicBlock* {
            if (op == BytesEqual) {
                return mismatch;
            }
            bytes_at->addIncoming(at, from);
            return byte_check;
        };
        auto byte_index = llvm::PHINode::Create(i64, 4, "k", byte_check);
        auto bytes16 = llvm::FixedVectorType::get(i8, 16);
        auto lanes_at = [&](llvm::Value* at) -> llvm::Value* {
            auto x = load(bytes16, first, at);
            if (comparison) {
                return builder_.CreateICmpNE(x, load(bytes16, second, at));
            }
            if (op == FindByte) {
                return builder_.CreateICmpEQ(x, builder_.CreateVectorSplat(16, needle));
            }
            return builder_.CreateICmpSLT(x, llvm::Constant::getNullValue(bytes16));
        };
        auto lane_mask = [&](llvm::Value* lanes) {
            return builder_.CreateZExt(builder_.CreateBitCast(lanes, builder_.getInt16Ty()), i64);
        };
        auto first_set = [&](llvm::Value* at, llvm::Value* mask) {
            return builder_.CreateAdd(at, builder_.CreateBinaryIntrinsic(llvm::Intrinsic::cttz,
                                                                         mask, builder_.getTrue()));
        };
        uint64_t step = vectors ? 32 : 16;
        auto half_check = vectors ? block("half") : word_check;
        builder_.SetInsertPoint(wide_check);
        auto i = builder_.CreatePHI(i64, 2, "i");
        i->addIncoming(start, entered);
        builder_.CreateCondBr(left(i, step), wide, half_check);
        builder_.SetInsertPoint(wide);
        auto next = builder_.CreateAdd(i, constant(vectors ? 16 : 8));
        auto after = builder_.CreateAdd(i, constant(step));
        if (vectors) {
            auto l0 = lanes_at(i), l1 = lanes_at(next);
            auto any = builder_.CreateOrReduce(builder_.CreateOr(l0, l1));
            if (comparison) {
                builder_.CreateCondBr(any, differs(i, wide, byte_index), wide_check);
            } else {
                auto found = block("wide.found");
                builder_.CreateCondBr(any, found, wide_check);
                builder_.SetInsertPoint(found);
                auto mask = builder_.CreateOr(lane_mask(l0),
                                              builder_.CreateShl(lane_mask(l1), constant(16)));
                builder_.CreateRet(first_set(i, mask));
            }
        } else if (comparison) {
            auto x0 = load(i64, first, i), y0 = load(i64, second, i);
            auto x1 = load(i64, first, next), y1 = load(i64, second, next);
            auto diff = builder_.CreateOr(builder_.CreateXor(x0, y0), builder_.CreateXor(x1, y1));
            auto target = differs(i, wide, byte_index);
            builder_.CreateCondBr(builder_.CreateICmpNE(diff, constant(0)), target, wide_check);
        } else {
            auto t0 = flags(load(i64, first, i)), t1 = flags(load(i64, first, next));
            auto found = block("wide.found");
            builder_.CreateCondBr(builder_.CreateICmpNE(builder_.CreateOr(t0, t1), constant(0)),
                                  found, wide_check);
            builder_.SetInsertPoint(found);
            builder_.CreateRet(builder_.CreateSelect(builder_.CreateICmpNE(t0, constant(0)),
                                                     position(i, t0), position(next, t1)));
        }
        i->addIncoming(after, wide);
        llvm::Value* at = i;
        if (vectors) {
            auto half = block("half.step"), half_rest = block("half.rest");
            builder_.SetInsertPoint(half_check);
            builder_.CreateCondBr(left(i, 16), half, word_check);
            builder_.SetInsertPoint(half);
            auto lanes = lanes_at(i);
            auto any = builder_.CreateOrReduce(lanes);
            if (comparison) {
                builder_.CreateCondBr(any, differs(i, half, byte_index), half_rest);
            } else {
                auto found = block("half.found");
                builder_.CreateCondBr(any, found, half_rest);
                builder_.SetInsertPoint(found);
                builder_.CreateRet(first_set(i, lane_mask(lanes)));
            }
            builder_.SetInsertPoint(half_rest);
            auto half_end = builder_.CreateAdd(i, constant(16));
            builder_.CreateBr(word_check);
            builder_.SetInsertPoint(word_check);
            auto position_at = builder_.CreatePHI(i64, 2, "j");
            position_at->addIncoming(i, half_check);
            position_at->addIncoming(half_end, half_rest);
            at = position_at;
        }
        builder_.SetInsertPoint(word_check);
        builder_.CreateCondBr(left(at, 8), word, byte_check);
        byte_index->addIncoming(at, word_check);
        builder_.SetInsertPoint(word);
        auto word_end = builder_.CreateAdd(at, constant(8));
        if (comparison) {
            auto diff = builder_.CreateXor(load(i64, first, at), load(i64, second, at));
            auto target = differs(at, word, byte_index);
            auto rest = block("word.rest");
            builder_.CreateCondBr(builder_.CreateICmpNE(diff, constant(0)), target, rest);
            builder_.SetInsertPoint(rest);
        } else {
            auto t = flags(load(i64, first, at));
            auto found = block("word.found"), rest = block("word.rest");
            builder_.CreateCondBr(builder_.CreateICmpNE(t, constant(0)), found, rest);
            builder_.SetInsertPoint(found);
            builder_.CreateRet(position(at, t));
            builder_.SetInsertPoint(rest);
        }
        byte_index->addIncoming(word_end, builder_.GetInsertBlock());
        builder_.CreateBr(byte_check);
        builder_.SetInsertPoint(byte_check);
        builder_.CreateCondBr(builder_.CreateICmpULT(byte_index, count), byte, done);
        builder_.SetInsertPoint(byte);
        auto x = load(i8, first, byte_index);
        auto advanced = builder_.CreateAdd(byte_index, constant(1));
        auto hit = block("byte.found");
        if (comparison) {
            auto y = load(i8, second, byte_index);
            builder_.CreateCondBr(builder_.CreateICmpNE(x, y), hit, byte_check);
            builder_.SetInsertPoint(hit);
            if (op == BytesEqual) {
                builder_.CreateBr(mismatch);
            } else {
                builder_.CreateRet(builder_.CreateSelect(builder_.CreateICmpULT(x, y),
                                                         constant(uint64_t(-1)), constant(1)));
            }
        } else {
            auto matched = op == FindByte ? builder_.CreateICmpEQ(x, needle)
                                          : builder_.CreateICmpSLT(x, builder_.getInt8(0));
            builder_.CreateCondBr(matched, hit, byte_check);
            builder_.SetInsertPoint(hit);
            builder_.CreateRet(byte_index);
        }
        byte_index->addIncoming(advanced, byte);
        // The byte loop covers at most 15 bytes after the word steps: keep it a plain loop.
        auto repeat = llvm::cast<llvm::BranchInst>(byte->getTerminator());
        auto vectorize = llvm::MDNode::get(
            context_, {llvm::MDString::get(context_, "llvm.loop.vectorize.enable"),
                       llvm::ConstantAsMetadata::get(builder_.getFalse())});
        auto unroll = llvm::MDNode::get(
            context_, {llvm::MDString::get(context_, "llvm.loop.unroll.disable")});
        auto loop = llvm::MDNode::getDistinct(context_, {nullptr, vectorize, unroll});
        loop->replaceOperandWith(0, loop);
        repeat->setMetadata(llvm::LLVMContext::MD_loop, loop);
        builder_.SetInsertPoint(done);
        if (op == BytesEqual) {
            builder_.CreateRet(builder_.getTrue());
            builder_.SetInsertPoint(mismatch);
            builder_.CreateRet(builder_.getFalse());
        } else if (op == CompareBytes) {
            auto a = function->getArg(1), b = function->getArg(3);
            builder_.CreateRet(
                builder_.CreateSelect(builder_.CreateICmpULT(a, b), constant(uint64_t(-1)),
                                      builder_.CreateZExt(builder_.CreateICmpUGT(a, b), i64)));
        } else {
            builder_.CreateRet(count);
        }
        return function;
    }
    llvm::Function* utf8_helper() {
        if (utf8_helper_) {
            return utf8_helper_;
        }
        llvm::IRBuilderBase::InsertPointGuard insertion(builder_);
        builder_.SetCurrentDebugLocation(llvm::DebugLoc());
        auto i8 = builder_.getInt8Ty();
        auto i64 = builder_.getInt64Ty();
        auto function = llvm::Function::Create(
            llvm::FunctionType::get(builder_.getInt1Ty(), {builder_.getPtrTy(), i64}, false),
            llvm::Function::InternalLinkage, "yugo_is_utf8", module_);
        utf8_helper_ = function;
        function->setMemoryEffects(llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref));
        for (auto attribute :
             {llvm::Attribute::NoUnwind, llvm::Attribute::WillReturn, llvm::Attribute::NoSync,
              llvm::Attribute::NoFree, llvm::Attribute::NoInline}) {
            function->addFnAttr(attribute);
        }
        glue_location(function);
        auto block = [&](const char* name) {
            return llvm::BasicBlock::Create(context_, name, function);
        };
        auto base = function->getArg(0), count = function->getArg(1);
        auto entry = block("entry"), scalar = block("scalar"), byte = block("byte"),
             ascii = block("ascii"), non_ascii = block("non.ascii"), valid = block("valid"),
             invalid = block("invalid");
        auto at = llvm::PHINode::Create(i64, 5, "at", scalar);
        auto load = [&](llvm::Type* type, llvm::Value* index) {
            return builder_.CreateAlignedLoad(type, builder_.CreateGEP(i8, base, index),
                                              llvm::MaybeAlign(1));
        };
        auto advance = [&](llvm::Value* index, unsigned length) {
            auto next = builder_.CreateAdd(index, builder_.getInt64(length));
            at->addIncoming(next, builder_.GetInsertBlock());
            builder_.CreateBr(scalar);
        };
        builder_.SetInsertPoint(entry);
        // Reuse the wider ASCII scan and begin UTF-8 checks at the first high byte.
        // Its result is a scalar boundary (or count), so no prefix state is needed.
        auto start = builder_.CreateCall(byte_helper(cfg::RawOp::FindNonAscii),
                                         {base, count, builder_.getInt64(0)});
        if (source_.target.simd) {
            auto wide = block("wide"), chunk = block("chunk"), ascii_chunk = block("ascii.chunk"),
                 check = block("check.chunk"), next = block("next.chunk");
            builder_.CreateBr(wide);
            builder_.SetInsertPoint(wide);
            auto position = builder_.CreatePHI(i64, 3, "position");
            position->addIncoming(start, entry);
            builder_.CreateCondBr(
                builder_.CreateICmpUGE(builder_.CreateSub(count, position), builder_.getInt64(16)),
                chunk, scalar);
            at->addIncoming(position, wide);
            builder_.SetInsertPoint(chunk);
            auto bytes = llvm::FixedVectorType::get(i8, 16);
            auto value = load(bytes, position);
            auto splat = [&](unsigned value) {
                return llvm::ConstantVector::getSplat(llvm::ElementCount::getFixed(16),
                                                      builder_.getInt8(value));
            };
            auto high = builder_.CreateICmpUGE(value, splat(0x80));
            builder_.CreateCondBr(builder_.CreateOrReduce(high), check, ascii_chunk);
            builder_.SetInsertPoint(ascii_chunk);
            position->addIncoming(builder_.CreateAdd(position, builder_.getInt64(16)), ascii_chunk);
            builder_.CreateBr(wide);
            builder_.SetInsertPoint(check);
            // Each chunk begins at a scalar boundary. Missing predecessors are ASCII.
            auto previous = [&](unsigned distance) {
                std::array<int, 16> mask;
                for (unsigned i = 0; i < 16; ++i) {
                    mask[i] = i < distance ? 16 : static_cast<int>(i - distance);
                }
                return builder_.CreateShuffleVector(value, llvm::Constant::getNullValue(bytes),
                                                    mask);
            };
            auto p1 = previous(1), p2 = previous(2), p3 = previous(3);
            auto continuation =
                builder_.CreateAnd(high, builder_.CreateICmpULT(value, splat(0xc0)));
            auto expected =
                builder_.CreateOr(builder_.CreateICmpUGE(p1, splat(0xc0)),
                                  builder_.CreateOr(builder_.CreateICmpUGE(p2, splat(0xe0)),
                                                    builder_.CreateICmpUGE(p3, splat(0xf0))));
            auto bad = builder_.CreateOr(
                builder_.CreateXor(continuation, expected),
                builder_.CreateOr(
                    builder_.CreateICmpUGT(value, splat(0xf4)),
                    builder_.CreateICmpEQ(builder_.CreateAnd(value, splat(0xfe)), splat(0xc0))));
            // Unicode Table 3-7: exclude overlong forms, surrogates, and > U+10FFFF.
            auto restricted = [&](unsigned lead, unsigned bound, bool below) {
                auto wrong = below ? builder_.CreateICmpULT(value, splat(bound))
                                   : builder_.CreateICmpUGE(value, splat(bound));
                return builder_.CreateAnd(builder_.CreateICmpEQ(p1, splat(lead)), wrong);
            };
            bad = builder_.CreateOr(
                bad, builder_.CreateOr(builder_.CreateOr(restricted(0xe0, 0xa0, true),
                                                         restricted(0xed, 0xa0, false)),
                                       builder_.CreateOr(restricted(0xf0, 0x90, true),
                                                         restricted(0xf4, 0x90, false))));
            builder_.CreateCondBr(builder_.CreateOrReduce(bad), invalid, next);
            builder_.SetInsertPoint(next);
            // Leave any incomplete final scalar for the next chunk (or scalar tail).
            // The chunk checks guarantee these three alternatives cannot overlap.
            auto length = builder_.CreateSelect(
                builder_.CreateICmpUGE(builder_.CreateExtractElement(value, uint64_t(15)),
                                       builder_.getInt8(0xc0)),
                builder_.getInt64(15),
                builder_.CreateSelect(
                    builder_.CreateICmpUGE(builder_.CreateExtractElement(value, uint64_t(14)),
                                           builder_.getInt8(0xe0)),
                    builder_.getInt64(14),
                    builder_.CreateSelect(
                        builder_.CreateICmpUGE(builder_.CreateExtractElement(value, uint64_t(13)),
                                               builder_.getInt8(0xf0)),
                        builder_.getInt64(13), builder_.getInt64(16))));
            position->addIncoming(builder_.CreateAdd(position, length), next);
            builder_.CreateBr(wide);
        } else {
            // Kernel and other no-SIMD profiles retain a scalar implementation.
            at->addIncoming(start, entry);
            builder_.CreateBr(scalar);
        }
        builder_.SetInsertPoint(scalar);
        builder_.CreateCondBr(builder_.CreateICmpULT(at, count), byte, valid);
        builder_.SetInsertPoint(byte);
        auto first = load(i8, at);
        builder_.CreateCondBr(builder_.CreateICmpULT(first, builder_.getInt8(0x80)), ascii,
                              non_ascii);
        builder_.SetInsertPoint(ascii);
        advance(at, 1);
        builder_.SetInsertPoint(non_ascii);
        auto lead = block("lead"), longer = block("longer");
        auto two = block("two"), three = block("three"), four = block("four");
        auto bad_lead = builder_.CreateOr(builder_.CreateICmpULT(first, builder_.getInt8(0xc2)),
                                          builder_.CreateICmpUGT(first, builder_.getInt8(0xf4)));
        builder_.CreateCondBr(bad_lead, invalid, lead);
        builder_.SetInsertPoint(lead);
        builder_.CreateCondBr(builder_.CreateICmpULT(first, builder_.getInt8(0xe0)), two, longer);
        builder_.SetInsertPoint(longer);
        builder_.CreateCondBr(builder_.CreateICmpULT(first, builder_.getInt8(0xf0)), three, four);
        for (auto [start, length] : {std::pair{two, 2u}, {three, 3u}, {four, 4u}}) {
            builder_.SetInsertPoint(start);
            auto check = block("sequence"), next = block("next.scalar");
            builder_.CreateCondBr(
                builder_.CreateICmpUGE(builder_.CreateSub(count, at), builder_.getInt64(length)),
                check, invalid);
            builder_.SetInsertPoint(check);
            auto lower =
                length == 3
                    ? builder_.CreateSelect(builder_.CreateICmpEQ(first, builder_.getInt8(0xe0)),
                                            builder_.getInt8(0xa0), builder_.getInt8(0x80))
                : length == 4
                    ? builder_.CreateSelect(builder_.CreateICmpEQ(first, builder_.getInt8(0xf0)),
                                            builder_.getInt8(0x90), builder_.getInt8(0x80))
                    : static_cast<llvm::Value*>(builder_.getInt8(0x80));
            auto upper =
                length == 3
                    ? builder_.CreateSelect(builder_.CreateICmpEQ(first, builder_.getInt8(0xed)),
                                            builder_.getInt8(0x9f), builder_.getInt8(0xbf))
                : length == 4
                    ? builder_.CreateSelect(builder_.CreateICmpEQ(first, builder_.getInt8(0xf4)),
                                            builder_.getInt8(0x8f), builder_.getInt8(0xbf))
                    : static_cast<llvm::Value*>(builder_.getInt8(0xbf));
            llvm::Value* good = builder_.getTrue();
            for (unsigned i = 1; i < length; ++i) {
                auto value = load(i8, builder_.CreateAdd(at, builder_.getInt64(i)));
                good = builder_.CreateAnd(
                    good,
                    builder_.CreateAnd(
                        builder_.CreateICmpUGE(value, i == 1 ? lower : builder_.getInt8(0x80)),
                        builder_.CreateICmpULE(value, i == 1 ? upper : builder_.getInt8(0xbf))));
            }
            builder_.CreateCondBr(good, next, invalid);
            builder_.SetInsertPoint(next);
            advance(at, length);
        }
        builder_.SetInsertPoint(valid);
        builder_.CreateRet(builder_.getTrue());
        builder_.SetInsertPoint(invalid);
        builder_.CreateRet(builder_.getFalse());
        return function;
    }
    llvm::Function* utf8_count_helper() {
        if (utf8_count_helper_) {
            return utf8_count_helper_;
        }
        llvm::IRBuilderBase::InsertPointGuard insertion(builder_);
        builder_.SetCurrentDebugLocation(llvm::DebugLoc());
        auto i8 = builder_.getInt8Ty();
        auto i64 = builder_.getInt64Ty();
        auto function = llvm::Function::Create(
            llvm::FunctionType::get(i64, {builder_.getPtrTy(), i64}, false),
            llvm::Function::InternalLinkage, "yugo_count_utf8_leads", module_);
        utf8_count_helper_ = function;
        function->setMemoryEffects(llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref));
        for (auto attribute :
             {llvm::Attribute::NoUnwind, llvm::Attribute::WillReturn, llvm::Attribute::NoSync,
              llvm::Attribute::NoFree, llvm::Attribute::NoInline}) {
            function->addFnAttr(attribute);
        }
        glue_location(function);
        auto block = [&](const char* name) {
            return llvm::BasicBlock::Create(context_, name, function);
        };
        auto base = function->getArg(0), count = function->getArg(1);
        auto entry = block("entry"), scalar = block("scalar"), byte = block("byte"),
             done = block("done");
        auto at = llvm::PHINode::Create(i64, 2, "at", scalar);
        auto total = llvm::PHINode::Create(i64, 2, "total", scalar);
        auto load = [&](llvm::Type* type, llvm::Value* index) {
            return builder_.CreateAlignedLoad(type, builder_.CreateGEP(i8, base, index),
                                              llvm::MaybeAlign(1));
        };
        builder_.SetInsertPoint(entry);
        // Preserve the existing wide ASCII scan: each skipped byte is one scalar.
        auto first = builder_.CreateCall(byte_helper(cfg::RawOp::FindNonAscii),
                                         {base, count, builder_.getInt64(0)});
        if (source_.target.simd) {
            auto wide = block("wide"), chunk = block("chunk");
            builder_.CreateBr(wide);
            builder_.SetInsertPoint(wide);
            auto position = builder_.CreatePHI(i64, 2, "position");
            auto accumulated = builder_.CreatePHI(i64, 2, "accumulated");
            position->addIncoming(first, entry);
            accumulated->addIncoming(first, entry);
            builder_.CreateCondBr(
                builder_.CreateICmpUGE(builder_.CreateSub(count, position), builder_.getInt64(32)),
                chunk, scalar);
            at->addIncoming(position, wide);
            total->addIncoming(accumulated, wide);
            builder_.SetInsertPoint(chunk);
            auto bytes = llvm::FixedVectorType::get(i8, 32);
            auto value = load(bytes, position);
            // Signed bytes > -65 are exactly the bytes outside 0x80..0xbf.
            auto bound = llvm::ConstantVector::getSplat(llvm::ElementCount::getFixed(32),
                                                        builder_.getInt8(0xbf));
            auto leads = builder_.CreateZExt(builder_.CreateICmpSGT(value, bound), bytes);
            // Pair the halves before reducing. This keeps LLVM from replacing a
            // boolean reduction with an expensive movemask/popcount on Arm64.
            std::array<int, 16> low_lanes, high_lanes;
            for (int lane = 0; lane < 16; ++lane) {
                low_lanes[lane] = lane;
                high_lanes[lane] = lane + 16;
            }
            auto low =
                builder_.CreateShuffleVector(leads, llvm::PoisonValue::get(bytes), low_lanes);
            auto high =
                builder_.CreateShuffleVector(leads, llvm::PoisonValue::get(bytes), high_lanes);
            // Each paired lane is <= 2, so the i8 reduction cannot overflow (sum <= 32).
            auto sum =
                builder_.CreateZExt(builder_.CreateAddReduce(builder_.CreateAdd(low, high)), i64);
            position->addIncoming(builder_.CreateAdd(position, builder_.getInt64(32)), chunk);
            accumulated->addIncoming(builder_.CreateAdd(accumulated, sum), chunk);
            builder_.CreateBr(wide);
        } else {
            at->addIncoming(first, entry);
            total->addIncoming(first, entry);
            builder_.CreateBr(scalar);
        }
        builder_.SetInsertPoint(scalar);
        builder_.CreateCondBr(builder_.CreateICmpULT(at, count), byte, done);
        builder_.SetInsertPoint(byte);
        auto lead = builder_.CreateICmpSGT(load(i8, at), builder_.getInt8(0xbf));
        at->addIncoming(builder_.CreateAdd(at, builder_.getInt64(1)), byte);
        total->addIncoming(builder_.CreateAdd(total, builder_.CreateZExt(lead, i64)), byte);
        auto repeat = builder_.CreateBr(scalar);
        // The SIMD tail is at most 31 bytes. Avoid a second vector loop and its
        // register saves/setup; no-SIMD targets also retain a plain scalar loop.
        auto vectorize = llvm::MDNode::get(
            context_, {llvm::MDString::get(context_, "llvm.loop.vectorize.enable"),
                       llvm::ConstantAsMetadata::get(builder_.getFalse())});
        auto unroll = llvm::MDNode::get(
            context_, {llvm::MDString::get(context_, "llvm.loop.unroll.disable")});
        auto loop = llvm::MDNode::getDistinct(context_, {nullptr, vectorize, unroll});
        loop->replaceOperandWith(0, loop);
        repeat->setMetadata(llvm::LLVMContext::MD_loop, loop);
        builder_.SetInsertPoint(done);
        builder_.CreateRet(total);
        return function;
    }
    void owner_operation(const mir::Instruction& in, mir::TypeId result_type) {
        using mir::Op;
        auto family = source_.types.enumeration(result_type).family;
        uint32_t success_tag = family == mir::EnumFamily::Optional ? 1 : 0;
        auto payload_type = source_.types.enumeration(result_type).variants[success_tag].payload;
        auto owner_type = source_.types.record(payload_type).fields[0].type;
        llvm::Value* handle = nullptr;
        llvm::Value* witness = nullptr;
        if (in.op == Op::AllocatorCreate) {
            std::vector<llvm::Value*> arguments;
            for (auto operand : in.operands) {
                arguments.push_back(value(operand));
            }
            handle = runtime("_yugo_rt_allocator_create", builder_.getPtrTy(), arguments);
        } else if (in.op == Op::ThreadSpawn) {
            auto callable = function_->locals[in.operands[0].value].type;
            auto input = function_->locals[in.operands[1].value].type;
            auto output = source_.types[owner_type].kind == mir::TypeKind::Guard
                              ? source_.types.guard(owner_type).element
                              : source_.types.owner(owner_type).element;
            auto input_layout = source_.types.layout(input, source_.target).value();
            auto output_layout = source_.types.layout(output, source_.target).value();
            llvm::Value* destroy = llvm::ConstantPointerNull::get(builder_.getPtrTy());
            if (source_.types.needs_drop(output)) {
                destroy = drop_function(output);
            }
            auto function = value(in.operands[0]);
            guard(builder_.CreateIsNull(function), in.span, YUGO_TRAP_NULL_POINTER,
                  "null thread function pointer");
            std::vector<llvm::Value*> arguments{function,
                                                locals_[in.operands[1].value],
                                                builder_.getInt64(input_layout.size),
                                                builder_.getInt64(input_layout.alignment),
                                                builder_.getInt64(output_layout.size),
                                                builder_.getInt64(output_layout.alignment),
                                                thread_invoker(callable),
                                                destroy};
            auto symbol = "_yugo_rt_thread_spawn";
            if (in.operands.size() == 3) {
                arguments.push_back(wide_count(value(in.operands[2])));
                symbol = "_yugo_rt_thread_spawn_with_stack";
            }
            handle = runtime(symbol, builder_.getPtrTy(), std::move(arguments));
        } else if (in.op == Op::OwnerAllocate) {
            auto owner = source_.types.owner(owner_type);
            auto allocator = builder_.CreateLoad(builder_.getPtrTy(), value(in.operands[1]));
            handle = owner_allocate(owner.kind, owner.element, allocator);
        } else {
            auto incoming = value(in.operands[0]);
            if (in.op == Op::OwnerUpgrade) {
                auto input_type = function_->locals[in.operands[0].value].type;
                incoming =
                    builder_.CreateLoad(type(source_.types.pointer(input_type).element), incoming);
            }
            auto input_handle = incoming;
            if (source_.types.dynamic_payload(owner_type)) {
                input_handle = builder_.CreateExtractValue(incoming, 0);
                witness = builder_.CreateExtractValue(incoming, 1);
            }
            if (in.op == Op::OwnerShare) {
                // Unique and Shared have identical headers with both counts initially 1.
                handle = input_handle;
            } else if (in.op == Op::OwnerUpgrade) {
                handle = runtime("_yugo_rt_weak_upgrade", builder_.getPtrTy(), {input_handle});
            } else {
                handle = runtime("_yugo_rt_shared_take_unique", builder_.getPtrTy(),
                                 {input_handle, owner_descriptor(owner_type, witness)});
            }
        }
        auto function = builder_.GetInsertBlock()->getParent();
        auto success = llvm::BasicBlock::Create(context_, "owner.success", function);
        auto failure = llvm::BasicBlock::Create(context_, "owner.failure", function);
        auto end = llvm::BasicBlock::Create(context_, "owner.end", function);
        auto destination = locals_[in.result.value];
        // Like Variant, write large results in place. Only the active payload is live.
        // Loading the whole input or result lets LLVM scalarize even a many-KiB array.
        if (!large(result_type)) {
            builder_.CreateStore(llvm::Constant::getNullValue(type(result_type)), destination);
        }
        auto payload = payload_address(result_type, destination);
        if (in.op == Op::OwnerShare) {
            builder_.CreateBr(success);
        } else {
            builder_.CreateCondBr(builder_.CreateIsNotNull(handle), success, failure);
        }
        builder_.SetInsertPoint(success);
        if (in.op == Op::OwnerAllocate) {
            auto owner = source_.types.owner(owner_type);
            bool counted = cfg::shared_family(owner.kind) || owner.kind == mir::OwnerKind::Unique;
            auto data =
                counted ? owner_payload(owner.element, handle) : payload_data(owner.kind, handle);
            store_local(data, in.operands[0], owner.element);
        }
        auto owned = witness ? dynamic_pair(handle, witness) : handle;
        store_case(result_type, destination, success_tag);
        builder_.CreateStore(owned, payload);
        builder_.CreateBr(end);
        builder_.SetInsertPoint(failure);
        store_case(result_type, destination, 1 - success_tag);
        if (family == mir::EnumFamily::Result) {
            auto input = in.operands[in.op == Op::ThreadSpawn ? 1 : 0];
            store_local(payload, input, function_->locals[input.value].type);
        }
        builder_.CreateBr(end);
        builder_.SetInsertPoint(end);
    }
    mir::TypeId storage_element(const mir::Instruction& in) {
        auto storage_type =
            source_.types.pointer(function_->locals[in.operands[0].value].type).element;
        return source_.types.owner(storage_type).element;
    }
    llvm::Value* storage_pop(const mir::Instruction& in, llvm::Value* storage,
                             llvm::Value* payload_address) {
        auto element_type = storage_element(in);
        auto element = type(element_type);
        auto function = builder_.GetInsertBlock()->getParent();
        auto entry = builder_.GetInsertBlock();
        auto take = llvm::BasicBlock::Create(context_, "storage.take", function);
        auto done = llvm::BasicBlock::Create(context_, "storage.taken", function);
        auto count = storage_word(storage, YUGO_STORAGE_COUNT_OFFSET);
        auto empty = builder_.CreateICmpEQ(count, builder_.getInt64(0));
        builder_.CreateCondBr(empty, done, take);
        builder_.SetInsertPoint(take);
        auto begin = control_field(builder_.getInt64Ty(), storage, YUGO_STORAGE_BEGIN_OFFSET);
        auto remaining = builder_.CreateNUWSub(count, builder_.getInt64(1));
        auto front = in.op == mir::Op::StoragePopFront;
        auto index = front ? begin : builder_.CreateNUWAdd(begin, remaining);
        auto slot =
            builder_.CreateInBoundsGEP(element, storage_data(storage_element(in), storage), index);
        if (large(element_type)) {
            copy_value(payload_address, slot, element_type);
        } else {
            builder_.CreateStore(builder_.CreateLoad(element, slot), payload_address);
        }
        auto emptied = builder_.CreateICmpEQ(remaining, builder_.getInt64(0));
        auto next_begin = front ? builder_.CreateNUWAdd(begin, builder_.getInt64(1)) : begin;
        control_store(storage, YUGO_STORAGE_COUNT_OFFSET, remaining);
        control_store(storage, YUGO_STORAGE_BEGIN_OFFSET,
                      builder_.CreateSelect(emptied, builder_.getInt64(0), next_begin));
        builder_.CreateBr(done);
        builder_.SetInsertPoint(done);
        auto moved = builder_.CreatePHI(builder_.getInt1Ty(), 2);
        moved->addIncoming(builder_.getFalse(), entry);
        moved->addIncoming(builder_.getTrue(), take);
        return moved;
    }
    llvm::Value* storage_append(const mir::Instruction& in, llvm::Value* storage) {
        auto element = type(storage_element(in));
        auto function = builder_.GetInsertBlock()->getParent();
        auto fast = llvm::BasicBlock::Create(context_, "storage.append", function);
        auto slow = llvm::BasicBlock::Create(context_, "storage.grow", function);
        auto done = llvm::BasicBlock::Create(context_, "storage.appended", function);
        auto count = storage_word(storage, YUGO_STORAGE_COUNT_OFFSET);
        auto begin = control_field(builder_.getInt64Ty(), storage, YUGO_STORAGE_BEGIN_OFFSET);
        auto end = builder_.CreateNUWAdd(begin, count);
        auto fits =
            builder_.CreateICmpULT(end, storage_word(storage, YUGO_STORAGE_CAPACITY_OFFSET));
        builder_.CreateCondBr(fits, fast, slow,
                              llvm::MDBuilder(context_).createLikelyBranchWeights());
        builder_.SetInsertPoint(fast);
        auto slot =
            builder_.CreateInBoundsGEP(element, storage_data(storage_element(in), storage), end);
        store_local(slot, in.operands[1], storage_element(in));
        control_store(storage, YUGO_STORAGE_COUNT_OFFSET,
                      builder_.CreateNUWAdd(count, builder_.getInt64(1)));
        builder_.CreateBr(done);
        builder_.SetInsertPoint(slow);
        llvm::Value* appended;
        bool separate_fill = large(storage_element(in));
        if (separate_fill) {
            // Keep the input address private even on the compaction path. Otherwise
            // the external call forces a stack copy even for a constant initializer.
            // Success here implies compaction to begin == 0. No user code can run
            // between extending the storage and initializing its last slot.
            auto result =
                runtime("_yugo_rt_storage_extend_uninit", builder_.getInt8Ty(),
                        {storage, builder_.getInt64(1), owner_type_global(storage_element(in))});
            appended = builder_.CreateICmpNE(result, builder_.getInt8(0));
            auto fill = llvm::BasicBlock::Create(context_, "storage.fill", function);
            builder_.CreateCondBr(appended, fill, done);
            builder_.SetInsertPoint(fill);
            auto target = builder_.CreateInBoundsGEP(
                element, storage_data(storage_element(in), storage), count);
            store_local(target, in.operands[1], storage_element(in));
        } else {
            auto result = runtime(
                "_yugo_rt_storage_append", builder_.getInt8Ty(),
                {storage, locals_[in.operands[1].value], owner_type_global(storage_element(in))});
            appended = builder_.CreateICmpNE(result, builder_.getInt8(0));
        }
        auto slow_end = builder_.GetInsertBlock();
        builder_.CreateBr(done);
        builder_.SetInsertPoint(done);
        auto moved = builder_.CreatePHI(builder_.getInt1Ty(), separate_fill ? 3 : 2);
        moved->addIncoming(builder_.getTrue(), fast);
        moved->addIncoming(appended, slow_end);
        if (separate_fill) {
            moved->addIncoming(builder_.getFalse(), slow);
        }
        return moved;
    }
    llvm::Value* storage_truncate(const mir::Instruction& in, llvm::Value* storage) {
        auto keep = wide_count(value(in.operands[1]));
        if (source_.types.needs_drop(storage_element(in))) {
            auto result = runtime("_yugo_rt_storage_truncate", builder_.getInt8Ty(),
                                  {storage, keep, owner_type_global(storage_element(in))});
            return builder_.CreateICmpNE(result, builder_.getInt8(0));
        }
        auto valid = builder_.CreateICmpSGE(keep, builder_.getInt64(0));
        auto count = storage_word(storage, YUGO_STORAGE_COUNT_OFFSET);
        auto shorter = builder_.CreateAnd(valid, builder_.CreateICmpULT(keep, count));
        auto remaining = builder_.CreateSelect(shorter, keep, count);
        auto begin = control_field(builder_.getInt64Ty(), storage, YUGO_STORAGE_BEGIN_OFFSET);
        control_store(storage, YUGO_STORAGE_COUNT_OFFSET, remaining);
        control_store(storage, YUGO_STORAGE_BEGIN_OFFSET,
                      builder_.CreateSelect(builder_.CreateICmpEQ(remaining, builder_.getInt64(0)),
                                            builder_.getInt64(0), begin));
        return valid;
    }
    llvm::Value* storage_append_bytes(const mir::Instruction& in, llvm::Value* storage) {
        auto bytes = value(in.operands[1]);
        auto source = builder_.CreateExtractValue(bytes, 0);
        auto length = wide_count(builder_.CreateExtractValue(bytes, 1));
        auto function = builder_.GetInsertBlock()->getParent();
        auto fast = llvm::BasicBlock::Create(context_, "storage.copy", function);
        auto slow = llvm::BasicBlock::Create(context_, "storage.compact", function);
        auto done = llvm::BasicBlock::Create(context_, "storage.copied", function);
        auto count = storage_word(storage, YUGO_STORAGE_COUNT_OFFSET);
        auto begin = control_field(builder_.getInt64Ty(), storage, YUGO_STORAGE_BEGIN_OFFSET);
        auto end = builder_.CreateNUWAdd(begin, count);
        auto room = builder_.CreateNUWSub(storage_word(storage, YUGO_STORAGE_CAPACITY_OFFSET), end);
        builder_.CreateCondBr(builder_.CreateICmpULE(length, room), fast, slow,
                              llvm::MDBuilder(context_).createLikelyBranchWeights());
        builder_.SetInsertPoint(fast);
        auto target = builder_.CreateInBoundsGEP(builder_.getInt8Ty(),
                                                 storage_data(storage_element(in), storage), end);
        builder_.CreateMemCpy(target, llvm::Align(1), source, llvm::Align(1), length);
        control_store(storage, YUGO_STORAGE_COUNT_OFFSET, builder_.CreateNUWAdd(count, length));
        builder_.CreateBr(done);
        builder_.SetInsertPoint(slow);
        auto result = runtime("_yugo_rt_storage_append_bytes", builder_.getInt8Ty(),
                              {storage, source, length});
        auto appended = builder_.CreateICmpNE(result, builder_.getInt8(0));
        auto slow_end = builder_.GetInsertBlock();
        builder_.CreateBr(done);
        builder_.SetInsertPoint(done);
        auto moved = builder_.CreatePHI(builder_.getInt1Ty(), 2);
        moved->addIncoming(builder_.getTrue(), fast);
        moved->addIncoming(appended, slow_end);
        return moved;
    }
    llvm::Value* storage_extend_uninit(const mir::Instruction& in, llvm::Value* storage) {
        auto extra = wide_count(value(in.operands[1]));
        auto function = builder_.GetInsertBlock()->getParent();
        auto fast = llvm::BasicBlock::Create(context_, "storage.extend", function);
        auto slow = llvm::BasicBlock::Create(context_, "storage.extend.compact", function);
        auto done = llvm::BasicBlock::Create(context_, "storage.extended", function);
        auto count = storage_word(storage, YUGO_STORAGE_COUNT_OFFSET);
        auto begin = control_field(builder_.getInt64Ty(), storage, YUGO_STORAGE_BEGIN_OFFSET);
        auto end = builder_.CreateNUWAdd(begin, count);
        auto room = builder_.CreateNUWSub(storage_word(storage, YUGO_STORAGE_CAPACITY_OFFSET), end);
        builder_.CreateCondBr(builder_.CreateICmpULE(extra, room), fast, slow,
                              llvm::MDBuilder(context_).createLikelyBranchWeights());
        builder_.SetInsertPoint(fast);
        control_store(storage, YUGO_STORAGE_COUNT_OFFSET, builder_.CreateNUWAdd(count, extra));
        builder_.CreateBr(done);
        builder_.SetInsertPoint(slow);
        auto result = runtime("_yugo_rt_storage_extend_uninit", builder_.getInt8Ty(),
                              {storage, extra, owner_type_global(storage_element(in))});
        auto extended = builder_.CreateICmpNE(result, builder_.getInt8(0));
        auto slow_end = builder_.GetInsertBlock();
        builder_.CreateBr(done);
        builder_.SetInsertPoint(done);
        auto grown = builder_.CreatePHI(builder_.getInt1Ty(), 2);
        grown->addIncoming(builder_.getTrue(), fast);
        grown->addIncoming(extended, slow_end);
        return grown;
    }
    // A null return means a large result was built directly in the result local.
    llvm::Value* storage_operation(const mir::Instruction& in, mir::TypeId result_type) {
        using mir::Op;
        auto ptr = builder_.getPtrTy();
        llvm::Value* storage = nullptr;
        if (in.op != Op::StorageAllocate && in.op != Op::StorageAllocateZeroed) {
            storage = builder_.CreateLoad(ptr, value(in.operands[0]));
        }
        if (in.op == Op::StorageCount || in.op == Op::StorageCapacity) {
            return native_count(storage_word(storage, in.op == Op::StorageCount
                                                          ? YUGO_STORAGE_COUNT_OFFSET
                                                          : YUGO_STORAGE_CAPACITY_OFFSET));
        }
        if (in.op == Op::StorageAllocator) {
            return runtime("_yugo_rt_storage_allocator", ptr, {storage});
        }
        if (in.op == Op::StorageSpan) {
            auto element = type(source_.types.span(result_type).element);
            auto begin = control_field(builder_.getInt64Ty(), storage, YUGO_STORAGE_BEGIN_OFFSET);
            auto data = builder_.CreateInBoundsGEP(
                element, storage_data(storage_element(in), storage), begin);
            llvm::Value* descriptor = llvm::UndefValue::get(type(result_type));
            descriptor = builder_.CreateInsertValue(descriptor, data, 0);
            return builder_.CreateInsertValue(
                descriptor, native_count(storage_word(storage, YUGO_STORAGE_COUNT_OFFSET)), 1);
        }
        if (in.op == Op::StorageMove) {
            auto target = builder_.CreateLoad(ptr, value(in.operands[1]));
            auto result = runtime("_yugo_rt_storage_move_all", builder_.getInt8Ty(),
                                  {storage, target, owner_type_global(storage_element(in))});
            return builder_.CreateICmpNE(result, builder_.getInt8(0));
        }
        if (in.op == Op::StorageTruncate) {
            return storage_truncate(in, storage);
        }
        if (in.op == Op::StorageAppendBytes) {
            return storage_append_bytes(in, storage);
        }
        if (in.op == Op::StorageExtendUninit) {
            return storage_extend_uninit(in, storage);
        }
        auto destination = locals_[in.result.value];
        bool in_storage = large(result_type);
        if (!in_storage) {
            builder_.CreateStore(llvm::Constant::getNullValue(type(result_type)), destination);
        }
        auto payload = payload_address(result_type, destination);
        llvm::Value* success = nullptr;
        if (in.op == Op::StorageAllocate || in.op == Op::StorageAllocateZeroed) {
            auto payload_type = source_.types.enumeration(result_type).variants[1].payload;
            auto storage_type = source_.types.record(payload_type).fields[0].type;
            auto element = source_.types.owner(storage_type).element;
            auto allocator = builder_.CreateLoad(ptr, value(in.operands[1]));
            auto handle = runtime(
                in.op == Op::StorageAllocateZeroed ? "_yugo_rt_storage_allocate_zeroed"
                                                   : "_yugo_rt_storage_allocate",
                ptr, {allocator, wide_count(value(in.operands[0])), owner_type_global(element)});
            success = builder_.CreateIsNotNull(handle);
            builder_.CreateStore(handle, payload);
        } else if (in.op == Op::StoragePop || in.op == Op::StoragePopFront) {
            success = storage_pop(in, storage, payload);
        } else {
            success = storage_append(in, storage);
            if (in_storage) {
                // Only Err owns the input. Keep large payloads in memory, and avoid
                // copying them on success; inactive bytes are undefined like Variant.
                auto function = builder_.GetInsertBlock()->getParent();
                auto failure = llvm::BasicBlock::Create(context_, "storage.failure", function);
                auto end = llvm::BasicBlock::Create(context_, "storage.end", function);
                builder_.CreateCondBr(success, end, failure);
                builder_.SetInsertPoint(failure);
                store_local(payload, in.operands[1], storage_element(in));
                builder_.CreateBr(end);
                builder_.SetInsertPoint(end);
            } else {
                // The inactive Ok payload has unit type and owns none of these bytes.
                builder_.CreateStore(value(in.operands[1]), payload);
            }
        }
        auto success_tag = in.op == Op::StorageAppend ? 0 : 1;
        store_case(result_type, destination,
                   builder_.CreateSelect(success, builder_.getInt32(success_tag),
                                         builder_.getInt32(1 - success_tag)));
        return in_storage ? nullptr : builder_.CreateLoad(type(result_type), destination);
    }
    static llvm::AtomicOrdering atomic_ordering(uint64_t code) {
        switch (code) {
        case 0:
            return llvm::AtomicOrdering::Monotonic;
        case 2:
            return llvm::AtomicOrdering::Acquire;
        case 3:
            return llvm::AtomicOrdering::Release;
        case 4:
            return llvm::AtomicOrdering::AcquireRelease;
        default:
            return llvm::AtomicOrdering::SequentiallyConsistent;
        }
    }
    void with_code(const mir::Instruction& in, size_t operand, std::span<const uint64_t> codes,
                   const char* message, const std::function<void(uint64_t)>& emit) {
        auto function = builder_.GetInsertBlock()->getParent();
        if (auto constant = constants_[in.operands[operand].value]) {
            if (std::find(codes.begin(), codes.end(), *constant) != codes.end()) {
                emit(*constant);
                return;
            }
            trap(in.span, YUGO_TRAP_ARGUMENT, message);
            builder_.SetInsertPoint(llvm::BasicBlock::Create(context_, "code.dead", function));
            return;
        }
        auto invalid = llvm::BasicBlock::Create(context_, "code.invalid", function);
        auto end = llvm::BasicBlock::Create(context_, "code.end", function);
        auto selection = builder_.CreateSwitch(value(in.operands[operand]), invalid);
        for (auto code : codes) {
            auto block = llvm::BasicBlock::Create(context_, "code.case", function);
            selection->addCase(builder_.getInt32(static_cast<uint32_t>(code)), block);
            builder_.SetInsertPoint(block);
            emit(code);
            builder_.CreateBr(end);
        }
        builder_.SetInsertPoint(invalid);
        trap(in.span, YUGO_TRAP_ARGUMENT, message);
        builder_.SetInsertPoint(end);
    }
    // Use a plain base-register address: writeback forms lack the instruction syndrome
    // a hypervisor needs to emulate MMIO. The memory clobber orders local accesses;
    // other observers still require barriers.
    template <class Operand>
    llvm::Value* volatile_access(const mir::Instruction& in, mir::TypeId element,
                                 const Operand& operand) {
        auto value_type = type(element);
        auto size = layouts_.layout(element).value().size;
        bool load = in.raw == cfg::RawOp::VolatileLoad;
        if (source_.target.architecture != Architecture::Arm64) {
            if (load) {
                auto result = builder_.CreateAlignedLoad(value_type, operand(0), llvm::Align(size));
                result->setVolatile(true);
                return result;
            }
            builder_.CreateAlignedStore(operand(1), operand(0), llvm::Align(size))
                ->setVolatile(true);
            return nullptr;
        }
        auto word = size == 8 ? builder_.getInt64Ty() : builder_.getInt32Ty();
        const char* suffix = size == 1 ? "b" : size == 2 ? "h" : "";
        auto reg = std::string(size == 8 ? "$0" : "${0:w}");
        auto text = std::string(load ? "ldr" : "str") + suffix + " " + reg + ", [$1]";
        if (load) {
            auto assembly =
                llvm::InlineAsm::get(llvm::FunctionType::get(word, {builder_.getPtrTy()}, false),
                                     text, "=r,r,~{memory}", true);
            llvm::Value* result = builder_.CreateCall(assembly, {operand(0)});
            if (value_type->isPointerTy()) {
                return builder_.CreateIntToPtr(result, value_type);
            }
            return value_type == word ? result : builder_.CreateTrunc(result, value_type);
        }
        llvm::Value* stored = operand(1);
        if (stored->getType()->isPointerTy()) {
            stored = builder_.CreatePtrToInt(stored, word);
        } else if (stored->getType() != word && !stored->getType()->isIntegerTy(8) &&
                   !stored->getType()->isIntegerTy(16)) {
            stored = builder_.CreateZExt(stored, word);
        }
        // `strb`/`strh` store the low bits: a narrow operand needs no extension first.
        auto assembly = llvm::InlineAsm::get(
            llvm::FunctionType::get(builder_.getVoidTy(), {stored->getType(), builder_.getPtrTy()},
                                    false),
            text, "r,r,~{memory}", true);
        builder_.CreateCall(assembly, {stored, operand(0)});
        return nullptr;
    }
    llvm::Value* with_ordering(const mir::Instruction& in, size_t operand, bool failure,
                               const std::function<llvm::Value*(llvm::AtomicOrdering)>& emit) {
        auto function = builder_.GetInsertBlock()->getParent();
        if (auto constant = constants_[in.operands[operand].value]) {
            if (cfg::atomic_ordering_allowed(in.raw, failure, *constant)) {
                return emit(atomic_ordering(*constant));
            }
            trap(in.span, YUGO_TRAP_ATOMIC_ORDERING, "invalid atomic memory ordering");
            builder_.SetInsertPoint(llvm::BasicBlock::Create(context_, "atomic.dead", function));
        }
        auto invalid = llvm::BasicBlock::Create(context_, "atomic.invalid", function);
        auto end = llvm::BasicBlock::Create(context_, "atomic.end", function);
        auto selection = builder_.CreateSwitch(value(in.operands[operand]), invalid);
        std::vector<std::pair<llvm::BasicBlock*, llvm::Value*>> incoming;
        for (uint64_t code : {0, 2, 3, 4, 5}) {
            if (!cfg::atomic_ordering_allowed(in.raw, failure, code)) {
                continue;
            }
            auto block = llvm::BasicBlock::Create(context_, "atomic.order", function);
            selection->addCase(builder_.getInt32(static_cast<uint32_t>(code)), block);
            builder_.SetInsertPoint(block);
            auto result = emit(atomic_ordering(code));
            incoming.push_back({builder_.GetInsertBlock(), result});
            builder_.CreateBr(end);
        }
        builder_.SetInsertPoint(invalid);
        trap(in.span, YUGO_TRAP_ATOMIC_ORDERING, "invalid atomic memory ordering");
        builder_.SetInsertPoint(end);
        if (!incoming.front().second) {
            return nullptr;
        }
        auto phi = builder_.CreatePHI(incoming.front().second->getType(),
                                      static_cast<unsigned>(incoming.size()));
        for (auto [block, result] : incoming) {
            phi->addIncoming(result, block);
        }
        return phi;
    }
    // Loading wide aggregates as LLVM values lets SROA expand them into thousands of
    // scalar transfers. Bulk moves must also tolerate unaligned, overlapping pointers.
    bool raw_in_storage(const mir::Instruction& in) {
        using enum cfg::RawOp;
        mir::TypeId element{in.element_type.value};
        bool read = in.raw == ReadCopy || in.raw == Take || in.raw == AnchoredTake ||
                    in.raw == ReadUnaligned;
        bool write = in.raw == Initialize || in.raw == WriteUnaligned;
        if ((!read && !write) || !source_.target.has_runtime() || !large(element)) {
            return false;
        }
        auto layout = *layouts_.layout(element);
        auto alignment = llvm::Align(layout.alignment);
        auto pointer = value(in.operands[0]);
        if (read) {
            auto source_alignment = in.raw == ReadUnaligned ? llvm::Align(1) : alignment;
            builder_.CreateMemMove(locals_[in.result.value], alignment, pointer, source_alignment,
                                   layout.size);
            if (in.raw == ReadCopy && source_.types.needs_drop(element)) {
                builder_.CreateCall(lifetime_function(element, true), {pointer});
            }
        } else {
            auto destination_alignment = in.raw == WriteUnaligned ? llvm::Align(1) : alignment;
            builder_.CreateMemMove(pointer, destination_alignment, locals_[in.operands[1].value],
                                   alignment, layout.size);
        }
        return true;
    }
    llvm::Value* atomic_instruction(const mir::Instruction& in, mir::TypeId result_type) {
        using enum cfg::RawOp;
        mir::TypeId element{in.element_type.value};
        bool boolean = element == mir::builtin(mir::Builtin::Bool);
        auto storage = boolean ? builder_.getInt8Ty() : type(element);
        auto alignment = llvm::Align(
            padded_atomic(element) ? 8u : source_.types.layout(element, source_.target)->alignment);
        auto cell = value(in.operands[0]);
        auto widen = [&](llvm::Value* incoming) {
            return boolean ? builder_.CreateZExt(incoming, storage) : incoming;
        };
        auto narrow = [&](llvm::Value* stored) {
            return boolean ? builder_.CreateICmpNE(stored, builder_.getInt8(0)) : stored;
        };
        if (in.raw == AtomicLoad || in.raw == AtomicLoadAt) {
            return narrow(with_ordering(in, 1, false, [&](llvm::AtomicOrdering ordering) {
                auto load = builder_.CreateAlignedLoad(storage, cell, alignment);
                load->setAtomic(ordering);
                load->setVolatile(in.raw == AtomicLoadAt);
                return load;
            }));
        }
        auto incoming = widen(value(in.operands[1]));
        if (in.raw == AtomicStore || in.raw == AtomicStoreAt) {
            with_ordering(in, 2, false, [&](llvm::AtomicOrdering ordering) -> llvm::Value* {
                auto store = builder_.CreateAlignedStore(incoming, cell, alignment);
                store->setAtomic(ordering);
                store->setVolatile(in.raw == AtomicStoreAt);
                return nullptr;
            });
            return nullptr;
        }
        if (in.raw == AtomicCompareExchange || in.raw == AtomicCompareExchangeWeak) {
            auto desired = widen(value(in.operands[2]));
            auto pair = with_ordering(in, 3, false, [&](llvm::AtomicOrdering success) {
                return with_ordering(in, 4, true, [&](llvm::AtomicOrdering failure) {
                    auto exchange = builder_.CreateAtomicCmpXchg(cell, incoming, desired, alignment,
                                                                 success, failure);
                    exchange->setWeak(in.raw == AtomicCompareExchangeWeak);
                    return exchange;
                });
            });
            llvm::Value* result = llvm::UndefValue::get(type(result_type));
            result =
                builder_.CreateInsertValue(result, narrow(builder_.CreateExtractValue(pair, 0)),
                                           field_element(result_type, 0));
            return builder_.CreateInsertValue(result, builder_.CreateExtractValue(pair, 1),
                                              field_element(result_type, 1));
        }
        auto operation = llvm::AtomicRMWInst::Xchg;
        bool is_signed = source_.types.integer(element) && source_.types.numeric(element).is_signed;
        switch (in.raw) {
        case AtomicFetchAdd:
            operation = llvm::AtomicRMWInst::Add;
            break;
        case AtomicFetchSubtract:
            operation = llvm::AtomicRMWInst::Sub;
            break;
        case AtomicFetchAnd:
            operation = llvm::AtomicRMWInst::And;
            break;
        case AtomicFetchOr:
            operation = llvm::AtomicRMWInst::Or;
            break;
        case AtomicFetchXor:
            operation = llvm::AtomicRMWInst::Xor;
            break;
        case AtomicFetchMax:
            operation = is_signed ? llvm::AtomicRMWInst::Max : llvm::AtomicRMWInst::UMax;
            break;
        case AtomicFetchMin:
            operation = is_signed ? llvm::AtomicRMWInst::Min : llvm::AtomicRMWInst::UMin;
            break;
        default:
            break;
        }
        return narrow(with_ordering(in, 2, false, [&](llvm::AtomicOrdering ordering) {
            return builder_.CreateAtomicRMW(operation, cell, incoming, alignment, ordering);
        }));
    }
    // Wasm lacks single-rounding FMA and ties-away rounding. Use private symbols
    // so an explicit env.fma or env.round import remains a separate function.
    llvm::Value* wasm_math(llvm::StringRef symbol, llvm::ArrayRef<llvm::Value*> arguments) {
        auto scalar = arguments.front()->getType();
        llvm::SmallVector<llvm::Type*, 3> parameters(arguments.size(), scalar);
        auto signature = llvm::FunctionType::get(scalar, parameters, false);
        auto callee = module_.getOrInsertFunction(symbol, signature);
        auto call = builder_.CreateCall(callee, arguments);
        call->setMemoryEffects(llvm::MemoryEffects::none());
        call->addFnAttr(llvm::Attribute::NoUnwind);
        call->addFnAttr(llvm::Attribute::WillReturn);
        return call;
    }
    // Raw operations deliberately do not touch lexical live flags for pointees.
    // Consumed value operands are handled by the shared ownership contract below.
    llvm::Value* raw_instruction(const mir::Instruction& in, mir::TypeId result_type) {
        using enum cfg::RawOp;
        mir::TypeId element{in.element_type.value};
        auto operand = [&](size_t index) { return value(in.operands[index]); };
        auto layout =
            element ? source_.types.layout(element, source_.target) : std::optional<mir::Layout>{};
        switch (in.raw) {
        case CollectionRandomWord:
            return runtime("_yugo_rt_collection_random_word", builder_.getInt64Ty(), {});
        case ContextSlot:
        case ContextClaimed: {
            auto slot = wide_count(operand(0));
            guard(builder_.CreateICmpUGE(slot, builder_.getInt64(4)), in.span, YUGO_TRAP_RUNTIME,
                  "context slot out of range");
            auto installed = context_installed();
            auto bit = builder_.CreateTrunc(builder_.CreateShl(builder_.getInt64(1), slot),
                                            builder_.getInt8Ty());
            auto mask = builder_.CreateAlignedLoad(builder_.getInt8Ty(), installed, llvm::Align(1));
            mask->setAtomic(llvm::AtomicOrdering::Monotonic);
            auto claimed =
                builder_.CreateICmpNE(builder_.CreateAnd(mask, bit), builder_.getInt8(0));
            if (in.raw == ContextClaimed) {
                return claimed;
            }
            if (layout->size > 32 || layout->alignment > 16) {
                guard(builder_.getTrue(), in.span, YUGO_TRAP_RUNTIME,
                      "context slot type exceeds 32 bytes");
            }
            // Each thread claims the bit before writing its own slot. A nonempty local slot
            // therefore always has a claim, even with a relaxed shared mask.
            auto function = builder_.GetInsertBlock()->getParent();
            auto mark = llvm::BasicBlock::Create(context_, "context.claim", function);
            auto thread = llvm::BasicBlock::Create(context_, "context.thread", function);
            builder_.CreateCondBr(claimed, thread, mark);
            builder_.SetInsertPoint(mark);
            builder_.CreateAtomicRMW(llvm::AtomicRMWInst::Or, installed, bit, llvm::Align(1),
                                     llvm::AtomicOrdering::Monotonic);
            builder_.CreateBr(thread);
            builder_.SetInsertPoint(thread);
            auto block = runtime("_yugo_rt_context", builder_.getPtrTy(), {});
            return builder_.CreateGEP(builder_.getInt8Ty(), block,
                                      builder_.CreateMul(slot, builder_.getInt64(32)));
        }
        case ConsoleWrite:
            runtime("_yugo_rt_console_write", builder_.getVoidTy(),
                    {wide_count(operand(0)), operand(1), wide_count(operand(2))});
            return nullptr;
        case ManualCopy: {
            auto pointer = operand(0);
            auto result = builder_.CreateLoad(type(element), pointer);
            if (source_.types.needs_drop(element)) {
                builder_.CreateCall(lifetime_function(element, true), {pointer});
            }
            return result;
        }
        case AllocatorBorrow:
            return builder_.CreateLoad(builder_.getPtrTy(), operand(0));
        case AllocatorAllocate:
            return runtime("_yugo_rt_allocator_raw_allocate", builder_.getPtrTy(),
                           {operand(0), wide_count(operand(1)), wide_count(operand(2))});
        case AllocatorDeallocate:
            runtime("_yugo_rt_allocator_raw_deallocate", builder_.getVoidTy(),
                    {operand(0), operand(1), wide_count(operand(2)), wide_count(operand(3))});
            return nullptr;
        case Ref:
        case MutRef:
        case AnchoredRef:
        case AnchoredMutRef:
        case AnchoredLocal:
            // A reference is never null (raw.ref's contract): optional references keep their
            // empty case in that word (cfg::LayoutQuery::niche).
            guard(builder_.CreateIsNull(operand(0)), in.span, YUGO_TRAP_NULL_POINTER,
                  "null reference");
            return operand(0);
        case LocalShare:
            // The payload stays where it is; only its destruction is given up.
            return operand(0);
        case Anchor:
            // Only the borrow of the anchor is new; the value is unchanged.
            return operand(0);
        case ReadSpan:
        case WriteSpan:
        case AnchoredReadSpan:
        case AnchoredWriteSpan: {
            auto result =
                builder_.CreateInsertValue(llvm::UndefValue::get(type(result_type)), operand(0), 0);
            return builder_.CreateInsertValue(result, operand(cfg::raw_anchored(in.raw) ? 2 : 1),
                                              1);
        }
        case OffsetOf:
            return word_constant(layouts_.field_offsets(element).at(in.variant));
        case Size:
        case Stride:
            return word_constant(layout->size);
        case Alignment:
            return word_constant(layout->alignment);
        case Cast:
        case CastConst:
        case Erase:
        case FromVoid:
        case AsConst:
        case UninitPointer:
        case ManualPointer:
        case AssumeInit:
        case Manual:
        case ManualTake:
            return operand(0);
        case Offset:
        case OffsetConst:
            // Typed offsets stay within one allocation or one past it. Null plus
            // zero is permitted and still traps on dereference. This lets LLVM
            // test the base once instead of testing each derived loop address.
            // Keep absolute device addresses and explicit address arithmetic
            // outside this contract.
            if (source_.target.has_runtime()) {
                return builder_.CreateInBoundsGEP(type(element), operand(0), operand(1));
            }
            return builder_.CreateGEP(type(element), operand(0), operand(1));
        case Uninit:
            return llvm::UndefValue::get(type(result_type));
        case Zeroed: {
            builder_.CreateMemSet(locals_[in.result.value], builder_.getInt8(0), layout->size,
                                  llvm::MaybeAlign(layout->alignment));
            return builder_.CreateLoad(type(result_type), locals_[in.result.value]);
        }
        case ReadCopy:
        case Take:
        case AnchoredTake:
        case ReadUnaligned: {
            auto pointer = operand(0);
            auto result = builder_.CreateLoad(type(element), pointer);
            result->setAlignment(llvm::Align(in.raw == ReadUnaligned ? 1 : layout->alignment));
            if (in.raw == ReadCopy && source_.types.needs_drop(element)) {
                builder_.CreateCall(lifetime_function(element, true), {pointer});
            }
            return result;
        }
        case Initialize:
        case Replace:
        case WriteUnaligned: {
            auto pointer = operand(0), incoming = operand(1);
            if (in.raw == Replace && source_.types.needs_drop(element)) {
                builder_.CreateCall(lifetime_function(element, false), {pointer});
            }
            auto store = builder_.CreateStore(incoming, pointer);
            store->setAlignment(llvm::Align(in.raw == WriteUnaligned ? 1 : layout->alignment));
            return nullptr;
        }
        case Destroy:
        case ManualDestroy:
            if (source_.types.needs_drop(element)) {
                auto pointer = in.raw == Destroy ? operand(0) : locals_[in.operands[0].value];
                builder_.CreateCall(lifetime_function(element, false), {pointer});
            }
            return nullptr;
        case SystemAllocate:
            return runtime("_yugo_rt_raw_allocate", builder_.getPtrTy(),
                           {wide_count(operand(0)), wide_count(operand(1))});
        case SystemDeallocate:
            runtime("_yugo_rt_raw_deallocate", builder_.getVoidTy(),
                    {operand(0), wide_count(operand(1)), wide_count(operand(2))});
            return nullptr;
        case FillBytes:
            builder_.CreateMemSet(operand(0), operand(1), operand(2), llvm::MaybeAlign(1));
            return nullptr;
        case CopyBytes:
            builder_.CreateMemCpy(operand(0), llvm::MaybeAlign(1), operand(1), llvm::MaybeAlign(1),
                                  operand(2));
            return nullptr;
        case MoveBytes:
            builder_.CreateMemMove(operand(0), llvm::MaybeAlign(1), operand(1), llvm::MaybeAlign(1),
                                   operand(2));
            return nullptr;
        case SliceRead: {
            auto view = operand(0), start = operand(1), count = operand(2);
            auto length = builder_.CreateExtractValue(view, 1);
            // Range syntax supplies count as (upper - start) modulo the index width.
            // Recovering the end exposes the caller's upper bound after inlining.
            // Test unsigned wrap as well so direct (start, count) calls stay checked.
            auto end = builder_.CreateAdd(start, count);
            guard(builder_.CreateOr(builder_.CreateICmpULT(end, start),
                                    builder_.CreateICmpUGT(end, length)),
                  in.span, YUGO_TRAP_BOUNDS, "span slice out of bounds");
            auto pointer =
                builder_.CreateGEP(type(element), builder_.CreateExtractValue(view, 0), start);
            auto result = builder_.CreateInsertValue(view, pointer, 0);
            return builder_.CreateInsertValue(result, count, 1);
        }
        case BytesEqual:
        case CompareBytes: {
            auto a = operand(0), b = operand(1);
            auto result = builder_.CreateCall(
                byte_helper(in.raw),
                {builder_.CreateExtractValue(a, 0), wide_count(builder_.CreateExtractValue(a, 1)),
                 builder_.CreateExtractValue(b, 0), wide_count(builder_.CreateExtractValue(b, 1))});
            return in.raw == BytesEqual ? result : native_count(result);
        }
        case IsUtf8: {
            auto view = operand(0);
            return builder_.CreateCall(utf8_helper(),
                                       {builder_.CreateExtractValue(view, 0),
                                        wide_count(builder_.CreateExtractValue(view, 1))});
        }
        case CountUtf8Leads: {
            auto view = operand(0);
            return native_count(builder_.CreateCall(
                utf8_count_helper(), {builder_.CreateExtractValue(view, 0),
                                      wide_count(builder_.CreateExtractValue(view, 1))}));
        }
        case FindByte:
        case FindNonAscii: {
            auto view = operand(0), from = wide_count(operand(1));
            auto count = wide_count(builder_.CreateExtractValue(view, 1));
            guard(builder_.CreateICmpUGT(from, count), in.span, YUGO_TRAP_BOUNDS,
                  "byte search start out of bounds");
            std::vector<llvm::Value*> arguments{builder_.CreateExtractValue(view, 0), count, from};
            if (in.raw == FindByte) {
                arguments.push_back(operand(2));
            }
            return native_count(builder_.CreateCall(byte_helper(in.raw), arguments));
        }
        case MultiplyHigh: {
            auto wide = builder_.getInt128Ty();
            auto product = builder_.CreateNUWMul(builder_.CreateZExt(operand(0), wide),
                                                 builder_.CreateZExt(operand(1), wide));
            return builder_.CreateTrunc(builder_.CreateLShr(product, 64), builder_.getInt64Ty());
        }
        case LoadBe:
        case LoadLe: {
            auto view = operand(0), at = operand(1);
            auto count = builder_.CreateExtractValue(view, 1);
            // A span count is a nonnegative Int. Subtract from the count, never
            // add to the offset, and match the guard callers use for a full window.
            auto last = builder_.CreateSub(count, word_constant(layout->size));
            guard(builder_.CreateOr(builder_.CreateICmpSLT(at, word_constant(0)),
                                    builder_.CreateICmpSGT(at, last)),
                  in.span, YUGO_TRAP_BOUNDS, "integer load outside its byte span");
            auto base = builder_.CreateExtractValue(view, 0);
            auto pointer = builder_.CreateGEP(builder_.getInt8Ty(), base, at);
            auto loaded = builder_.CreateAlignedLoad(type(element), pointer, llvm::Align(1));
            if (layout->size > 1 && (in.raw == LoadLe) != source_.target.layout.little_endian) {
                return builder_.CreateIntrinsic(llvm::Intrinsic::bswap, {type(element)}, {loaded});
            }
            return loaded;
        }
        case ByteGroup:
        case ByteGroupHigh: {
            auto view = operand(0), at = operand(1);
            auto count = builder_.CreateExtractValue(view, 1);
            auto i8 = builder_.getInt8Ty();
            auto i64 = builder_.getInt64Ty();
            guard(builder_.CreateOr(
                      builder_.CreateICmpUGT(at, count),
                      builder_.CreateICmpULT(builder_.CreateSub(count, at), word_constant(16))),
                  in.span, YUGO_TRAP_BOUNDS, "byte group out of bounds");
            auto base = builder_.CreateGEP(i8, builder_.CreateExtractValue(view, 0), at);
            bool match = in.raw == ByteGroup;
            if (source_.target.simd) {
                auto bytes = llvm::FixedVectorType::get(i8, 16);
                auto x = builder_.CreateAlignedLoad(bytes, base, llvm::MaybeAlign(1));
                auto lanes =
                    match ? builder_.CreateICmpEQ(x, builder_.CreateVectorSplat(16, operand(2)))
                          : builder_.CreateICmpSLT(x, llvm::Constant::getNullValue(bytes));
                auto pairs =
                    builder_.CreateBitCast(builder_.CreateSExt(lanes, bytes),
                                           llvm::FixedVectorType::get(builder_.getInt16Ty(), 8));
                auto nibbles = builder_.CreateTrunc(builder_.CreateLShr(pairs, 4),
                                                    llvm::FixedVectorType::get(i8, 8));
                return builder_.CreateAnd(builder_.CreateBitCast(nibbles, i64),
                                          builder_.getInt64(0x1111111111111111));
            }
            auto constant = [&](uint64_t value) { return builder_.getInt64(value); };
            // Bit i of a 16-bit mask to bit 4i.
            auto spread = [&](llvm::Value* bits) {
                const uint64_t steps[][2] = {{24, 0x000000FF000000FF},
                                             {12, 0x000F000F000F000F},
                                             {6, 0x0303030303030303},
                                             {3, 0x1111111111111111}};
                for (const auto& step : steps) {
                    bits = builder_.CreateAnd(
                        builder_.CreateOr(bits, builder_.CreateShl(bits, step[0])),
                        constant(step[1]));
                }
                return bits;
            };
            if (!module_.getDataLayout().isBigEndian()) {
                auto word = [&](uint64_t offset) -> llvm::Value* {
                    auto w = builder_.CreateAlignedLoad(
                        i64, builder_.CreateConstGEP1_64(i8, base, offset), llvm::MaybeAlign(1));
                    llvm::Value* flags = nullptr;
                    if (match) {
                        // 0x80 in exactly the bytes of w equal to the byte.
                        auto low = constant(0x7F7F7F7F7F7F7F7F);
                        auto x = builder_.CreateXor(
                            w, builder_.CreateMul(builder_.CreateZExt(operand(2), i64),
                                                  constant(0x0101010101010101)));
                        flags = builder_.CreateNot(builder_.CreateOr(
                            builder_.CreateOr(builder_.CreateAdd(builder_.CreateAnd(x, low), low),
                                              x),
                            low));
                    } else {
                        flags = builder_.CreateAnd(w, constant(0x8080808080808080));
                    }
                    return builder_.CreateLShr(builder_.CreateMul(builder_.CreateLShr(flags, 7),
                                                                  constant(0x0102040810204080)),
                                               56);
                };
                return spread(builder_.CreateOr(word(0), builder_.CreateShl(word(8), 8)));
            }
            llvm::Value* bits = constant(0);
            for (uint64_t i = 0; i < 16; ++i) {
                auto byte = builder_.CreateLoad(i8, builder_.CreateConstGEP1_64(i8, base, i));
                auto hit = match ? builder_.CreateICmpEQ(byte, operand(2))
                                 : builder_.CreateICmpSLT(byte, builder_.getInt8(0));
                bits = builder_.CreateOr(bits,
                                         builder_.CreateShl(builder_.CreateZExt(hit, i64), 4 * i));
            }
            return bits;
        }
        case BytesPointer:
        case StringBytes:
        case SpanBase:
            return builder_.CreateExtractValue(operand(0), 0);
        case BytesCount:
        case StringCount:
            return builder_.CreateExtractValue(operand(0), 1);
        case AtomicNew:
            if (padded_atomic(element)) {
                return builder_.CreateInsertValue(llvm::PoisonValue::get(type(result_type)),
                                                  operand(0), 0);
            }
            return element == mir::builtin(mir::Builtin::Bool)
                       ? builder_.CreateZExt(operand(0), builder_.getInt8Ty())
                       : operand(0);
        case AtomicTake:
            if (padded_atomic(element)) {
                return builder_.CreateExtractValue(operand(0), 0);
            }
            return element == mir::builtin(mir::Builtin::Bool)
                       ? builder_.CreateICmpNE(operand(0), builder_.getInt8(0))
                       : operand(0);
        case CellNew:
        case CellTake:
        case AtomicMutRef:
        case CellMutRef:
        case CellPointer:
            return operand(0);
        case AtomicLoad:
        case AtomicStore:
        case AtomicLoadAt:
        case AtomicStoreAt:
        case AtomicExchange:
        case AtomicCompareExchange:
        case AtomicCompareExchangeWeak:
        case AtomicFetchAdd:
        case AtomicFetchSubtract:
        case AtomicFetchAnd:
        case AtomicFetchOr:
        case AtomicFetchXor:
        case AtomicFetchMax:
        case AtomicFetchMin:
            return atomic_instruction(in, result_type);
        case AtomicFence:
            with_ordering(in, 0, false, [&](llvm::AtomicOrdering ordering) -> llvm::Value* {
                if (ordering != llvm::AtomicOrdering::Monotonic) {
                    builder_.CreateFence(ordering);
                }
                return nullptr;
            });
            return nullptr;
        case AtomicWait: {
            auto timed_out = runtime("_yugo_rt_wait", builder_.getInt32Ty(),
                                     {operand(0), operand(1), wide_count(operand(2))});
            return builder_.CreateICmpNE(timed_out, builder_.getInt32(0));
        }
        case AtomicWake:
            runtime("_yugo_rt_wake", builder_.getVoidTy(),
                    {operand(0), builder_.CreateZExt(operand(1), builder_.getInt8Ty())});
            return nullptr;
        case SpinHint:
            if (is_x86(source_.target.architecture)) {
                builder_.CreateIntrinsic(llvm::Intrinsic::x86_sse2_pause,
                                         llvm::ArrayRef<llvm::Type*>{},
                                         llvm::ArrayRef<llvm::Value*>{});
            } else {
                builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_hint, {}, {builder_.getInt32(1)});
            }
            return nullptr;
        case ThreadYield:
            runtime("_yugo_rt_thread_yield", builder_.getVoidTy(), {});
            return nullptr;
        case MonotonicNanoseconds:
            return runtime("_yugo_rt_monotonic_nanoseconds", builder_.getInt64Ty(), {});
        case X86Crc32c: {
            using namespace llvm::Intrinsic;
            auto bits = source_.types.numeric(element).bits;
            auto id = bits == 8    ? x86_sse42_crc32_32_8
                      : bits == 16 ? x86_sse42_crc32_32_16
                      : bits == 32 ? x86_sse42_crc32_32_32
                                   : x86_sse42_crc32_64_64;
            auto crc = operand(0);
            if (bits == 64) {
                crc = builder_.CreateZExt(crc, builder_.getInt64Ty());
            }
            auto result = builder_.CreateIntrinsic(id, {}, {crc, operand(1)});
            return bits == 64 ? builder_.CreateTrunc(result, builder_.getInt32Ty()) : result;
        }
        case X86Pdep:
        case X86Pext: {
            using namespace llvm::Intrinsic;
            bool wide = source_.types.numeric(element).bits == 64;
            auto id = in.raw == X86Pdep ? (wide ? x86_bmi_pdep_64 : x86_bmi_pdep_32)
                                        : (wide ? x86_bmi_pext_64 : x86_bmi_pext_32);
            return builder_.CreateIntrinsic(id, {}, {operand(0), operand(1)});
        }
        case X86Pause:
        case X86Lfence:
        case X86Sfence:
        case X86Mfence:
        case X86Rdtsc:
        case X86Rdtscp: {
            using namespace llvm::Intrinsic;
            auto id = in.raw == X86Pause    ? x86_sse2_pause
                      : in.raw == X86Lfence ? x86_sse2_lfence
                      : in.raw == X86Sfence ? x86_sse_sfence
                      : in.raw == X86Mfence ? x86_sse2_mfence
                      : in.raw == X86Rdtsc  ? x86_rdtsc
                                            : x86_rdtscp;
            return builder_.CreateIntrinsic(id, llvm::ArrayRef<llvm::Type*>{},
                                            llvm::ArrayRef<llvm::Value*>{});
        }
        case Arm64Crc32:
        case Arm64Crc32c: {
            // CRC32B/H/W take i32 data, so narrower data is zero-extended; CRC32X takes i64.
            auto bits = source_.types.numeric(element).bits;
            bool castagnoli = in.raw == Arm64Crc32c;
            using namespace llvm::Intrinsic;
            auto id = bits == 8    ? (castagnoli ? aarch64_crc32cb : aarch64_crc32b)
                      : bits == 16 ? (castagnoli ? aarch64_crc32ch : aarch64_crc32h)
                      : bits == 32 ? (castagnoli ? aarch64_crc32cw : aarch64_crc32w)
                                   : (castagnoli ? aarch64_crc32cx : aarch64_crc32x);
            auto data = operand(1);
            if (bits < 32) {
                data = builder_.CreateZExt(data, builder_.getInt32Ty());
            }
            return builder_.CreateIntrinsic(id, {}, {operand(0), data});
        }
        case Arm64Sdot:
        case Arm64Udot:
        case Arm64Usdot:
        case Arm64Smmla:
        case Arm64Ummla:
        case Arm64Usmmla: {
            using namespace llvm::Intrinsic;
            auto id = in.raw == Arm64Sdot    ? aarch64_neon_sdot
                      : in.raw == Arm64Udot  ? aarch64_neon_udot
                      : in.raw == Arm64Usdot ? aarch64_neon_usdot
                      : in.raw == Arm64Smmla ? aarch64_neon_smmla
                      : in.raw == Arm64Ummla ? aarch64_neon_ummla
                                             : aarch64_neon_usmmla;
            mir::TypeId bytes{in.target_type.value};
            return builder_.CreateIntrinsic(id, {type(element), type(bytes)},
                                            {operand(0), operand(1), operand(2)});
        }
        case Arm64Tbl:
            return builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_neon_tbl1, {type(element)},
                                            {operand(0), operand(1)});
        case Arm64Tbx:
            return builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_neon_tbx1, {type(element)},
                                            {operand(0), operand(1), operand(2)});
        case Arm64Sqrdmulh:
            return builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_neon_sqrdmulh, {type(element)},
                                            {operand(0), operand(1)});
        case Arm64Frecpe:
        case Arm64Frsqrte:
            return builder_.CreateIntrinsic(in.raw == Arm64Frecpe
                                                ? llvm::Intrinsic::aarch64_neon_frecpe
                                                : llvm::Intrinsic::aarch64_neon_frsqrte,
                                            {type(element)}, {operand(0)});
        case Arm64Sha256h:
            return builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_crypto_sha256h, {},
                                            {operand(0), operand(1), operand(2)});
        case Arm64Sha256h2:
            return builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_crypto_sha256h2, {},
                                            {operand(0), operand(1), operand(2)});
        case Arm64Sha256su0:
            return builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_crypto_sha256su0, {},
                                            {operand(0), operand(1)});
        case Arm64Sha256su1:
            return builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_crypto_sha256su1, {},
                                            {operand(0), operand(1), operand(2)});
        case X86Sha256rnds2:
            return builder_.CreateIntrinsic(llvm::Intrinsic::x86_sha256rnds2, {},
                                            {operand(0), operand(1), operand(2)});
        case X86Sha256msg1:
            return builder_.CreateIntrinsic(llvm::Intrinsic::x86_sha256msg1, {},
                                            {operand(0), operand(1)});
        case X86Sha256msg2:
            return builder_.CreateIntrinsic(llvm::Intrinsic::x86_sha256msg2, {},
                                            {operand(0), operand(1)});
        case Arm64Aese:
        case Arm64Aesd:
            return builder_.CreateIntrinsic(in.raw == Arm64Aese
                                                ? llvm::Intrinsic::aarch64_crypto_aese
                                                : llvm::Intrinsic::aarch64_crypto_aesd,
                                            {}, {operand(0), operand(1)});
        case Arm64Aesmc:
        case Arm64Aesimc:
            return builder_.CreateIntrinsic(in.raw == Arm64Aesmc
                                                ? llvm::Intrinsic::aarch64_crypto_aesmc
                                                : llvm::Intrinsic::aarch64_crypto_aesimc,
                                            {}, {operand(0)});
        case Arm64Pmull: {
            auto product = builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_neon_pmull64, {},
                                                    {operand(0), operand(1)});
            return builder_.CreateBitCast(product, type(element));
        }
        case Arm64VirtualCounter:
        case Arm64CounterFrequency: {
            bool counter = in.raw == Arm64VirtualCounter;
            auto name = llvm::MDNode::get(
                context_, llvm::MDString::get(context_, counter ? "cntvct_el0" : "cntfrq_el0"));
            return builder_.CreateIntrinsic(
                counter ? llvm::Intrinsic::read_volatile_register : llvm::Intrinsic::read_register,
                {builder_.getInt64Ty()}, {llvm::MetadataAsValue::get(context_, name)});
        }
        case Arm64Isb:
            builder_.CreateIntrinsic(llvm::Intrinsic::aarch64_isb, {}, {builder_.getInt32(15)});
            return nullptr;
        case Arm64Dmb:
        case Arm64Dsb: {
            // The intrinsics order memory accesses for LLVM too (as clang's builtins).
            static constexpr uint64_t domains[] = {15, 14, 13, 11, 10, 9, 7, 6, 5, 3, 2, 1};
            auto intrinsic =
                in.raw == Arm64Dmb ? llvm::Intrinsic::aarch64_dmb : llvm::Intrinsic::aarch64_dsb;
            with_code(in, 0, domains, "invalid barrier domain", [&](uint64_t domain) {
                builder_.CreateIntrinsic(intrinsic, {},
                                         {builder_.getInt32(static_cast<uint32_t>(domain))});
            });
            return nullptr;
        }
        case CompilerFence:
            with_ordering(in, 0, false, [&](llvm::AtomicOrdering ordering) -> llvm::Value* {
                if (ordering != llvm::AtomicOrdering::Monotonic) {
                    builder_.CreateFence(ordering, llvm::SyncScope::SingleThread);
                }
                return nullptr;
            });
            return nullptr;
        case LaneBits: {
            auto lanes = operand(0);
            auto count = llvm::cast<llvm::FixedVectorType>(lanes->getType())->getNumElements();
            auto bits = builder_.CreateBitCast(
                builder_.CreateICmpNE(lanes, llvm::Constant::getNullValue(lanes->getType())),
                builder_.getIntNTy(count));
            return builder_.CreateZExt(bits, builder_.getInt64Ty());
        }
        case EnumBits:
            return operand(0);
        case AssumeInitialized:
            return nullptr;
        case Address:
            return builder_.CreatePtrToInt(operand(0), word_type());
        case FromAddress:
            return builder_.CreateIntToPtr(operand(0), builder_.getPtrTy());
        case WithAddress:
        case WithAddressConst: {
            // A GEP from the pointer keeps its provenance (inttoptr would not).
            auto pointer = operand(0);
            auto delta =
                builder_.CreateSub(operand(1), builder_.CreatePtrToInt(pointer, word_type()));
            return builder_.CreateGEP(builder_.getInt8Ty(), pointer, delta);
        }
        case ByteOffset:
        case ByteOffsetConst:
            return builder_.CreateGEP(builder_.getInt8Ty(), operand(0), operand(1));
        case IsAligned: {
            auto alignment = operand(1);
            auto constant = constants_[in.operands[1].value];
            if (!constant || !*constant || (*constant & (*constant - 1))) {
                auto mask = builder_.CreateSub(alignment, word_constant(1));
                guard(builder_.CreateOr(builder_.CreateICmpEQ(alignment, word_constant(0)),
                                        builder_.CreateICmpNE(builder_.CreateAnd(alignment, mask),
                                                              word_constant(0))),
                      in.span, YUGO_TRAP_ARGUMENT, "raw.is_aligned needs a power-of-two alignment");
            }
            auto address = builder_.CreatePtrToInt(operand(0), word_type());
            return builder_.CreateICmpEQ(
                builder_.CreateAnd(address, builder_.CreateSub(alignment, word_constant(1))),
                word_constant(0));
        }
        case Distance: {
            if (!layout->size) {
                guard(builder_.getTrue(), in.span, YUGO_TRAP_ARGUMENT,
                      "raw.distance of zero-size elements");
                return word_constant(0);
            }
            auto bytes = builder_.CreateSub(builder_.CreatePtrToInt(operand(0), word_type()),
                                            builder_.CreatePtrToInt(operand(1), word_type()));
            return builder_.CreateExactSDiv(bytes, word_constant(layout->size));
        }
        case ContainerOf:
        case ContainerOfConst: {
            auto offset = static_cast<int64_t>(layouts_.field_offsets(element).at(in.variant));
            return builder_.CreateGEP(builder_.getInt8Ty(), operand(0),
                                      builder_.getInt64(static_cast<uint64_t>(-offset)));
        }
        case Prefetch:
        case PrefetchWrite: {
            auto pointer = operand(0);
            // Keep the line in the data cache for imminent reuse.
            builder_.CreateIntrinsic(llvm::Intrinsic::prefetch, {pointer->getType()},
                                     {pointer, builder_.getInt32(in.raw == PrefetchWrite),
                                      builder_.getInt32(3), builder_.getInt32(1)});
            return nullptr;
        }
        case VolatileLoad:
        case VolatileStore:
            return volatile_access(in, element, operand);
        case CpuSupports: {
            auto features =
                builder_.CreateOr(builder_.getInt64(source_.target.cpu_features.bits),
                                  runtime("_yugo_rt_cpu_features", builder_.getInt64Ty(), {}));
            auto index = builder_.CreateZExt(operand(0), builder_.getInt64Ty());
            auto in_range = builder_.CreateICmpULT(index, builder_.getInt64(64));
            auto bit = builder_.CreateAnd(
                builder_.CreateLShr(features,
                                    builder_.CreateSelect(in_range, index, builder_.getInt64(63))),
                builder_.getInt64(1));
            return builder_.CreateAnd(in_range, builder_.CreateICmpNE(bit, builder_.getInt64(0)));
        }
        case GpuAvailable:
            if (bundled_device()) {
                return builder_.CreateICmpNE(runtime("_yugo_gpu_bundle_available",
                                                     builder_.getInt32Ty(),
                                                     {device_library(in.span)}),
                                             builder_.getInt32(0));
            }
            if (auto* target = source_.device_target(); target && target->api == DeviceApi::Cuda) {
                if (device_ && source_.entries.empty() && device_->api == DeviceApi::Cuda) {
                    target = &device_->target;
                }
                return builder_.CreateICmpNE(runtime("_yugo_gpu_cuda_available",
                                                     builder_.getInt32Ty(),
                                                     {constant_string(target->name)}),
                                             builder_.getInt32(0));
            }
            return builder_.CreateICmpNE(runtime("_yugo_gpu_available", builder_.getInt32Ty(), {}),
                                         builder_.getInt32(0));
        case GpuAllocate:
            return runtime("_yugo_gpu_allocate", builder_.getPtrTy(), {operand(0), operand(1)});
        case GpuRelease:
            runtime("_yugo_gpu_release", builder_.getVoidTy(),
                    {operand(0), operand(1), operand(2)});
            return nullptr;
        case GpuDispatch: {
            auto library = device_library(in.span);
            if (!library) {
                return builder_.getInt32(YUGO_GPU_UNAVAILABLE);
            }
            auto dimensions = llvm::ArrayType::get(builder_.getInt64Ty(), 3);
            auto grid = entry_alloca(dimensions), group = entry_alloca(dimensions);
            for (unsigned i = 0; i < 3; ++i) {
                builder_.CreateStore(operand(1 + i),
                                     builder_.CreateConstGEP2_32(dimensions, grid, 0, i));
                builder_.CreateStore(operand(4 + i),
                                     builder_.CreateConstGEP2_32(dimensions, group, 0, i));
            }
            auto arguments_type = function_->locals[in.operands[7].value].type;
            auto arguments = entry_alloca(type(arguments_type));
            builder_.CreateStore(operand(7), arguments);
            return runtime(bundled_device() ? "_yugo_gpu_bundle_dispatch" : "_yugo_gpu_dispatch",
                           builder_.getInt32Ty(), {library, operand(0), grid, group, arguments});
        }
        case GpuEncode: {
            auto batch = builder_.CreateIntToPtr(operand(0), builder_.getPtrTy());
            auto library = device_library(in.span);
            if (!library) {
                return builder_.getInt32(YUGO_GPU_UNAVAILABLE);
            }
            auto dimensions = llvm::ArrayType::get(builder_.getInt64Ty(), 3);
            auto grid = entry_alloca(dimensions), group = entry_alloca(dimensions);
            for (unsigned i = 0; i < 3; ++i) {
                builder_.CreateStore(operand(2 + i),
                                     builder_.CreateConstGEP2_32(dimensions, grid, 0, i));
                builder_.CreateStore(operand(5 + i),
                                     builder_.CreateConstGEP2_32(dimensions, group, 0, i));
            }
            auto arguments_type = function_->locals[in.operands[8].value].type;
            auto arguments = entry_alloca(type(arguments_type));
            builder_.CreateStore(operand(8), arguments);
            return runtime(bundled_device() ? "_yugo_gpu_bundle_encode" : "_yugo_gpu_encode",
                           builder_.getInt32Ty(),
                           {batch, library, operand(1), grid, group, arguments});
        }
        case GpuQueue:
            return builder_.CreatePtrToInt(runtime("_yugo_gpu_queue", builder_.getPtrTy(), {}),
                                           builder_.getInt64Ty());
        case GpuQueueRelease:
            runtime("_yugo_gpu_queue_release", builder_.getVoidTy(),
                    {builder_.CreateIntToPtr(operand(0), builder_.getPtrTy())});
            return nullptr;
        case GpuWait:
            return runtime("_yugo_gpu_wait", builder_.getInt32Ty(),
                           {builder_.CreateIntToPtr(operand(0), builder_.getPtrTy())});
        case GpuTimingMark:
            runtime("_yugo_gpu_timing_mark", builder_.getVoidTy(),
                    {builder_.CreateIntToPtr(operand(0), builder_.getPtrTy()),
                     builder_.CreateZExt(operand(1), builder_.getInt32Ty())});
            return nullptr;
        case GpuTimingCount:
            return runtime("_yugo_gpu_timing_count", builder_.getInt32Ty(),
                           {builder_.CreateIntToPtr(operand(0), builder_.getPtrTy())});
        case GpuWaitProfiled:
        case GpuTimingRange: {
            auto seconds = builder_.getDoubleTy();
            auto timing_type = llvm::StructType::get(context_, {seconds, seconds});
            auto timing = entry_alloca(timing_type);
            auto batch = builder_.CreateIntToPtr(operand(0), builder_.getPtrTy());
            auto status =
                in.raw == GpuWaitProfiled
                    ? runtime("_yugo_gpu_wait_profiled", builder_.getInt32Ty(), {batch, timing})
                    : runtime("_yugo_gpu_timing_range", builder_.getInt32Ty(),
                              {batch, operand(1), timing});
            auto times = builder_.CreateLoad(timing_type, timing);
            llvm::Value* result = llvm::UndefValue::get(type(result_type));
            result = builder_.CreateInsertValue(result, status, field_element(result_type, 0));
            for (unsigned i = 0; i < 2; ++i) {
                result = builder_.CreateInsertValue(result, builder_.CreateExtractValue(times, i),
                                                    field_element(result_type, i + 1));
            }
            return result;
        }
        case GpuFinished:
            return builder_.CreateICmpNE(
                runtime("_yugo_gpu_finished", builder_.getInt32Ty(),
                        {builder_.CreateIntToPtr(operand(0), builder_.getPtrTy())}),
                builder_.getInt32(0));
        case GpuWatch:
            return runtime("_yugo_gpu_watch", builder_.getInt64Ty(),
                           {builder_.CreateIntToPtr(operand(0), builder_.getPtrTy())});
        case GpuNextCompletion:
            return runtime("_yugo_gpu_next_completion", builder_.getInt64Ty(), {});
        case GpuAddress:
            return builder_.CreatePtrToInt(operand(0), builder_.getInt64Ty());
        case GpuPointer:
            return builder_.CreateIntToPtr(operand(0), builder_.getPtrTy());
        case AvailableParallelism:
            return native_count(
                runtime("_yugo_rt_available_parallelism", builder_.getInt64Ty(), {}));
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
        case GpuTextureRead:
        case GpuTextureSample:
        case GpuAligned: {
            auto signature = llvm::FunctionType::get(builder_.getVoidTy(),
                                                     {builder_.getPtrTy(), builder_.getInt32Ty(),
                                                      builder_.getInt32Ty(), builder_.getPtrTy()},
                                                     false);
            auto position = sources_.position(in.span);
            auto file = in.span.file ? sources_.output_name(in.span.file) : "<unknown>";
            builder_.CreateCall(
                trap_callee("_yugo_rt_trap", signature),
                {builder_.CreateGlobalString(file), builder_.getInt32(position.line),
                 builder_.getInt32(position.column),
                 builder_.CreateGlobalString("GPU operations run only in kernels")});
            return in.raw == GpuAtomicStore || in.raw == GpuBarrier || in.raw == GpuMatrixStore
                       ? nullptr
                       : llvm::PoisonValue::get(type(result_type));
        }
        case CountOnes:
        case LeadingZeros:
        case TrailingZeros: {
            // A zero input is defined (the full width), not poison.
            auto id = in.raw == CountOnes      ? llvm::Intrinsic::ctpop
                      : in.raw == LeadingZeros ? llvm::Intrinsic::ctlz
                                               : llvm::Intrinsic::cttz;
            std::vector<llvm::Value*> arguments{operand(0)};
            if (in.raw != CountOnes) {
                arguments.push_back(builder_.getFalse());
            }
            auto count = builder_.CreateIntrinsic(id, {type(element)}, arguments);
            return builder_.CreateZExtOrTrunc(count, word_type());
        }
        case ReverseBits:
            return builder_.CreateIntrinsic(llvm::Intrinsic::bitreverse, {type(element)},
                                            {operand(0)});
        case ByteSwap:
            if (type(element)->getIntegerBitWidth() == 8) {
                return operand(0);
            }
            return builder_.CreateIntrinsic(llvm::Intrinsic::bswap, {type(element)}, {operand(0)});
        case RotateLeft:
        case RotateRight: {
            auto value = operand(0);
            auto amount = builder_.CreateZExtOrTrunc(operand(1), type(element));
            auto id = in.raw == RotateLeft ? llvm::Intrinsic::fshl : llvm::Intrinsic::fshr;
            return builder_.CreateIntrinsic(id, {type(element)}, {value, value, amount});
        }
        case FloatAbs:
        case FloatCopySign:
            if (narrow_float(element)) {
                // Promoted sign operations can quiet signalling NaNs; change the integer bits
                // instead.
                return in.raw == FloatAbs ? sign_bits(operand(0), nullptr, nullptr)
                                          : sign_bits(operand(0), nullptr, operand(1));
            }
            if (in.raw == FloatCopySign) {
                return builder_.CreateIntrinsic(llvm::Intrinsic::copysign, {type(element)},
                                                {operand(0), operand(1)});
            }
            [[fallthrough]];
        case FloatSqrt:
        case FloatFloor:
        case FloatCeil:
        case FloatTrunc:
        case FloatRound:
        case FloatRoundEven: {
            if (source_.target.is_wasm() && in.raw == FloatRound) {
                return wasm_math(type(element)->isFloatTy() ? "__yugo_wasm_roundf"
                                                            : "__yugo_wasm_round",
                                 {operand(0)});
            }
            // Use correctly rounded instructions without fast-math. Missing 16-bit instructions
            // promote exactly to binary32.
            auto id = in.raw == FloatSqrt        ? llvm::Intrinsic::sqrt
                      : in.raw == FloatFloor     ? llvm::Intrinsic::floor
                      : in.raw == FloatCeil      ? llvm::Intrinsic::ceil
                      : in.raw == FloatTrunc     ? llvm::Intrinsic::trunc
                      : in.raw == FloatRound     ? llvm::Intrinsic::round
                      : in.raw == FloatRoundEven ? llvm::Intrinsic::roundeven
                                                 : llvm::Intrinsic::fabs;
            auto input = operand(0);
            bool brain = brain_bits(element);
            if (brain) {
                input = widen_brain(input);
            }
            auto result = builder_.CreateIntrinsic(id, {input->getType()}, {input});
            return brain ? round_to_brain(result) : result;
        }
        case FloatFma:
            if (source_.target.is_wasm()) {
                return wasm_math(type(element)->isFloatTy() ? "__yugo_wasm_fmaf"
                                                            : "__yugo_wasm_fma",
                                 {operand(0), operand(1), operand(2)});
            }
            if (narrow_float(element) && !(fullfp16_ && type(element)->isHalfTy())) {
                return fma16(operand(0), operand(1), operand(2), type(element));
            }
            return builder_.CreateIntrinsic(llvm::Intrinsic::fma, {type(element)},
                                            {operand(0), operand(1), operand(2)});
        case FloatMinimum:
        case FloatMaximum: {
            auto a = operand(0), b = operand(1);
            bool brain = brain_bits(element);
            if (brain) {
                a = widen_brain(a);
                b = widen_brain(b);
            }
            auto result = builder_.CreateIntrinsic(
                in.raw == FloatMinimum ? llvm::Intrinsic::minimum : llvm::Intrinsic::maximum,
                {a->getType()}, {a, b});
            return brain ? round_to_brain(result) : result;
        }
        case FloatMinimumNumber:
        case FloatMaximumNumber: {
            // A NaN operand yields the other; two NaNs a NaN (explicit selects: minnum's and
            // fminnm's signalling-NaN rules differ).
            auto a = operand(0), b = operand(1);
            bool brain = brain_bits(element);
            if (brain) {
                a = widen_brain(a);
                b = widen_brain(b);
            }
            auto chosen = builder_.CreateIntrinsic(
                in.raw == FloatMinimumNumber ? llvm::Intrinsic::minimum : llvm::Intrinsic::maximum,
                {a->getType()}, {a, b});
            auto a_nan = builder_.CreateFCmpUNO(a, a), b_nan = builder_.CreateFCmpUNO(b, b);
            auto both = builder_.CreateFAdd(a, b);
            auto result = builder_.CreateSelect(a_nan, builder_.CreateSelect(b_nan, both, b),
                                                builder_.CreateSelect(b_nan, a, chosen));
            return brain ? round_to_brain(result) : result;
        }
        case FloatBits: {
            auto bits = builder_.getIntNTy(type(element)->getPrimitiveSizeInBits());
            return builder_.CreateZExt(builder_.CreateBitCast(operand(0), bits),
                                       builder_.getInt64Ty());
        }
        case FloatFromBits: {
            auto bits = builder_.getIntNTy(type(element)->getPrimitiveSizeInBits());
            return builder_.CreateBitCast(builder_.CreateTrunc(operand(0), bits), type(element));
        }
        case None:
            llvm_unreachable("invalid raw operation");
        }
        llvm_unreachable("invalid raw operation");
    }
    // Frames move by memcpy: their slots and padding are partly unwritten, and a
    // first-class aggregate copy of a large frame is slow to optimize. Moves between
    // frame slots never partially overlap: source and destination are co-occupied.
    void copy_frame(llvm::Value* destination, llvm::Value* source, mir::TypeId type) {
        const auto& frame = source_.types.coroutine(type);
        builder_.CreateMemCpy(destination, llvm::MaybeAlign(frame.alignment), source,
                              llvm::MaybeAlign(frame.alignment), frame.size);
    }
    static constexpr uint32_t frame_running = 0xFFFFFFFE, frame_completed = 0xFFFFFFFF;
    llvm::Value* frame_slot(llvm::Value* frame, uint64_t offset) {
        return builder_.CreateConstInBoundsGEP1_64(builder_.getInt8Ty(), frame, offset);
    }
    void frame_init(const mir::Instruction& in) {
        const auto& callee = source_.functions[in.callee.value];
        const auto& info = *callee.coroutine;
        const auto& frame = source_.types.coroutine(info.frame);
        auto destination = locals_[in.result.value];
        builder_.CreateStore(builder_.getInt32(1), frame_slot(destination, 0));
        for (size_t k = 0; k < info.resident.size(); ++k) {
            auto local = info.resident[k];
            bool parameter = callee.locals[local.value].parameter;
            if (parameter) {
                builder_.CreateStore(value(in.operands[local.value - 1]),
                                     frame_slot(destination, frame.slots[k + 1]));
            }
            builder_.CreateStore(builder_.getInt8(parameter),
                                 frame_slot(destination, frame.flags[k]));
        }
    }
    struct AsmLine {
        const cfg::AsmBlock* block = nullptr;
        struct Piece {
            std::string text;
            bool placeholder = false;
            uint32_t offset = 0;
        };
        std::vector<Piece> pieces;
        uint32_t begin = 0, end = 0;
        uint32_t index = 0; // Line number within the block, for AsmBlock::line_spans.
    };
    std::vector<AsmLine> asm_lines_;
    struct AsmProblem {
        uint64_t cookie = 0;
        std::string message, line;
        int column = -1;
        // A register-allocation failure names at most a function, and no line.
        std::string function;
        bool allocation = false;
    };
    std::vector<AsmProblem> asm_problems_;
    struct FrameProblem {
        const llvm::Function* function = nullptr;
        uint64_t size = 0, limit = 0;
    };
    std::vector<FrameProblem> frame_problems_;
    char asm_default_modifier(mir::TypeId value, AsmRegisterClass kind) const {
        if (is_x86(source_.target.architecture)) {
            if (kind == AsmRegisterClass::Vector) {
                return source_.types.layout(value, source_.target)->size == 32 ? 't' : 'x';
            }
            auto bits = source_.types[value].kind == mir::TypeKind::Pointer ||
                                source_.types[value].kind == mir::TypeKind::Span
                            ? source_.target.layout.data_pointer.bits
                            : source_.types.numeric(value).bits;
            return bits == 8 ? 'b' : bits == 16 ? 'w' : bits == 32 ? 'k' : 'q';
        }
        if (kind == AsmRegisterClass::General) {
            return source_.types[value].kind == mir::TypeKind::Pointer ||
                           source_.types[value].kind == mir::TypeKind::Span ||
                           source_.types.numeric(value).bits == 64
                       ? 'x'
                       : 'w';
        }
        if (source_.types.floating(value)) {
            auto precision = source_.types.numeric(value).precision;
            return precision == 11 ? 'h' : precision == 24 ? 's' : 'd';
        }
        return 0;
    }
    // A scratch operand has no value type: it prints as the whole register of its class.
    char asm_scratch_modifier(AsmRegisterClass kind) const {
        bool general = kind == AsmRegisterClass::General;
        if (is_x86(source_.target.architecture)) {
            return general ? (source_.target.architecture == Architecture::X86 ? 'k' : 'q') : 'x';
        }
        return general ? 'x' : 'v';
    }
    std::string asm_register(AsmRegister reg, mir::TypeId value) const {
        if (is_x86(source_.target.architecture)) {
            if (reg.kind == AsmRegisterClass::Vector &&
                source_.types.layout(value, source_.target)->size == 32) {
                return "{ymm" + std::to_string(reg.number) + "}";
            }
            return "{" + asm_register_name(reg, source_.target.architecture) + "}";
        }
        if (reg.kind == AsmRegisterClass::General) {
            return "{x" + std::to_string(reg.number) + "}";
        }
        auto bytes = source_.types.layout(value, source_.target)->size;
        auto view = bytes == 2 ? "h" : bytes == 4 ? "s" : bytes == 8 ? "d" : "q";
        return "{" + std::string(view) + std::to_string(reg.number) + "}";
    }
    // LLVM defaults to terminating the process on these errors; embedding requires
    // collecting them as diagnostics instead.
    class CodegenDiagnostics : public llvm::DiagnosticHandler {
      public:
        CodegenDiagnostics(std::vector<AsmProblem>& problems, std::vector<FrameProblem>& frames)
            : problems_(problems), frames_(frames) {}
        bool handleDiagnostics(const llvm::DiagnosticInfo& info) override {
            if (const auto* stack = llvm::dyn_cast<llvm::DiagnosticInfoStackSize>(&info)) {
                frames_.push_back(
                    {&stack->getFunction(), stack->getStackSize(), stack->getStackLimit()});
                return true;
            }
            if (const auto* source = llvm::dyn_cast<llvm::DiagnosticInfoSrcMgr>(&info)) {
                if (!source->isInlineAsmDiag()) {
                    return false;
                }
                if (info.getSeverity() == llvm::DS_Error) {
                    const auto& diagnostic = source->getSMDiag();
                    problems_.push_back({source->getLocCookie(),
                                         diagnostic.getMessage().str(),
                                         diagnostic.getLineContents().str(),
                                         diagnostic.getColumnNo(),
                                         {},
                                         false});
                }
                return true;
            }
            if (const auto* inline_asm = llvm::dyn_cast<llvm::DiagnosticInfoInlineAsm>(&info)) {
                if (info.getSeverity() == llvm::DS_Error) {
                    problems_.push_back({inline_asm->getLocCookie(),
                                         inline_asm->getMsgStr().str(),
                                         {},
                                         -1,
                                         {},
                                         false});
                }
                return true;
            }
            if (const auto* failure = llvm::dyn_cast<llvm::DiagnosticInfoRegAllocFailure>(&info)) {
                if (info.getSeverity() == llvm::DS_Error) {
                    problems_.push_back({0,
                                         failure->getMsgStr().str(),
                                         {},
                                         -1,
                                         failure->getFunction().getName().str(),
                                         true});
                }
                return true;
            }
            // The optimizing allocator reports an abandoned search as a plain error.
            std::string message, function;
            if (const auto* generic = llvm::dyn_cast<llvm::DiagnosticInfoGeneric>(&info)) {
                message = generic->getMsgStr().str();
                if (const auto* instruction = generic->getInstruction()) {
                    function = instruction->getFunction()->getName().str();
                }
            } else if (const auto* located =
                           llvm::dyn_cast<llvm::DiagnosticInfoGenericWithLoc>(&info)) {
                message = located->getMsgStr().str();
                function = located->getFunction().getName().str();
            }
            if (info.getSeverity() == llvm::DS_Error &&
                message.find("register allocation failed") != std::string::npos) {
                problems_.push_back({0, std::move(message), {}, -1, std::move(function), true});
                return true;
            }
            return false;
        }

      private:
        std::vector<AsmProblem>& problems_;
        std::vector<FrameProblem>& frames_;
    };
    static std::optional<std::pair<uint32_t, uint32_t>>
    asm_column(const AsmLine& line, std::string_view expanded, int column) {
        auto blank = [](char c) { return c == ' ' || c == '\t'; };
        auto token = [](char c) {
            return std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '.' ||
                   c == '#' || c == '$';
        };
        size_t e = 0;
        while (e < expanded.size() && blank(expanded[e])) {
            ++e;
        }
        bool leading = true;
        auto target = static_cast<size_t>(column);
        for (const auto& piece : line.pieces) {
            if (piece.placeholder) {
                size_t start = e;
                while (e < expanded.size() && token(expanded[e])) {
                    ++e;
                }
                if (target >= start && target < e) {
                    return std::pair{piece.offset, piece.offset + 1};
                }
                leading = false;
                continue;
            }
            size_t t = 0;
            if (leading) {
                while (t < piece.text.size() && blank(piece.text[t])) {
                    ++t;
                }
            }
            for (; t < piece.text.size(); ++t, ++e) {
                if (e >= expanded.size() || expanded[e] != piece.text[t]) {
                    return std::nullopt;
                }
                if (e == target) {
                    auto end = t;
                    while (end < piece.text.size() && token(piece.text[end])) {
                        ++end;
                    }
                    end = std::max(end, t + 1);
                    return std::pair{piece.offset + static_cast<uint32_t>(t),
                                     piece.offset + static_cast<uint32_t>(end)};
                }
            }
            leading = leading && piece.text.find_first_not_of(" \t") == std::string::npos;
        }
        return std::nullopt;
    }
    // The allocator names only the function. Inline assembly is the one construct that can
    // demand more registers than exist, so the function's assembly is the place to look.
    void report_register_failure(const AsmProblem& problem) {
        SourceSpan span;
        std::string name = problem.function;
        std::vector<Label> labels;
        for (uint32_t i = 1; i < function_names_.size(); ++i) {
            if (function_names_[i] != problem.function) {
                continue;
            }
            const auto& fn = source_.functions[i];
            name = fn.name;
            for (const auto& block : fn.blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op != mir::Op::Asm) {
                        continue;
                    }
                    if (span == SourceSpan{}) {
                        span = in.span;
                    } else {
                        labels.push_back({in.span, "this assembly shares the function"});
                    }
                }
            }
            break;
        }
        diagnostics_.emit({Severity::Error,
                           "E0825",
                           (name.empty() ? "an assembly block" : "the assembly in '" + name + "'") +
                               " needs more registers than the target has",
                           span,
                           std::move(labels),
                           {"as reported: " + problem.message,
                            "each register operand and each clobber holds one register for the "
                            "whole block"},
                           {}});
    }
    // The assembler may report the same error once per layout pass; deduplicate it.
    bool report_asm_problems() {
        std::set<std::tuple<uint64_t, std::string, int>> reported;
        for (const auto& problem : asm_problems_) {
            if (!reported
                     .emplace(problem.cookie, problem.function + problem.message, problem.column)
                     .second) {
                continue;
            }
            if (problem.allocation) {
                report_register_failure(problem);
                continue;
            }
            const AsmLine* line = problem.cookie && problem.cookie <= asm_lines_.size()
                                      ? &asm_lines_[problem.cookie - 1]
                                      : nullptr;
            SourceSpan span;
            if (line && line->index < line->block->line_spans.size()) {
                span = line->block->line_spans[line->index];
            } else if (line) {
                span = cfg::asm_source_span(*line->block, line->begin,
                                            std::max(line->end, line->begin + 1));
                if (problem.column >= 0) {
                    if (auto columns = asm_column(*line, problem.line, problem.column)) {
                        span = cfg::asm_source_span(*line->block, columns->first, columns->second);
                    }
                }
            }
            std::vector<std::string> notes;
            if (!problem.line.empty()) {
                auto text = problem.line;
                text.erase(0, text.find_first_not_of(" \t"));
                notes.push_back("as assembled: " + text);
            }
            static constexpr std::string_view requires_feature = "instruction requires: ";
            if (auto at = problem.message.find(requires_feature); at != std::string::npos) {
                auto llvm_name = problem.message.substr(at + requires_feature.size());
                llvm_name = llvm_name.substr(0, llvm_name.find_first_of(" ,\n"));
                for (const auto& info : cpu_feature_table()) {
                    if (info.llvm == llvm_name) {
                        notes.push_back("enable it with @target_features(." +
                                        std::string(info.name) + ") on the function");
                    }
                }
            }
            diagnostics_.emit({Severity::Error,
                               "E0825",
                               "the assembler rejected this instruction: " + problem.message,
                               span,
                               {},
                               std::move(notes),
                               {}});
        }
        return asm_problems_.empty();
    }
    std::unordered_map<const llvm::Function*, uint32_t> lowered_functions() const {
        std::unordered_map<std::string_view, uint32_t> named;
        for (uint32_t i = 1; i < function_names_.size(); ++i) {
            if (!function_names_[i].empty()) {
                named.emplace(function_names_[i], i);
            }
        }
        std::unordered_map<const llvm::Function*, uint32_t> result;
        for (const auto& function : module_) {
            if (auto found = named.find(function.getName()); found != named.end()) {
                result.emplace(&function, found->second);
            }
        }
        return result;
    }
    void frame_limits(uint64_t limit) {
        for (auto& function : module_) {
            if (!function.isDeclaration()) {
                function.addFnAttr("warn-stack-size", std::to_string(limit));
            }
        }
    }
    void report_frames() {
        if (frame_problems_.empty()) {
            return;
        }
        auto lowered = lowered_functions();
        for (const auto& problem : frame_problems_) {
            auto found = lowered.find(problem.function);
            const mir::Function* fn =
                found == lowered.end() ? nullptr : &source_.functions[found->second];
            auto name = fn ? fn->name : problem.function->getName().str();
            std::vector<Label> labels;
            if (fn) {
                std::vector<std::pair<uint64_t, uint32_t>> sized;
                for (uint32_t l = 1; l < fn->locals.size(); ++l) {
                    const auto& local = fn->locals[l];
                    if (local.parameter || local.name.empty() || local.name == "_" ||
                        local.name.front() == '$') {
                        continue;
                    }
                    auto layout = layouts_.layout(local.type);
                    if (layout && layout->size >= 64) {
                        sized.push_back({layout->size, l});
                    }
                }
                std::stable_sort(sized.begin(), sized.end(),
                                 [](const auto& a, const auto& b) { return a.first > b.first; });
                for (size_t i = 0; i < sized.size() && i < 3; ++i) {
                    const auto& local = fn->locals[sized[i].second];
                    labels.push_back({local.span, "'" + local.name + "' takes " +
                                                      std::to_string(sized[i].first) + " bytes"});
                }
            }
            diagnostics_.emit({Severity::Warning,
                               "W0008",
                               "the stack frame of '" + name + "' is " +
                                   std::to_string(problem.size) + " bytes, over the " +
                                   std::to_string(problem.limit) + "-byte limit",
                               fn ? fn->span : SourceSpan{},
                               std::move(labels),
                               {"build large values in a heap block (bare.PinnedBox) or in place "
                                "through an 'out' parameter; -O0 frames are larger than -O2 "
                                "ones"},
                               {}});
        }
    }
    // Treat yugo_env_trap as external even when defined in Yugo: a trap never returns,
    // and following the handler would create false recursion through its own checks.
    struct StackGraph {
        std::vector<stack::Function> functions;
        std::vector<const llvm::Function*> emitted;
    };
    StackGraph stack_graph() {
        StackGraph graph;
        auto lowered = lowered_functions();
        std::unordered_map<const llvm::Function*, uint32_t> index;
        std::vector<uint32_t> mir;
        for (const auto& function : module_) {
            if (function.isDeclaration()) {
                continue;
            }
            index.emplace(&function, static_cast<uint32_t>(graph.functions.size()));
            graph.emitted.push_back(&function);
            stack::Function entry;
            entry.symbol = function.getName().str();
            auto found = lowered.find(&function);
            mir.push_back(found == lowered.end() ? 0 : found->second);
            if (found != lowered.end()) {
                const auto& fn = source_.functions[found->second];
                entry.name = fn.name;
                if (fn.span.file.value) {
                    auto position = sources_.position(fn.span);
                    entry.location = stack::Location{sources_.output_name(fn.span.file),
                                                     position.line, position.column};
                }
            }
            graph.functions.push_back(std::move(entry));
        }
        const auto count = static_cast<uint32_t>(graph.functions.size());
        std::vector<uint32_t> seen(count, UINT32_MAX), callers(count, 0);
        for (uint32_t i = 0; i < count; ++i) {
            auto& entry = graph.functions[i];
            for (const auto& block : *graph.emitted[i]) {
                for (const auto& instruction : block) {
                    const auto* call = llvm::dyn_cast<llvm::CallBase>(&instruction);
                    if (!call || call->isInlineAsm()) {
                        continue;
                    }
                    const auto* callee = llvm::dyn_cast<llvm::Function>(
                        call->getCalledOperand()->stripPointerCasts());
                    if (!callee) {
                        entry.indirect = true;
                    } else if (callee->isIntrinsic()) {
                        auto id = callee->getIntrinsicID();
                        if (id == llvm::Intrinsic::memcpy || id == llvm::Intrinsic::memcpy_inline) {
                            entry.external.push_back("memcpy");
                        } else if (id == llvm::Intrinsic::memmove) {
                            entry.external.push_back("memmove");
                        } else if (id == llvm::Intrinsic::memset ||
                                   id == llvm::Intrinsic::memset_inline) {
                            entry.external.push_back("memset");
                        }
                    } else if (callee->isDeclaration() || callee->getName() == "yugo_env_trap") {
                        entry.external.push_back(callee->getName().str());
                    } else if (auto target = index.at(callee);
                               llvm::isa<llvm::CallInst>(call) &&
                               llvm::cast<llvm::CallInst>(call)->isMustTailCall()) {
                        if (std::find(entry.tail_calls.begin(), entry.tail_calls.end(), target) ==
                            entry.tail_calls.end()) {
                            entry.tail_calls.push_back(target);
                        }
                        callers[target] += mir[i] != 0;
                    } else if (seen[target] != i) {
                        seen[target] = i;
                        entry.calls.push_back(target);
                        // Glue callers (main, constructors) do not make a function internal.
                        callers[target] += mir[i] != 0;
                    }
                }
            }
        }
        for (uint32_t i = 0; i < count; ++i) {
            const auto id = mir[i];
            graph.functions[i].root =
                id != 0 && (source_.functions[id].exported || id == source_.main.value ||
                            id == source_.initializer.value || callers[i] == 0);
        }
        return graph;
    }
    bool stack_frames(StackGraph& graph, const std::string& path) {
        auto buffer = llvm::MemoryBuffer::getFile(path, true);
        if (!buffer) {
            return false;
        }
        std::unordered_map<std::string_view, uint32_t> index;
        for (uint32_t i = 0; i < graph.functions.size(); ++i) {
            index.emplace(graph.functions[i].symbol, i);
        }
        llvm::StringRef rest = (*buffer)->getBuffer();
        while (!rest.empty()) {
            auto [line, after] = rest.split('\n');
            rest = after;
            llvm::SmallVector<llvm::StringRef, 3> fields;
            line.split(fields, '\t');
            uint64_t bytes = 0;
            if (fields.size() != 3 || fields[1].getAsInteger(10, bytes)) {
                continue;
            }
            auto symbol = fields[0].substr(fields[0].rfind(':') + 1);
            if (auto found = index.find(std::string_view(symbol.data(), symbol.size()));
                found != index.end()) {
                graph.functions[found->second].frame = bytes;
                graph.functions[found->second].dynamic = fields[2].trim() == "dynamic";
            }
        }
        return true;
    }
    void report_unknown_stack(const StackGraph& graph,
                              const std::vector<stack::Estimate>& estimates) {
        if (!diagnostics_.warning_enabled("W0009")) {
            return;
        }
        auto lowered = lowered_functions();
        for (uint32_t i = 0; i < graph.functions.size(); ++i) {
            const auto& function = graph.functions[i];
            if (!function.root || estimates[i].stack) {
                continue;
            }
            std::string steps;
            for (auto step : stack::path(estimates, i)) {
                const auto& at = graph.functions[step];
                steps += (steps.empty() ? "" : " → ") + (at.name.empty() ? at.symbol : at.name);
            }
            auto found = lowered.find(graph.emitted[i]);
            diagnostics_.emit(
                {Severity::Warning,
                 "W0009",
                 "the stack use of '" + function.name +
                     "' has no bound: " + stack::describe(graph.functions, estimates[i]),
                 found == lowered.end() ? SourceSpan{} : source_.functions[found->second].span,
                 {},
                 {"path: " + steps},
                 {}});
        }
    }
    llvm::Value* asm_call(const mir::Instruction& in, mir::TypeId result_type) {
        const auto& block = function_->asm_blocks[in.integer];
        auto [input_count, output_count] = cfg::asm_arity(block);
        std::vector<mir::TypeId> output_types;
        if (output_count == 1) {
            output_types.push_back(result_type);
        } else if (output_count > 1) {
            for (const auto& field : source_.types.record(result_type).fields) {
                output_types.push_back(field.type);
            }
        }
        const auto word_bits = source_.target.layout.data_pointer.bits;
        auto word_type = builder_.getIntNTy(word_bits);
        // Structured x86 instructions can observe the whole XMM register, even
        // when a short vector or scalar supplied only its low bits.
        bool structured_x86 = is_x86(source_.target.architecture) && !block.line_spans.empty();
        auto machine = [&](mir::TypeId value, AsmRegisterClass kind) -> llvm::Type* {
            if (kind == AsmRegisterClass::General) {
                return word_type;
            }
            if (structured_x86 && source_.types.layout(value, source_.target)->size < 16) {
                return llvm::FixedVectorType::get(builder_.getInt8Ty(), 16);
            }
            return type(value);
        };
        std::vector<mir::TypeId> values(block.operands.size());
        std::vector<AsmRegisterClass> classes(block.operands.size(), AsmRegisterClass::None);
        std::vector<unsigned> numbers(block.operands.size(), 0);
        std::vector<std::string> outputs, inputs;
        std::vector<llvm::Type*> output_machine, input_machine;
        bool x86 = is_x86(source_.target.architecture);
        auto features = source_.target.cpu_features | function_->cpu_features;
        // IA-32 only has four allocatable low bytes. LLVM's q constraint
        // restricts a byte-view operand to this subset.
        std::vector<bool> low_byte(block.operands.size());
        if (source_.target.architecture == Architecture::X86) {
            for (auto& piece : block.segments) {
                if (piece.operand != cfg::asm_no_operand && piece.modifier == 'b') {
                    low_byte[piece.operand] = true;
                }
            }
        }
        bool avx = x86 && features.contains(CpuFeature::Avx);
        auto register_name = [&](AsmRegisterClass kind, unsigned number) {
            if (avx && kind == AsmRegisterClass::Vector) {
                return "ymm" + std::to_string(number);
            }
            return x86 ? asm_register_name({kind, static_cast<uint8_t>(number)},
                                           source_.target.architecture)
                       : (kind == AsmRegisterClass::General ? "x" : "q") + std::to_string(number);
        };
        std::vector<llvm::Value*> arguments;
        size_t output = 0, input = 0;
        for (size_t i = 0; i < block.operands.size(); ++i) {
            const auto& operand = block.operands[i];
            if (operand.direction == cfg::AsmDirection::Sym) {
                ++input; // The function address consumes a local even without a register.
                continue;
            }
            if (operand.direction == cfg::AsmDirection::Scratch) {
                classes[i] = operand.scratch;
                continue;
            }
            values[i] = cfg::asm_writes(operand.direction)
                            ? output_types[output++]
                            : function_->locals[in.operands[input].value].type;
            input += cfg::asm_reads(operand.direction);
            if (source_.target.architecture == Architecture::X86 &&
                source_.types.numeric(values[i]).bits == 8) {
                low_byte[i] = true;
            }
            classes[i] = mir::asm_operand_class(source_.types, values[i],
                                                source_.target.architecture, features);
        }
        // Outputs, then dummy outputs for clobbered registers an explicit input occupies.
        uint32_t general_uses = 0, vector_uses = 0, general_inputs = 0, vector_inputs = 0;
        for (size_t i = 0; i < block.operands.size(); ++i) {
            const auto& operand = block.operands[i];
            if (operand.reg.kind == AsmRegisterClass::None) {
                continue;
            }
            auto bit = 1u << operand.reg.number;
            bool general = operand.reg.kind == AsmRegisterClass::General;
            (general ? general_uses : vector_uses) |= cfg::asm_writes(operand.direction) ? bit : 0;
            (general ? general_inputs : vector_inputs) |=
                cfg::asm_reads(operand.direction) ? bit : 0;
        }
        for (size_t i = 0; i < block.operands.size(); ++i) {
            const auto& operand = block.operands[i];
            if (!cfg::asm_writes(operand.direction)) {
                continue;
            }
            numbers[i] = static_cast<unsigned>(outputs.size());
            auto constraint = operand.reg.kind != AsmRegisterClass::None
                                  ? asm_register(operand.reg, values[i])
                                  : std::string(classes[i] == AsmRegisterClass::General
                                                    ? (low_byte[i] ? "q" : "r")
                                                : x86 ? "x"
                                                      : "w");
            outputs.push_back(
                ((operand.direction == cfg::AsmDirection::Out ||
                  (structured_x86 && operand.direction == cfg::AsmDirection::InOut)) &&
                         operand.reg.kind == AsmRegisterClass::None
                     ? "=&"
                     : "=") +
                constraint);
            output_machine.push_back(machine(values[i], classes[i]));
        }
        // A scratch register is an early-clobber output nobody reads: the allocator keeps
        // it apart from every input and the value left in it is dropped.
        for (size_t i = 0; i < block.operands.size(); ++i) {
            if (block.operands[i].direction != cfg::AsmDirection::Scratch) {
                continue;
            }
            numbers[i] = static_cast<unsigned>(outputs.size());
            bool general = classes[i] == AsmRegisterClass::General;
            outputs.push_back(general ? (low_byte[i] ? "=&q" : "=&r") : x86 ? "=&x" : "=&w");
            output_machine.push_back(
                general ? static_cast<llvm::Type*>(word_type)
                        : llvm::FixedVectorType::get(builder_.getInt8Ty(),
                                                     block.operands[i].wide ? 32 : 16));
        }
        // vzeroupper invalidates the upper lanes of *every* YMM register.
        // Reserve all unused vector slots and tie inputs to discarded outputs
        // so LLVM cannot keep a wide value live across the block in any slot.
        bool clears_upper =
            structured_x86 &&
            std::any_of(block.steps.begin(), block.steps.end(), [](const auto& step) {
                return cfg::x86_instructions[step.opcode].form == cfg::X86Form::ClearUpper;
            });
        auto vector_clobbers = block.vector_clobbers;
        if (clears_upper) {
            auto free = 16u - cfg::asm_register_demand(block, classes).vector;
            for (unsigned n = 0; n < 16 && free; ++n) {
                if (!(vector_clobbers & (1u << n))) {
                    vector_clobbers |= 1u << n;
                    --free;
                }
            }
            for (size_t i = 0; i < block.operands.size(); ++i) {
                if (classes[i] == AsmRegisterClass::Vector &&
                    block.operands[i].direction == cfg::AsmDirection::In) {
                    numbers[i] = static_cast<unsigned>(outputs.size());
                    outputs.push_back("=&x");
                    output_machine.push_back(machine(values[i], classes[i]));
                }
            }
        }
        std::vector<std::string> clobbers;
        for (unsigned n = 0; n < 32; ++n) {
            auto bit = 1u << n;
            if ((block.general_clobbers & bit) && !(general_uses & bit)) {
                if (general_inputs & bit) {
                    outputs.push_back("={" + register_name(AsmRegisterClass::General, n) + "}");
                    output_machine.push_back(word_type);
                } else {
                    clobbers.push_back("~{" + register_name(AsmRegisterClass::General, n) + "}");
                }
            }
            if ((vector_clobbers & bit) && !(vector_uses & bit)) {
                if (vector_inputs & bit) {
                    outputs.push_back("={" + register_name(AsmRegisterClass::Vector, n) + "}");
                    output_machine.push_back(
                        llvm::FixedVectorType::get(builder_.getInt8Ty(), avx ? 32 : 16));
                } else {
                    clobbers.push_back("~{" + register_name(AsmRegisterClass::Vector, n) + "}");
                }
            }
        }
        if (!block.has(cfg::AsmPreservesFlags)) {
            clobbers.push_back(x86 ? "~{flags}" : "~{nzcv}");
        }
        // The call's memory attributes inform IR passes; machine code orders memory around
        // an inline asm only when it clobbers memory (otherwise a load may move above it).
        if (!block.has(cfg::AsmNoMemory)) {
            clobbers.push_back("~{memory}");
        }
        input = 0;
        auto operand_number = static_cast<unsigned>(outputs.size());
        for (size_t i = 0; i < block.operands.size(); ++i) {
            const auto& operand = block.operands[i];
            if (!cfg::asm_reads(operand.direction)) {
                continue;
            }
            auto local = in.operands[input++];
            if (operand.direction == cfg::AsmDirection::Sym) {
                mir::FunctionId callee;
                for (const auto& other : function_->blocks) {
                    for (const auto& defining : other.instructions) {
                        if (defining.result == local && defining.op == mir::Op::FunctionAddress) {
                            callee = defining.callee;
                        }
                    }
                }
                numbers[i] = operand_number++;
                inputs.push_back(x86 ? "s" : "S");
                arguments.push_back(declared(callee.value));
                input_machine.push_back(builder_.getPtrTy());
                continue;
            }
            auto argument = value(local);
            if (classes[i] == AsmRegisterClass::General) {
                if (source_.types[values[i]].kind == mir::TypeKind::Pointer) {
                    argument = builder_.CreatePtrToInt(argument, word_type);
                } else if (source_.types[values[i]].kind == mir::TypeKind::Span) {
                    // A span enters as the address of its first element.
                    argument = builder_.CreatePtrToInt(builder_.CreateExtractValue(argument, 0),
                                                       word_type);
                } else if (source_.types.numeric(values[i]).bits < word_bits) {
                    argument = source_.types.numeric(values[i]).is_signed
                                   ? builder_.CreateSExt(argument, word_type)
                                   : builder_.CreateZExt(argument, word_type);
                }
            } else if (auto reg = machine(values[i], classes[i]);
                       structured_x86 && reg != argument->getType()) {
                auto bits = source_.types.layout(values[i], source_.target)->size * 8;
                auto low = builder_.CreateBitCast(argument, builder_.getIntNTy(bits));
                argument =
                    builder_.CreateBitCast(builder_.CreateZExt(low, builder_.getIntNTy(128)), reg);
            }
            if (operand.direction == cfg::AsmDirection::InOut ||
                (clears_upper && classes[i] == AsmRegisterClass::Vector)) {
                inputs.push_back(std::to_string(numbers[i]));
                ++operand_number;
            } else {
                numbers[i] = operand_number++;
                inputs.push_back(operand.reg.kind != AsmRegisterClass::None
                                     ? asm_register(operand.reg, values[i])
                                     : std::string(classes[i] == AsmRegisterClass::General
                                                       ? (low_byte[i] ? "q" : "r")
                                                   : x86 ? "x"
                                                         : "w"));
            }
            arguments.push_back(argument);
            input_machine.push_back(argument->getType());
        }
        std::string constraints;
        for (const auto* list : {&outputs, &inputs, &clobbers}) {
            for (const auto& constraint : *list) {
                constraints += (constraints.empty() ? "" : ",") + constraint;
            }
        }
        std::string text;
        std::vector<llvm::Metadata*> cookies;
        AsmLine line{&block, {}, 0, 0, 0};
        auto finish_line = [&](uint32_t end) {
            line.end = end;
            asm_lines_.push_back(line);
            cookies.push_back(llvm::ConstantAsMetadata::get(builder_.getInt64(asm_lines_.size())));
            line = AsmLine{&block, {}, end + 1, 0, line.index + 1};
        };
        for (const auto& segment : block.segments) {
            if (segment.operand == cfg::asm_no_operand) {
                uint32_t offset = segment.offset;
                std::string piece;
                for (char c : segment.text) {
                    if (c == '\n') {
                        line.pieces.push_back(
                            {piece, false, offset - static_cast<uint32_t>(piece.size())});
                        piece.clear();
                        text += '\n';
                        finish_line(offset);
                        ++offset;
                        continue;
                    }
                    // A structured Intel label needs a unique symbol for each inlining.
                    // Numeric backward references can parse as binary literals.
                    if (c == '$' && x86 && !block.line_spans.empty()) {
                        text += "${:uid}_";
                    } else {
                        text += c == '$' ? "$$" : std::string(1, c);
                    }
                    piece += c;
                    ++offset;
                }
                line.pieces.push_back({piece, false, offset - static_cast<uint32_t>(piece.size())});
                continue;
            }
            const auto& operand = block.operands[segment.operand];
            char modifier =
                segment.modifier                              ? segment.modifier
                : operand.direction == cfg::AsmDirection::Sym ? 'c'
                : operand.direction == cfg::AsmDirection::Scratch
                    ? asm_scratch_modifier(operand.scratch)
                    : asm_default_modifier(values[segment.operand], classes[segment.operand]);
            // 'v' asks for the whole vector register, which LLVM prints with no modifier.
            if (!x86 && modifier == 'v') {
                modifier = 0;
            }
            // LLVM calls the x86 32-bit register view 'k'; Yugo spells it 'd'.
            if (x86 && modifier == 'd') {
                modifier = 'k';
            }
            if (x86 && modifier == 'y') {
                modifier = 't';
            }
            text += "${" + std::to_string(numbers[segment.operand]);
            if (modifier) {
                text += ':';
                text += modifier;
            }
            text += '}';
            line.pieces.push_back({"", true, segment.offset});
        }
        uint32_t last = 0;
        for (const auto& segment : block.segments) {
            last = std::max<uint32_t>(last, segment.offset +
                                                static_cast<uint32_t>(segment.text.size()) + 1);
        }
        finish_line(last);
        if (machine_annotations_ && function_ == machine_root_) {
            // LLVM substitutes the allocated registers into symbol names. The
            // assembler resolves each difference after instruction encoding.
            const auto prefix = ".set yugo_machine_" + std::to_string(in.integer) + "_";
            const auto location =
                ", . - " + std::string(source_.target.os == OperatingSystem::MacOS ? "_" : "") +
                function_->symbol + "\n";
            // A block can be duplicated during optimization. Leave one
            // distinct marker per expansion so export can reject ambiguity.
            auto before = prefix + "instance_${:uid}" + location + prefix + "begin" + location;
            for (size_t i = 0; i < numbers.size(); ++i) {
                before += prefix + std::to_string(i) + "_${" + std::to_string(numbers[i]) + ":x}" +
                          location;
            }
            text = before + text + "\n" + prefix + "end" + location;
        }
        llvm::Type* result_machine = output_machine.empty() ? builder_.getVoidTy()
                                     : output_machine.size() == 1
                                         ? output_machine[0]
                                         : llvm::StructType::get(context_, output_machine);
        auto signature = llvm::FunctionType::get(result_machine, input_machine, false);
        if (auto error = llvm::InlineAsm::verify(signature, constraints)) {
            diagnostics_.error("E0902", in.span,
                               "invalid inline assembly constraints '" + constraints +
                                   "': " + llvm::toString(std::move(error)));
            return output_count ? llvm::PoisonValue::get(type(result_type)) : nullptr;
        }
        bool pure = block.has(cfg::AsmPure);
        auto assembly =
            llvm::InlineAsm::get(signature, text, constraints, !pure, x86 && !block.naked,
                                 x86 ? llvm::InlineAsm::AD_Intel : llvm::InlineAsm::AD_ATT, false);
        if (x86 && !block.naked) {
            builder_.GetInsertBlock()->getParent()->addFnAttr(llvm::Attribute::NoRedZone);
        }
        auto call = builder_.CreateCall(signature, assembly, arguments);
        call->addFnAttr(llvm::Attribute::NoUnwind);
        auto inaccessible = llvm::MemoryEffects::inaccessibleMemOnly();
        if (block.has(cfg::AsmNoMemory)) {
            call->setMemoryEffects(pure ? llvm::MemoryEffects::none() : inaccessible);
        } else if (block.has(cfg::AsmReadonly)) {
            call->setMemoryEffects(pure ? llvm::MemoryEffects::readOnly()
                                        : llvm::MemoryEffects::readOnly() | inaccessible);
        }
        if (block.has(cfg::AsmNoReturn)) {
            call->setDoesNotReturn();
        }
        call->setMetadata("srcloc", llvm::MDNode::get(context_, cookies));
        if (!output_count) {
            return nullptr;
        }
        std::vector<llvm::Value*> results;
        size_t machine_index = 0;
        for (size_t i = 0; i < block.operands.size(); ++i) {
            if (!cfg::asm_writes(block.operands[i].direction)) {
                continue;
            }
            llvm::Value* produced =
                output_machine.size() == 1
                    ? static_cast<llvm::Value*>(call)
                    : builder_.CreateExtractValue(call, static_cast<unsigned>(machine_index));
            ++machine_index;
            if (classes[i] == AsmRegisterClass::General) {
                if (source_.types[values[i]].kind == mir::TypeKind::Pointer) {
                    produced = builder_.CreateIntToPtr(produced, type(values[i]));
                } else if (source_.types.numeric(values[i]).bits < word_bits) {
                    produced = builder_.CreateTrunc(produced, type(values[i]));
                }
            } else if (structured_x86 && produced->getType() != type(values[i])) {
                auto bits = source_.types.layout(values[i], source_.target)->size * 8;
                auto full = builder_.CreateBitCast(produced, builder_.getIntNTy(128));
                produced = builder_.CreateBitCast(
                    builder_.CreateTrunc(full, builder_.getIntNTy(bits)), type(values[i]));
            }
            results.push_back(produced);
        }
        if (results.size() == 1) {
            return results[0];
        }
        llvm::Value* tuple = llvm::UndefValue::get(type(result_type));
        for (size_t i = 0; i < results.size(); ++i) {
            tuple = builder_.CreateInsertValue(tuple, results[i], field_element(result_type, i));
        }
        return tuple;
    }
    bool paired_input() const {
        if (!function_->coroutine) {
            return false;
        }
        auto policy = cfg::coroutine_policy(function_->coroutine->kind);
        return policy.context && policy.input;
    }
    void instruction(const mir::Instruction& in) {
        llvm::Value* result = nullptr;
        bool stored = false;
        auto result_type = in.result ? function_->locals[in.result.value].type : mir::TypeId{};
        switch (in.op) {
        case mir::Op::DynamicBorrow:
        case mir::Op::DynamicErase:
            if (in.op == mir::Op::DynamicErase) {
                witness_descriptor(in.witness);
            }
            result = dynamic_pair(value(in.operands[0]), witness_table(in.witness));
            break;
        case mir::Op::DynamicUpcast: {
            result = value(in.operands[0]);
            auto input_type = function_->locals[in.operands[0].value].type;
            auto from = source_.types.dynamic(source_.types.dynamic_payload(input_type)).interface;
            auto to = source_.types.dynamic(source_.types.dynamic_payload(result_type)).interface;
            if (from != to) {
                const auto& interface = source_.interfaces[from.value];
                auto index = std::find(interface.ancestors.begin(), interface.ancestors.end(), to) -
                             interface.ancestors.begin();
                auto table = builder_.CreateExtractValue(result, 1);
                auto slot = builder_.CreateGEP(builder_.getPtrTy(), table,
                                               builder_.getInt64(interface.methods.size() + index));
                result = builder_.CreateInsertValue(
                    result, builder_.CreateLoad(builder_.getPtrTy(), slot), 1);
            }
            break;
        }
        case mir::Op::OwnerExtract: {
            auto handle = value(in.operands[0]);
            auto owner = source_.types.owner(function_->locals[in.operands[0].value].type);
            auto payload = owner_payload(owner.element, handle);
            result = builder_.CreateLoad(type(result_type), payload);
            unique_free(handle, owner_type_global(owner.element));
            break;
        }
        case mir::Op::CallableConsume:
        case mir::Op::DynamicCall: {
            const auto& signature = source_.functions[in.callee.value];
            auto receiver = value(in.operands[0]);
            auto table = builder_.CreateExtractValue(receiver, 1);
            auto slot = builder_.CreateGEP(builder_.getPtrTy(), table,
                                           builder_.getInt64(signature.dynamic_slot.value));
            auto target = builder_.CreateLoad(builder_.getPtrTy(), slot);
            auto parameters = signature.parameters;
            parameters[0].type = mir::builtin(mir::Builtin::Void);
            parameters[0].convention = mir::Convention::Borrowing;
            auto plan = abi_signature(signature.result, parameters);
            // The opaque receiver stands for whatever the requirement takes, a mutating one
            // included: it makes no promise (the concrete witness's own declaration does).
            plan.parameters[0].exclusive = plan.parameters[0].shared = false;
            std::vector<llvm::Value*> arguments{builder_.CreateExtractValue(receiver, 0)};
            for (auto argument : call_arguments(plan, std::span(in.operands).subspan(1), 1)) {
                arguments.push_back(argument);
            }
            auto destination = call_destination(plan, in);
            result = abi_call(plan, target, arguments, destination);
            stored = destination != nullptr;
            break;
        }
        case mir::Op::Raw:
            stored = raw_in_storage(in);
            if (!stored) {
                result = raw_instruction(in, result_type);
            }
            break;
        case mir::Op::Constant:
            if (source_.types[result_type].kind == mir::TypeKind::String) {
                const auto& bytes = source_.constant_text(in);
                llvm::Constant* pointer;
                if (in.blob) {
                    auto [entry, inserted] = blob_strings_.try_emplace(in.blob.value, nullptr);
                    if (inserted) {
                        entry->second = builder_.CreateGlobalString(bytes);
                    }
                    pointer = entry->second;
                } else {
                    pointer = builder_.CreateGlobalString(bytes);
                }
                result = llvm::ConstantStruct::get(llvm::cast<llvm::StructType>(type(result_type)),
                                                   {pointer, word_constant(bytes.size())});
            } else if (type(result_type)->isPointerTy()) {
                result = llvm::ConstantPointerNull::get(builder_.getPtrTy());
            } else if (brain_bits(result_type)) {
                result =
                    builder_.getInt16(cfg::float_to_bits(in.floating, cfg::FloatFormat::BFloat16));
            } else if (source_.types.floating(result_type)) {
                // From the bits: NaN payloads, signalling ones included, are kept.
                auto format = cfg::float_format_of(source_.types, result_type);
                auto bits = cfg::float_to_bits(in.floating, format);
                const auto& semantics =
                    format == cfg::FloatFormat::Binary16   ? llvm::APFloat::IEEEhalf()
                    : format == cfg::FloatFormat::BFloat16 ? llvm::APFloat::BFloat()
                    : format == cfg::FloatFormat::Binary32 ? llvm::APFloat::IEEEsingle()
                                                           : llvm::APFloat::IEEEdouble();
                result = llvm::ConstantFP::get(
                    context_,
                    llvm::APFloat(semantics, llvm::APInt(cfg::float_layout(format).bits, bits)));
            } else {
                result = llvm::ConstantInt::get(type(result_type), in.integer);
            }
            break;
        case mir::Op::Load:
        case mir::Op::Move: {
            auto pointer = address(in.place, in.span);
            auto access = mir::c_place_access(source_, *function_, in.place);
            if (in.op == mir::Op::Move && homes_[in.result.value].moved) {
                stored = true;
            } else if (source_.types[result_type].kind == mir::TypeKind::Coroutine) {
                copy_frame(locals_[in.result.value], pointer, result_type);
                stored = true;
            } else if (large(result_type) && !ssa_locals_[in.result.value] &&
                       !access.field.bitfield && !access.field.volatile_access) {
                copy_value(locals_[in.result.value], pointer, result_type, access.alignment);
                stored = true;
            } else if (bool_lane(in.place)) {
                auto byte =
                    builder_.CreateAlignedLoad(builder_.getInt8Ty(), pointer, llvm::Align(1));
                result = builder_.CreateICmpNE(byte, builder_.getInt8(0));
            } else {
                result = c_load(pointer, result_type, access);
            }
            if (in.op == mir::Op::Move) {
                mark_live(in.place.base.local(), false);
            } else if (source_.types.needs_drop(result_type)) {
                builder_.CreateCall(lifetime_function(result_type, true), {pointer});
            }
            break;
        }
        case mir::Op::Drop: {
            uint32_t first = 0, count = 0;
            if (out_slots_of(in.place, first, count)) {
                for (uint32_t s = first + count; s-- > first;) {
                    out_drop(in.place.base.local(), s, in.span);
                }
            } else {
                drop_local(in.place.base.local());
            }
            break;
        }
        case mir::Op::GlobalInit: {
            auto g = in.place.base.value;
            builder_.CreateStore(value(in.operands[0]), global(g));
            auto publish = builder_.CreateStore(builder_.getInt8(1), global_ready_[g]);
            publish->setAtomic(llvm::AtomicOrdering::Release);
            break;
        }
        case mir::Op::Store: {
            auto pointer = address(in.place, in.span);
            auto destination_type = mir::place_type(source_, *function_, in.place);
            auto access = mir::c_place_access(source_, *function_, in.place);
            bool frame = source_.types[destination_type].kind == mir::TypeKind::Coroutine;
            bool bytes = !frame && large(destination_type) && !ssa_locals_[in.operands[0].value] &&
                         !access.field.bitfield && !access.field.volatile_access;
            auto incoming = frame || bytes ? nullptr : value(in.operands[0]);
            uint32_t first = 0, count = 0;
            bool slots = out_slots_of(in.place, first, count);
            if (slots) {
                for (uint32_t s = first + count; !in.initializing && s-- > first;) {
                    out_drop(in.place.base.local(), s, in.span);
                }
                out_mark(in.place.base.local(), first, count);
            } else if (in.place.base.is_local() && in.place.projections.empty() &&
                       live_[in.place.base.value]) {
                drop_local(in.place.base.local());
                mark_live(in.place.base.local(), true);
            } else if (source_.types.needs_drop(destination_type)) {
                builder_.CreateCall(drop_function(destination_type), {pointer});
            }
            const auto& home = homes_[in.operands[0].value];
            bool built = in.initializing && home.owner == in.place.base.local() &&
                         (home.moved ? in.place.projections.empty()
                                     : !in.place.projections.empty() &&
                                           home.field == in.place.projections[0].field);
            if (built) {
            } else if (frame) {
                copy_frame(pointer, locals_[in.operands[0].value], destination_type);
            } else if (bytes) {
                copy_value(pointer, locals_[in.operands[0].value], destination_type,
                           access.alignment);
            } else if (bool_lane(in.place)) {
                builder_.CreateAlignedStore(builder_.CreateZExt(incoming, builder_.getInt8Ty()),
                                            pointer, llvm::Align(1));
            } else {
                c_store(pointer, destination_type, incoming, access);
            }
            break;
        }
        case mir::Op::Address:
            result = source_.types.dynamic_payload(result_type) ? dynamic_address(in.place, in.span)
                                                                : address(in.place, in.span);
            break;
        case mir::Op::OutAddress:
            result = address(in.place, in.span);
            break;
        case mir::Op::OutCommit: {
            uint32_t first = 0, count = 0;
            if (out_slots_of(in.place, first, count)) {
                out_mark(in.place.base.local(), first, count);
            } else if (in.place.base.is_local() && in.place.projections.empty()) {
                mark_live(in.place.base.local(), true);
            }
            break;
        }
        case mir::Op::Unary: {
            auto operand = value(in.operands[0]);
            if (in.unary == mir::Unary::Not || in.unary == mir::Unary::Complement) {
                result = builder_.CreateNot(operand);
            } else if (narrow_float(result_type)) {
                result = sign_bits(operand, builder_.getInt16(0x8000), nullptr);
            } else if (source_.types.floating(result_type)) {
                result = builder_.CreateFNeg(operand);
            } else {
                auto subtraction = in;
                subtraction.binary = mir::Binary::Subtract;
                result = integer_binary(subtraction, result_type,
                                        llvm::ConstantInt::get(type(result_type), 0), operand);
            }
            break;
        }
        case mir::Op::Binary:
            result = binary(in, function_->locals[in.operands[0].value].type, value(in.operands[0]),
                            value(in.operands[1]));
            break;
        case mir::Op::LaneUnary:
        case mir::Op::LaneBinary: {
            auto vector = llvm::cast<llvm::FixedVectorType>(type(result_type));
            auto lane =
                source_.types.array(source_.types.record(result_type).fields[0].type).element;
            auto operand = [&](size_t i) {
                auto v = value(in.operands[i]);
                return function_->locals[in.operands[i].value].type == result_type
                           ? v
                           : builder_.CreateVectorSplat(vector->getNumElements(), v);
            };
            if (in.op == mir::Op::LaneBinary) {
                result = binary(in, lane, operand(0), operand(1));
            } else if (in.unary == mir::Unary::Complement) {
                result = builder_.CreateNot(operand(0));
            } else if (brain_bits(lane)) {
                result = builder_.CreateXor(operand(0), llvm::ConstantInt::get(vector, 0x8000));
            } else if (source_.types.floating(lane)) {
                result = builder_.CreateFNeg(operand(0));
            } else {
                result = builder_.CreateNeg(operand(0));
            }
            break;
        }
        case mir::Op::Cast:
            result = cast(in, function_->locals[in.operands[0].value].type, result_type,
                          value(in.operands[0]));
            break;
        case mir::Op::ArrayRepeat: {
            auto array = source_.types.array(result_type);
            auto operand = in.operands[0];
            auto seed =
                large(array.element) && !ssa_locals_[operand.value] ? nullptr : value(operand);
            auto destination = locals_[in.result.value];
            // A SIMD repeat is a scalar array followed by a vector constructor.
            // Keep short numeric repeats in registers before loop idiom recognition
            // can turn their initialization into a pattern-fill library call.
            if (source_.target.simd && seed && array.count >= 2 && array.count <= 16 &&
                (source_.types.integer(array.element) || source_.types.floating(array.element) ||
                 array.element == mir::builtin(mir::Builtin::Bool))) {
                auto layout = *layouts_.layout(result_type);
                if (layout.size <= 64) {
                    if (seed->getType()->isIntegerTy(1)) {
                        seed = builder_.CreateZExt(seed, builder_.getInt8Ty());
                    }
                    auto splat =
                        builder_.CreateVectorSplat(static_cast<unsigned>(array.count), seed);
                    builder_.CreateAlignedStore(splat, destination, llvm::Align(layout.alignment));
                    stored = true;
                    break;
                }
            }
            auto entry = builder_.GetInsertBlock();
            auto function = entry->getParent();
            auto test = llvm::BasicBlock::Create(context_, "repeat.test", function);
            auto body = llvm::BasicBlock::Create(context_, "repeat.element", function);
            auto end = llvm::BasicBlock::Create(context_, "repeat.end", function);
            builder_.CreateBr(test);
            builder_.SetInsertPoint(test);
            auto index = builder_.CreatePHI(builder_.getInt64Ty(), 2);
            index->addIncoming(builder_.getInt64(0), entry);
            builder_.CreateCondBr(builder_.CreateICmpULT(index, builder_.getInt64(array.count)),
                                  body, end);
            builder_.SetInsertPoint(body);
            auto address = builder_.CreateInBoundsGEP(type(result_type), destination,
                                                      {builder_.getInt64(0), index});
            if (seed) {
                builder_.CreateStore(seed, address);
            } else {
                copy_value(address, locals_[operand.value], array.element);
            }
            if (source_.types.needs_drop(array.element)) {
                builder_.CreateCall(lifetime_function(array.element, true), {address});
            }
            auto next = builder_.CreateAdd(index, builder_.getInt64(1));
            index->addIncoming(next, builder_.GetInsertBlock());
            builder_.CreateBr(test);
            builder_.SetInsertPoint(end);
            stored = true;
            break;
        }
        case mir::Op::Construct:
            if (source_.types[result_type].kind == mir::TypeKind::Record &&
                source_.types.record(result_type).column_view && in.operands.size() > 1) {
                auto count = builder_.CreateExtractValue(value(in.operands[0]), 1);
                llvm::Value* mismatch = builder_.getFalse();
                for (size_t i = 1; i < in.operands.size(); ++i) {
                    auto length = builder_.CreateExtractValue(value(in.operands[i]), 1);
                    mismatch = builder_.CreateOr(mismatch, builder_.CreateICmpNE(length, count));
                }
                guard(mismatch, in.span, YUGO_TRAP_STATE, "inconsistent column view lengths");
            }
            if (source_.types[result_type].kind == mir::TypeKind::Record &&
                source_.types.record(result_type).c_layout.explicit_layout) {
                auto pointer = locals_[in.result.value];
                const auto& record = source_.types.record(result_type);
                for (size_t i = 0; i < in.operands.size(); ++i) {
                    auto index = record.union_layout ? in.variant : i;
                    const auto& field = record.fields[index];
                    auto destination = builder_.CreateGEP(builder_.getInt8Ty(), pointer,
                                                          builder_.getInt64(field.c_layout.offset));
                    c_store(destination, field.type, value(in.operands[i]), {1, field.c_layout});
                }
                result = builder_.CreateLoad(type(result_type), pointer);
                break;
            }
            if (bool_vector(result_type)) {
                auto lanes_type = source_.types.record(result_type).fields[0].type;
                auto count = source_.types.array(lanes_type).count;
                bool in_memory = large(lanes_type) && !ssa_locals_[in.operands[0].value];
                llvm::Value* lanes = in_memory ? nullptr : value(in.operands[0]);
                llvm::Value* vector = llvm::PoisonValue::get(type(result_type));
                for (uint64_t i = 0; i < count; ++i) {
                    llvm::Value* lane =
                        in_memory ? static_cast<llvm::Value*>(builder_.CreateLoad(
                                        builder_.getInt1Ty(),
                                        builder_.CreateConstInBoundsGEP2_64(
                                            type(lanes_type), locals_[in.operands[0].value], 0, i)))
                                  : builder_.CreateExtractValue(lanes, static_cast<unsigned>(i));
                    vector = builder_.CreateInsertElement(
                        vector, builder_.CreateZExt(lane, builder_.getInt8Ty()), i);
                }
                result = vector;
                break;
            }
            if (source_.types[result_type].kind == mir::TypeKind::Record &&
                (source_.types.record(result_type).union_layout ||
                 source_.types.record(result_type).simd)) {
                auto pointer = locals_[in.result.value];
                builder_.CreateStore(value(in.operands[0]), pointer);
                result = builder_.CreateLoad(type(result_type), pointer);
                break;
            }
            if (large(result_type) && !ssa_locals_[in.result.value]) {
                auto pointer = locals_[in.result.value];
                bool array = source_.types[result_type].kind == mir::TypeKind::Array;
                // Use a constant image for wide literals to avoid scalar-store expansion in SLP
                // and SelectionDAG. Only computed SSA constants preserve evaluation order.
                std::vector<llvm::Constant*> constants;
                if (source_.target.has_runtime()) {
                    for (auto operand : in.operands) {
                        auto* constant =
                            ssa_locals_[operand.value]
                                ? llvm::dyn_cast_or_null<llvm::Constant>(ssa_values_[operand.value])
                                : nullptr;
                        if (!constant) {
                            break;
                        }
                        constants.push_back(constant);
                    }
                }
                if (constants.size() == in.operands.size() && !constants.empty()) {
                    llvm::Constant* initializer = nullptr;
                    if (array) {
                        initializer = llvm::ConstantArray::get(
                            llvm::cast<llvm::ArrayType>(type(result_type)), constants);
                    } else {
                        auto structure = llvm::cast<llvm::StructType>(type(result_type));
                        std::vector<llvm::Constant*> elements;
                        for (auto index : layouts_.field_order(result_type)) {
                            elements.push_back(constants[index]);
                        }
                        for (auto i = elements.size(); i < structure->getNumElements(); ++i) {
                            elements.push_back(
                                llvm::Constant::getNullValue(structure->getElementType(i)));
                        }
                        initializer = llvm::ConstantStruct::get(structure, elements);
                    }
                    auto* image = new llvm::GlobalVariable(module_, type(result_type), true,
                                                           llvm::GlobalValue::PrivateLinkage,
                                                           initializer, "yugo.constant");
                    image->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
                    image->setAlignment(llvm::Align(layouts_.layout(result_type)->alignment));
                    copy_value(pointer, image, result_type);
                    stored = true;
                    break;
                }
                for (size_t i = 0; i < in.operands.size(); ++i) {
                    auto field = array ? builder_.CreateInBoundsGEP(
                                             type(result_type), pointer,
                                             {builder_.getInt64(0), builder_.getInt64(i)})
                                       : builder_.CreateStructGEP(type(result_type), pointer,
                                                                  field_element(result_type, i));
                    store_local(field, in.operands[i],
                                function_->locals[in.operands[i].value].type);
                }
                stored = true;
                break;
            }
            result = llvm::UndefValue::get(type(result_type));
            for (size_t i = 0; i < in.operands.size(); ++i) {
                result = builder_.CreateInsertValue(result, value(in.operands[i]),
                                                    field_element(result_type, i));
            }
            break;
        case mir::Op::Variant: {
            if (const auto& data = source_.types.enumeration(result_type); data.representation) {
                result = llvm::ConstantInt::get(type(result_type), data.raw_values[in.variant]);
                break;
            }
            if (large(result_type) && !ssa_locals_[in.result.value]) {
                auto destination = locals_[in.result.value];
                auto payload_type =
                    source_.types.enumeration(result_type).variants[in.variant].payload;
                store_case(result_type, destination, in.variant);
                auto payload = payload_address(result_type, destination);
                for (size_t i = 0; i < in.operands.size(); ++i) {
                    store_local(builder_.CreateStructGEP(type(payload_type), payload,
                                                         field_element(payload_type, i)),
                                in.operands[i], function_->locals[in.operands[i].value].type);
                }
                stored = true;
                break;
            }
            auto payload_type = source_.types.enumeration(result_type).variants[in.variant].payload;
            llvm::Value* payload = llvm::UndefValue::get(type(payload_type));
            for (size_t i = 0; i < in.operands.size(); ++i) {
                payload = builder_.CreateInsertValue(payload, value(in.operands[i]),
                                                     field_element(payload_type, i));
            }
            auto destination = locals_[in.result.value];
            builder_.CreateStore(llvm::Constant::getNullValue(type(result_type)), destination);
            store_case(result_type, destination, in.variant);
            builder_.CreateStore(payload, payload_address(result_type, destination));
            result = builder_.CreateLoad(type(result_type), destination);
            break;
        }
        case mir::Op::Tag: {
            auto enum_type = function_->locals[in.operands[0].value].type;
            if (enum_shape(enum_type).kind != cfg::EnumShape::Kind::Represented &&
                large(enum_type) && !ssa_locals_[in.operands[0].value]) {
                result = stored_case(enum_type, locals_[in.operands[0].value]);
            } else {
                result = value_case(enum_type, value(in.operands[0]));
            }
            break;
        }
        case mir::Op::PlaceTag: {
            // Only the case's storage is read.
            auto enum_type = mir::place_type(source_, *function_, in.place);
            result = stored_case(enum_type, address(in.place, in.span));
            break;
        }
        case mir::Op::ExtractPayload: {
            auto operand = in.operands[0];
            auto enum_type = function_->locals[operand.value].type;
            bool represented = enum_shape(enum_type).kind == cfg::EnumShape::Kind::Represented;
            bool in_storage = !represented && large(enum_type) && !ssa_locals_[operand.value];
            auto tag = in_storage ? stored_case(enum_type, locals_[operand.value])
                                  : value_case(enum_type, value(operand));
            guard(builder_.CreateICmpNE(tag, builder_.getInt32(in.variant)), in.span,
                  YUGO_TRAP_ENUM_PAYLOAD, "invalid enum payload access");
            if (represented) {
                result = llvm::Constant::getNullValue(type(result_type));
                break;
            }
            auto pointer = payload_address(enum_type, locals_[operand.value]);
            if (large(result_type)) {
                copy_value(locals_[in.result.value], pointer, result_type);
                stored = true;
                break;
            }
            result = builder_.CreateLoad(type(result_type), pointer);
            break;
        }
        case mir::Op::Unpack: {
            auto source = in.operands[0];
            std::vector<llvm::Value*> fields;
            for (size_t i = 0; i < in.outputs.size(); ++i) {
                auto output = in.outputs[i];
                auto output_type = function_->locals[output.value].type;
                mir::Place field{source,
                                 {{mir::ProjectionKind::Field, static_cast<uint32_t>(i), {}}}};
                auto pointer = address(field, in.span);
                fields.push_back(
                    large(output_type) ? pointer : builder_.CreateLoad(type(output_type), pointer));
            }
            for (size_t i = 0; i < in.outputs.size(); ++i) {
                auto output = in.outputs[i];
                auto output_type = function_->locals[output.value].type;
                drop_local(output);
                if (large(output_type)) {
                    copy_value(locals_[output.value], fields[i], output_type);
                } else {
                    builder_.CreateStore(fields[i], locals_[output.value]);
                }
                mark_live(output, true);
            }
            break;
        }
        case mir::Op::Call: {
            if (source_.functions[in.callee.value].coroutine) {
                frame_init(in);
                stored = true;
                break;
            }
            const auto& callee = source_.functions[in.callee.value];
            auto plan =
                abi_signature(callee.result, callee.parameters, callee.variadic, callee.stdcall);
            for (size_t i = callee.parameters.size(); i < in.operands.size(); ++i) {
                append_variadic(plan, function_->locals[in.operands[i].value].type);
            }
            if (in.tail) {
                tail_call(plan, declared(in.callee.value), in.operands);
                return;
            }
            auto destination = call_destination(plan, in);
            result = abi_call(plan, declared(in.callee.value), call_arguments(plan, in.operands),
                              destination);
            stored = destination != nullptr;
            break;
        }
        case mir::Op::FunctionAddress:
            result = declared(in.callee.value);
            break;
        case mir::Op::KernelReference:
            result =
                builder_.CreateInsertValue(llvm::UndefValue::get(type(result_type)),
                                           builder_.getInt32(static_cast<uint32_t>(in.integer)), 0);
            break;
        case mir::Op::IndirectCall: {
            auto callable = in.operands[0];
            auto signature = source_.types.function(function_->locals[callable.value].type);
            std::vector<mir::Parameter> parameters;
            for (size_t i = 0; i < signature.parameters.size(); ++i) {
                parameters.push_back({"", "_", signature.parameters[i], signature.convention(i)});
            }
            auto plan =
                abi_signature(signature.result, parameters, signature.variadic, signature.stdcall);
            for (size_t i = signature.parameters.size() + 1; i < in.operands.size(); ++i) {
                append_variadic(plan, function_->locals[in.operands[i].value].type);
            }
            auto target = value(callable);
            guard(
                builder_.CreateICmpEQ(target, llvm::ConstantPointerNull::get(builder_.getPtrTy())),
                in.span, YUGO_TRAP_NULL_POINTER, "null function pointer");
            if (in.tail) {
                tail_call(plan, target, std::span(in.operands).subspan(1));
                return;
            }
            auto destination = call_destination(plan, in);
            result = abi_call(plan, target, call_arguments(plan, std::span(in.operands).subspan(1)),
                              destination);
            stored = destination != nullptr;
            break;
        }
        case mir::Op::GuardAcquire: {
            auto tuple = source_.types.enumeration(result_type).variants[1].payload;
            auto guarded = source_.types.record(tuple).fields[0].type;
            auto kind = source_.types.guard(guarded).kind;
            auto handle = builder_.CreateLoad(builder_.getPtrTy(), value(in.operands[0]));
            llvm::Value* acquired;
            if (kind == mir::GuardKind::Mutex) {
                acquired = runtime("_yugo_rt_mutex_acquire", builder_.getInt8Ty(),
                                   {handle, builder_.getInt8(in.checked)});
            } else {
                acquired = runtime("_yugo_rt_" + guard_family(kind) + "_acquire",
                                   builder_.getInt8Ty(), {handle});
            }
            auto destination = locals_[in.result.value];
            builder_.CreateStore(llvm::Constant::getNullValue(type(result_type)), destination);
            // The handle is stored on failure too; the case, computed, comes after it.
            builder_.CreateStore(handle, payload_address(result_type, destination));
            store_case(result_type, destination,
                       builder_.CreateZExt(acquired, builder_.getInt32Ty()));
            result = builder_.CreateLoad(type(result_type), destination);
            break;
        }
        case mir::Op::ArenaCreate: {
            auto handle = runtime("_yugo_rt_arena_create", builder_.getPtrTy(),
                                  {wide_count(value(in.operands[0]))});
            auto destination = locals_[in.result.value];
            builder_.CreateStore(llvm::Constant::getNullValue(type(result_type)), destination);
            builder_.CreateStore(handle, payload_address(result_type, destination));
            store_case(
                result_type, destination,
                builder_.CreateZExt(builder_.CreateIsNotNull(handle), builder_.getInt32Ty()));
            result = builder_.CreateLoad(type(result_type), destination);
            break;
        }
        case mir::Op::ArenaAllocator:
            result = builder_.CreateLoad(builder_.getPtrTy(), value(in.operands[0]));
            runtime("_yugo_rt_allocator_retain", builder_.getVoidTy(), {result});
            break;
        case mir::Op::ArenaReset:
            result = runtime("_yugo_rt_arena_reset", builder_.getInt8Ty(),
                             {builder_.CreateLoad(builder_.getPtrTy(), value(in.operands[0]))});
            result = builder_.CreateICmpNE(result, builder_.getInt8(0));
            break;
        case mir::Op::StorageAllocate:
        case mir::Op::StorageAllocateZeroed:
        case mir::Op::StorageCount:
        case mir::Op::StorageCapacity:
        case mir::Op::StorageAllocator:
        case mir::Op::StorageAppend:
        case mir::Op::StoragePop:
        case mir::Op::StoragePopFront:
        case mir::Op::StorageMove:
        case mir::Op::StorageTruncate:
        case mir::Op::StorageAppendBytes:
        case mir::Op::StorageExtendUninit:
        case mir::Op::StorageSpan:
            result = storage_operation(in, result_type);
            stored = result == nullptr;
            break;
        case mir::Op::SpanFromArray: {
            auto input_type = function_->locals[in.operands[0].value].type;
            auto array = source_.types.array(source_.types.pointer(input_type).element);
            result = llvm::UndefValue::get(type(result_type));
            result = builder_.CreateInsertValue(result, value(in.operands[0]), 0);
            result = builder_.CreateInsertValue(result, word_constant(array.count), 1);
            break;
        }
        case mir::Op::SpanSplit: {
            auto input_type = function_->locals[in.operands[0].value].type;
            auto descriptor = value(in.operands[0]);
            auto pointer = builder_.CreateExtractValue(descriptor, 0);
            auto count = builder_.CreateExtractValue(descriptor, 1);
            auto index = value(in.operands[1]);
            guard(builder_.CreateICmpUGT(index, count), in.span, YUGO_TRAP_BOUNDS,
                  "span split index out of bounds");
            auto first = builder_.CreateInsertValue(descriptor, index, 1);
            auto second = builder_.CreateInsertValue(
                descriptor,
                builder_.CreateGEP(type(source_.types.span(input_type).element), pointer, index),
                0);
            second = builder_.CreateInsertValue(second, builder_.CreateSub(count, index), 1);
            result = builder_.CreateInsertValue(llvm::UndefValue::get(type(result_type)), first,
                                                field_element(result_type, 0));
            result = builder_.CreateInsertValue(result, second, field_element(result_type, 1));
            break;
        }
        case mir::Op::SpanReadOnly:
            result = value(in.operands[0]);
            break;
        case mir::Op::SpanReborrow:
            result = span_descriptor(in.place, in.span);
            break;
        case mir::Op::SpanCount: {
            result = builder_.CreateExtractValue(span_descriptor(in.place, in.span), 1);
            break;
        }
        case mir::Op::SystemAllocator:
            result = system_allocator_record();
            break;
        case mir::Op::OwnerDowngrade:
            result = builder_.CreateLoad(type(result_type), value(in.operands[0]));
            {
                auto handle = source_.types.dynamic_payload(result_type)
                                  ? builder_.CreateExtractValue(result, 0)
                                  : result;
                auto kind = source_.types.owner(result_type).kind;
                if (inline_counts(kind)) {
                    inline_retain(handle, count_offset(kind), "_yugo_rt_weak_retain");
                } else {
                    runtime("_yugo_rt_weak_retain", builder_.getVoidTy(), {handle});
                }
            }
            break;
        case mir::Op::ThreadSpawn:
        case mir::Op::AllocatorCreate:
        case mir::Op::OwnerAllocate:
        case mir::Op::OwnerUpgrade:
        case mir::Op::OwnerShare:
        case mir::Op::OwnerTakeUnique:
            owner_operation(in, result_type);
            stored = true;
            break;
        case mir::Op::ThreadJoin:
            runtime("_yugo_rt_thread_join", builder_.getVoidTy(),
                    {value(in.operands[0]), locals_[in.result.value]});
            result = builder_.CreateLoad(type(result_type), locals_[in.result.value]);
            break;
        case mir::Op::GpuSubmit: {
            auto worker = in.operands[0];
            auto signature = source_.types.function(function_->locals[worker.value].type);
            std::vector<mir::Parameter> parameters;
            for (size_t i = 0; i < signature.parameters.size(); ++i) {
                parameters.push_back({"", "_", signature.parameters[i], signature.convention(i)});
            }
            auto target = value(worker);
            guard(builder_.CreateIsNull(target), in.span, YUGO_TRAP_NULL_POINTER,
                  "null GPU encoder function pointer");
            auto batch =
                runtime("_yugo_gpu_begin", builder_.getPtrTy(),
                        {builder_.CreateIntToPtr(value(in.operands[2]), builder_.getPtrTy())});
            auto plan = abi_signature(signature.result, parameters);
            auto encoder = call_arguments(plan, std::span(in.operands).subspan(1, 1));
            abi_call(plan, target,
                     {encoder[0], builder_.CreatePtrToInt(batch, builder_.getInt64Ty())});
            runtime("_yugo_gpu_commit", builder_.getVoidTy(), {batch});
            result = batch;
            break;
        }
        case mir::Op::GpuHandle:
            result = builder_.CreatePtrToInt(
                builder_.CreateLoad(builder_.getPtrTy(), value(in.operands[0])),
                builder_.getInt64Ty());
            break;
        case mir::Op::Trap: {
            auto message = value(in.operands[0]);
            if (!source_.target.has_runtime()) {
                auto bytes = builder_.CreatePtrToInt(builder_.CreateExtractValue(message, 0),
                                                     builder_.getInt64Ty());
                environment_trap(in.span, YUGO_TRAP_PANIC, YUGO_OPERANDS_BYTES, "", bytes,
                                 wide_count(builder_.CreateExtractValue(message, 1)));
                break;
            }
            auto position = sources_.position(in.span);
            auto file = in.span.file ? sources_.output_name(in.span.file) : "<unknown>";
            auto signature = llvm::FunctionType::get(builder_.getVoidTy(),
                                                     {builder_.getPtrTy(), builder_.getInt32Ty(),
                                                      builder_.getInt32Ty(), builder_.getPtrTy(),
                                                      builder_.getInt64Ty()},
                                                     false);
            builder_.CreateCall(
                trap_callee("_yugo_rt_trap_string", signature),
                {builder_.CreateGlobalString(file), builder_.getInt32(position.line),
                 builder_.getInt32(position.column), builder_.CreateExtractValue(message, 0),
                 wide_count(builder_.CreateExtractValue(message, 1))});
            break;
        }
        case mir::Op::CompileTimeQuery:
            // Structural MIR verification rejects compiler-only evaluation IR.
            builder_.CreateUnreachable();
            return;
        case mir::Op::Print:
            print(in);
            break;
        case mir::Op::Assert:
            if (in.operands.size() == 3) {
                assert_values(in);
            } else {
                guard(builder_.CreateNot(value(in.operands[0])), in.span, YUGO_TRAP_ASSERT,
                      "assertion failed");
            }
            break;
        case mir::Op::CoroutinePoll: {
            // Generators take no context; their step ignores it.
            auto frame = mir::place_type(source_, *function_, in.place);
            llvm::Value* context = in.operands.empty()
                                       ? llvm::ConstantPointerNull::get(builder_.getPtrTy())
                                       : value(in.operands[0]);
            auto resumed = cfg::coroutine_policy(source_.types.coroutine(frame).kind);
            if (resumed.context && resumed.input && in.operands.size() == 2) {
                auto slot = entry_alloca(type(function_->locals[in.operands[1].value].type));
                builder_.CreateStore(value(in.operands[1]), slot);
                auto pair_type = llvm::ArrayType::get(builder_.getPtrTy(), 2);
                auto pair = entry_alloca(pair_type);
                builder_.CreateStore(context, builder_.CreateConstGEP2_32(pair_type, pair, 0, 0));
                builder_.CreateStore(slot, builder_.CreateConstGEP2_32(pair_type, pair, 0, 1));
                context = pair;
            } else if (!in.operands.empty() && resumed.input) {
                // The owned resume input travels by address; CoroutineInput moves it out.
                auto slot = entry_alloca(type(function_->locals[in.operands[0].value].type));
                builder_.CreateStore(context, slot);
                context = slot;
            }
            builder_.CreateCall(declared(source_.types.coroutine(frame).body.value),
                                {address(in.place, in.span), context, builder_.getInt1(false),
                                 locals_[in.result.value]});
            stored = true;
            break;
        }
        case mir::Op::CoroutineContext:
            result = paired_input()
                         ? builder_.CreateLoad(builder_.getPtrTy(),
                                               builder_.CreateConstGEP2_32(
                                                   llvm::ArrayType::get(builder_.getPtrTy(), 2),
                                                   coroutine_context_, 0, 0))
                         : coroutine_context_;
            break;
        case mir::Op::CoroutineInput: {
            auto address = coroutine_context_;
            if (paired_input()) {
                address = builder_.CreateLoad(
                    builder_.getPtrTy(),
                    builder_.CreateConstGEP2_32(llvm::ArrayType::get(builder_.getPtrTy(), 2),
                                                coroutine_context_, 0, 1));
            }
            result = builder_.CreateLoad(type(result_type), address);
            break;
        }
        case mir::Op::CoroutineRequest:
            builder_.CreateStore(value(in.operands[0]),
                                 payload_address(coroutine_poll_, coroutine_output_));
            break;
        case mir::Op::GpuNative:
            // The host reachability check excludes these helpers from host execution.
            builder_.CreateIntrinsic(llvm::Intrinsic::trap, {});
            result = llvm::PoisonValue::get(type(result_type));
            break;
        case mir::Op::Asm:
            result = asm_call(in, result_type);
            break;
        case mir::Op::CoroutineYield:
            builder_.CreateStore(value(in.operands[0]),
                                 payload_address(coroutine_poll_, coroutine_output_));
            break;
        }
        for (auto consumed : mir::consumed_operands(source_, *function_, in)) {
            mark_live(consumed, false);
        }
        if (in.result) {
            if (ssa_locals_[in.result.value]) {
                ssa_values_[in.result.value] = result;
            } else if (!stored) {
                builder_.CreateStore(result, locals_[in.result.value]);
            }
            mark_live(in.result, true);
        }
    }
    struct ABIValue {
        mir::TypeId source;
        llvm::Type* machine = nullptr;
        bool indirect = false, reference = false;
        bool by_address = false;
        bool by_value = false, c_aggregate = false;
        unsigned general_registers = 0, vector_registers = 0;
        unsigned coerce_offset = 0;
        bool out = false;
        // Unchecked borrows still promise exclusivity: inout is the only access, and shared
        // borrowing forbids writes unless the type has inline interior mutability.
        bool exclusive = false, shared = false;
        bool split = false;
        llvm::Attribute::AttrKind extension = llvm::Attribute::None;
        uint32_t stack_alignment = 0;
    };
    struct ABISignature {
        bool stdcall = false;
        ABIValue result;
        std::vector<ABIValue> parameters;
        llvm::FunctionType* type = nullptr;
        unsigned general_left = 6, vector_left = 8;
    };
    // AVX changes LLVM's wide-vector calling convention. Pass these values by address
    // so calls remain compatible across different function feature sets.
    bool wide_vector_abi(llvm::Type* root) {
        if (source_.target.architecture != Architecture::X86_64 ||
            (!root->isAggregateType() && !root->isVectorTy())) {
            return false;
        }
        if (auto found = wide_abi_values_.find(root); found != wide_abi_values_.end()) {
            return found->second;
        }
        llvm::SmallVector<llvm::Type*, 16> pending{root};
        unsigned work = 0;
        bool wide = false;
        while (!pending.empty()) {
            auto current = pending.pop_back_val();
            if (++work > 128) {
                wide = true;
                break;
            }
            if (auto vector = llvm::dyn_cast<llvm::FixedVectorType>(current)) {
                if (vector->getPrimitiveSizeInBits().getFixedValue() > 128) {
                    wide = true;
                    break;
                }
            } else if (auto array = llvm::dyn_cast<llvm::ArrayType>(current)) {
                if (array->getNumElements()) {
                    pending.push_back(array->getElementType());
                }
            } else if (auto record = llvm::dyn_cast<llvm::StructType>(current)) {
                if (record->getNumElements() > 128 - work ||
                    pending.size() + record->getNumElements() > 128) {
                    wide = true;
                    break;
                }
                pending.append(record->element_begin(), record->element_end());
            }
        }
        wide_abi_values_.emplace(root, wide);
        return wide;
    }
    ABIValue abi_value(mir::TypeId source, bool result, bool compatible) {
        ABIValue value{source, type(source)};
        if (!compatible) {
            if ((large(source) || wide_vector_abi(value.machine)) &&
                source_.types[source].kind != mir::TypeKind::Coroutine) {
                value.indirect = value.by_address = true;
                value.machine = builder_.getPtrTy();
            }
            return value;
        }
        if (source_.target.is_wasm()) {
            // The module boundary only admits scalars. Internal calls carrying C-layout
            // records use the private Yugo convention, including indirect large returns.
            if (value.machine->isIntegerTy() && value.machine->getIntegerBitWidth() < 32) {
                value.extension = source_.types.numeric(source).is_signed ? llvm::Attribute::SExt
                                                                          : llvm::Attribute::ZExt;
            }
            return value;
        }
        if (source_.target.architecture == Architecture::X86) {
            auto passed = llvm_backend::c_abi_type(source_.types, source);
            if (source_.types[passed].kind != mir::TypeKind::Record) {
                value.machine = type(passed);
                if (value.machine->isIntegerTy() && value.machine->getIntegerBitWidth() < 32) {
                    value.extension = source_.types.numeric(passed).is_signed
                                          ? llvm::Attribute::SExt
                                          : llvm::Attribute::ZExt;
                }
                return value;
            }
            // i386 arguments occupy consecutive four-byte stack slots. Linux returns
            // records in memory, Darwin and Win32 have small register returns.
            auto size = layouts_.layout(passed)->size;
            if (result && target_c_abi(source_.target) != CAbi::SysV32 &&
                (size == 1 || size == 2 || size == 4 || size == 8)) {
                value.machine = builder_.getIntNTy(static_cast<unsigned>(size * 8));
                auto record = llvm::cast<llvm::StructType>(type(passed));
                if (target_c_abi(source_.target) == CAbi::DarwinX86 &&
                    record->getNumElements() == 1 && record->getElementType(0)->isFloatingPointTy())
                    value.machine = record->getElementType(0);
            } else {
                value.machine = builder_.getPtrTy();
                value.indirect = true;
                value.by_value = !result;
                value.stack_alignment = result ? 0 : 4;
            }
            return value;
        }
        if (target_c_abi(source_.target) == CAbi::Win64) {
            // Win64 uses a single integer slot for a 1/2/4/8-byte C record.
            // All other records use caller-owned storage (no SysV byval).
            auto passed = llvm_backend::c_abi_type(source_.types, source);
            if (source_.types[passed].kind != mir::TypeKind::Record) {
                value.machine = type(passed);
                return value;
            }
            auto size = layouts_.layout(passed)->size;
            if (size == 1 || size == 2 || size == 4 || size == 8) {
                value.machine = builder_.getIntNTy(static_cast<unsigned>(size * 8));
            } else {
                value.indirect = true;
                value.machine = builder_.getPtrTy();
            }
            return value;
        }
        if (target_c_abi(source_.target) == CAbi::SysV64) {
            auto passed = llvm_backend::c_abi_type(source_.types, source);
            if (source_.types[passed].kind != mir::TypeKind::Record) {
                value.machine = type(passed);
                value.vector_registers = value.machine->isFloatingPointTy();
                value.general_registers = !value.machine->isVoidTy() && !value.vector_registers;
                if (value.machine->isIntegerTy() && value.machine->getIntegerBitWidth() < 32) {
                    value.extension = source_.types.numeric(passed).is_signed
                                          ? llvm::Attribute::SExt
                                          : llvm::Attribute::ZExt;
                }
                return value;
            }
            value.c_aggregate = true;
            auto classes = llvm_backend::SysVClassifier(source_, layouts_).classify(passed);
            abi_exhausted_ |= classes.exhausted;
            if (classes.memory) {
                value.indirect = true;
                value.by_value = !result;
                value.machine = builder_.getPtrTy();
                return value;
            }
            if (classes.classes[0] == llvm_backend::SysVValue::Class::Empty &&
                classes.classes[1] != llvm_backend::SysVValue::Class::Empty) {
                value.coerce_offset = 8;
            }
            auto size = layouts_.layout(passed)->size;
            std::vector<llvm::Type*> pieces;
            for (unsigned i = 0; i < 2; ++i) {
                auto kind = classes.classes[i];
                if (kind == llvm_backend::SysVValue::Class::Empty) {
                    continue;
                }
                auto bytes = std::min(uint64_t(8), size - i * 8);
                if (kind == llvm_backend::SysVValue::Class::Integer) {
                    ++value.general_registers;
                    pieces.push_back(builder_.getIntNTy(static_cast<unsigned>(bytes * 8)));
                } else {
                    ++value.vector_registers;
                    pieces.push_back(bytes <= 4 ? builder_.getFloatTy() : builder_.getDoubleTy());
                }
            }
            value.machine =
                pieces.size() == 1 ? pieces[0] : llvm::StructType::get(context_, pieces);
            value.split = !result && pieces.size() == 2;
            return value;
        }
        using K = llvm_backend::CValuePlan::Kind;
        auto plan = llvm_backend::classify_c_value(source_, source, result);
        auto passed = llvm_backend::c_abi_type(source_.types, source);
        switch (plan.kind) {
        case K::Direct:
            value.machine = type(passed);
            if (target_c_abi(source_.target) == CAbi::DarwinAapcs64 &&
                source_.types.scalar(passed) && !source_.types.floating(passed) &&
                source_.types.numeric(passed).bits < 32) {
                value.extension = source_.types.numeric(passed).is_signed ? llvm::Attribute::SExt
                                                                          : llvm::Attribute::ZExt;
            }
            break;
        case K::Integer:
            value.machine = builder_.getIntNTy(plan.bits);
            break;
        case K::IntegerPair:
            value.machine = llvm::ArrayType::get(builder_.getInt64Ty(), 2);
            break;
        case K::HomogeneousFloat:
            value.machine = llvm::ArrayType::get(
                plan.bits == 32 ? builder_.getFloatTy() : builder_.getDoubleTy(), plan.count);
            if (!result && target_c_abi(source_.target) != CAbi::DarwinAapcs64) {
                auto natural = llvm_backend::c_natural_alignment(source_, passed);
                value.stack_alignment = std::min(16u, std::max(8u, natural));
            }
            break;
        case K::Indirect:
            value.indirect = true;
            value.machine = builder_.getPtrTy();
            break;
        }
        return value;
    }
    // Whether no part of a value of `type` stored inline may change while it is shared: no
    // cell (atomics, UnsafeCell) and no coroutine frame. Owners, views and pointers lead
    // elsewhere; what they lead to is not part of the borrowed storage.
    bool frozen(mir::TypeId type, unsigned depth = 0) {
        if (!source_.types.valid(type) || depth > 64) {
            return false;
        }
        if (auto found = frozen_.find(type.value); found != frozen_.end()) {
            return found->second;
        }
        frozen_[type.value] = true; // A recursive type reaches itself only through pointers.
        const auto& types = source_.types;
        bool result = true;
        switch (types[type].kind) {
        case mir::TypeKind::Cell:
        case mir::TypeKind::Coroutine:
        case mir::TypeKind::Dynamic:
            result = false;
            break;
        case mir::TypeKind::Record:
        case mir::TypeKind::Tuple:
            result = !types.record(type).closure;
            for (const auto& field : types.record(type).fields) {
                result = result && frozen(field.type, depth + 1);
            }
            break;
        case mir::TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                result = result && frozen(variant.payload, depth + 1);
            }
            break;
        case mir::TypeKind::Array:
            result = frozen(types.array(type).element, depth + 1);
            break;
        case mir::TypeKind::ManualStorage:
            result = frozen(types.manual_storage(type).element, depth + 1);
            break;
        default:
            break;
        }
        frozen_[type.value] = result;
        return result;
    }
    void assign_c_registers(ABISignature& plan, ABIValue& value) {
        if (value.c_aggregate && !value.indirect &&
            (value.general_registers > plan.general_left ||
             value.vector_registers > plan.vector_left)) {
            // SysV rolls back both register banks when an aggregate cannot fit in full.
            value.indirect = value.by_value = true;
            value.split = false;
            value.machine = builder_.getPtrTy();
            return;
        }
        plan.general_left -= std::min(plan.general_left, value.general_registers);
        plan.vector_left -= std::min(plan.vector_left, value.vector_registers);
    }
    void append_variadic(ABISignature& plan, mir::TypeId source) {
        auto value = abi_value(source, false, true);
        assign_c_registers(plan, value);
        plan.parameters.push_back(value);
    }
    ABISignature abi_signature(mir::TypeId result, const std::vector<mir::Parameter>& inputs,
                               bool variadic = false, bool stdcall = false) {
        auto compatible_value = [&](mir::TypeId id) {
            return (!source_.target.is_wasm() || (source_.types[id].kind != mir::TypeKind::Record &&
                                                  source_.types[id].kind != mir::TypeKind::Enum)) &&
                   cfg::c_direct_value(source_.types, id, source_.target);
        };
        bool compatible = compatible_value(result);
        for (auto input : inputs) {
            compatible &=
                input.convention == mir::Convention::Owned && compatible_value(input.type);
        }
        ABISignature plan;
        plan.stdcall = stdcall;
        plan.result = abi_value(result, true, compatible);
        std::vector<llvm::Type*> parameters;
        if (plan.result.indirect) {
            parameters.push_back(builder_.getPtrTy());
            --plan.general_left;
        }
        for (auto input : inputs) {
            auto parameter = abi_value(input.type, false, compatible);
            if (input.convention != mir::Convention::Owned) {
                parameter.machine = source_.types[input.type].kind == mir::TypeKind::Dynamic
                                        ? type(input.type)
                                        : builder_.getPtrTy();
                parameter.reference = true;
                parameter.indirect = parameter.by_address = false;
                parameter.out = input.convention == mir::Convention::Out;
                bool dynamic = source_.types[input.type].kind == mir::TypeKind::Dynamic;
                parameter.exclusive = !dynamic && input.convention == mir::Convention::Inout;
                parameter.shared = !dynamic && input.convention == mir::Convention::Borrowing &&
                                   frozen(input.type);
            } else if (!compatible && !parameter.indirect &&
                       source_.types[input.type].kind == mir::TypeKind::Span) {
                const auto& span = source_.types.span(input.type);
                parameter.split = true;
                parameter.exclusive = span.writable;
                parameter.shared = !span.writable && frozen(span.element);
            }
            assign_c_registers(plan, parameter);
            if (parameter.split) {
                auto pair = llvm::cast<llvm::StructType>(parameter.machine);
                parameters.push_back(pair->getElementType(0));
                parameters.push_back(pair->getElementType(1));
            } else {
                parameters.push_back(parameter.machine);
            }
            plan.parameters.push_back(parameter);
        }
        plan.type = llvm::FunctionType::get(plan.result.indirect ? builder_.getVoidTy()
                                                                 : plan.result.machine,
                                            parameters, variadic);
        return plan;
    }
    // Read the same lowered signature used for the actual call. Private
    // records have one integer result per LLVM field. C ABI records can
    // instead be coerced to one or two packed integer registers.
    void record_machine_abi(const ABISignature& plan) {
        auto& abi = *machine_abi_;
        abi = {};
        abi.indirect_result = plan.result.indirect;
        abi.packed_result = !abi.indirect_result && !plan.result.machine->isStructTy();
        for (unsigned i = abi.indirect_result; i < plan.type->getNumParams(); ++i) {
            auto type = plan.type->getParamType(i);
            const unsigned bytes = type->isPointerTy()   ? 8
                                   : type->isIntegerTy() ? (type->getIntegerBitWidth() + 7) / 8
                                                         : 0;
            if (!bytes || bytes > 8) {
                abi.slots.clear();
                return;
            }
            unsigned offset = 0;
            if (abi.slots.size() >= 8) {
                const unsigned stride = source_.target.os == OperatingSystem::MacOS ? bytes : 8;
                offset = llvm::alignTo(abi.stack_bytes, stride);
                abi.stack_bytes = offset + stride;
            }
            abi.slots.push_back({bytes, offset});
        }
    }
    template <class Callable> void abi_attributes(Callable* function, const ABISignature& plan) {
        if (plan.stdcall) {
            function->setCallingConv(llvm::CallingConv::X86_StdCall);
        }
        unsigned offset = 0;
        if (plan.result.indirect) {
            function->addParamAttr(
                0, llvm::Attribute::getWithStructRetType(context_, type(plan.result.source)));
            if (plan.result.by_address) {
                function->addParamAttr(0, llvm::Attribute::NoAlias);
            }
            offset = 1;
        } else if (plan.result.extension != llvm::Attribute::None) {
            function->addRetAttr(plan.result.extension);
        }
        for (unsigned i = 0, argument = offset; i < plan.parameters.size(); ++i) {
            auto at = argument;
            argument += plan.parameters[i].split ? 2 : 1;
            if (plan.parameters[i].split) {
                // The span's data pointer: no nonnull (an empty span may have none) and no
                // dereferenceable size, only the aliasing promise.
                if (plan.parameters[i].exclusive || plan.parameters[i].shared) {
                    function->addParamAttr(at, llvm::Attribute::NoAlias);
                }
                if (plan.parameters[i].shared) {
                    function->addParamAttr(at, llvm::Attribute::ReadOnly);
                }
                continue;
            }
            if (plan.parameters[i].out) {
                // Out storage: the callee's alone until it returns.
                function->addParamAttr(at, llvm::Attribute::NoAlias);
                function->addParamAttr(at, llvm::Attribute::NonNull);
                if (auto layout = layouts_.layout(plan.parameters[i].source)) {
                    function->addParamAttr(
                        at, llvm::Attribute::getWithDereferenceableBytes(context_, layout->size));
                }
            }
            if (plan.parameters[i].exclusive || plan.parameters[i].shared) {
                // An inout or borrowing parameter: never null, valid and aligned for the whole
                // call, and (the language's exclusivity rule) not aliased by any write.
                function->addParamAttr(at, llvm::Attribute::NoAlias);
                function->addParamAttr(at, llvm::Attribute::NonNull);
                if (plan.parameters[i].shared) {
                    function->addParamAttr(at, llvm::Attribute::ReadOnly);
                }
                if (auto layout = layouts_.layout(plan.parameters[i].source)) {
                    if (layout->size > 0) {
                        function->addParamAttr(at, llvm::Attribute::getWithDereferenceableBytes(
                                                       context_, layout->size));
                    }
                    if (layout->alignment > 0) {
                        function->addParamAttr(at, llvm::Attribute::getWithAlignment(
                                                       context_, llvm::Align(layout->alignment)));
                    }
                }
            }
            if (plan.parameters[i].by_value) {
                function->addParamAttr(at, llvm::Attribute::getWithByValType(
                                               context_, type(plan.parameters[i].source)));
                function->addParamAttr(
                    at,
                    llvm::Attribute::getWithAlignment(
                        context_,
                        llvm::Align(
                            source_.target.architecture == Architecture::X86
                                ? 4u
                                : std::max(
                                      8u, layouts_.layout(plan.parameters[i].source)->alignment))));
            }
            if (plan.parameters[i].by_address) {
                // The caller's consumed storage, which only the callee reaches now.
                function->addParamAttr(at, llvm::Attribute::NoAlias);
                function->addParamAttr(at, llvm::Attribute::NonNull);
                function->addParamAttr(
                    at, llvm::Attribute::getWithDereferenceableBytes(
                            context_, layouts_.layout(plan.parameters[i].source)->size));
            }
            if (plan.parameters[i].stack_alignment) {
                function->addParamAttr(
                    at, llvm::Attribute::getWithStackAlignment(
                            context_, llvm::Align(plan.parameters[i].stack_alignment)));
            }
            if (plan.parameters[i].extension != llvm::Attribute::None) {
                function->addParamAttr(at, plan.parameters[i].extension);
            }
        }
    }
    llvm::AllocaInst* entry_alloca(llvm::Type* type) {
        auto& entry = builder_.GetInsertBlock()->getParent()->getEntryBlock();
        llvm::IRBuilder<> at(&entry, entry.begin());
        return at.CreateAlloca(type);
    }
    llvm::Constant* constant_string(llvm::StringRef text) {
        auto data = llvm::ConstantDataArray::getString(context_, text);
        auto global =
            new llvm::GlobalVariable(module_, data->getType(), true,
                                     llvm::GlobalValue::PrivateLinkage, data, "yugo.gpu.text");
        global->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
        return global;
    }
    llvm::Constant* constant_array(llvm::Type* element,
                                   const std::vector<llvm::Constant*>& values) {
        if (values.empty()) {
            return llvm::ConstantPointerNull::get(builder_.getPtrTy());
        }
        auto type = llvm::ArrayType::get(element, values.size());
        return new llvm::GlobalVariable(module_, type, true, llvm::GlobalValue::PrivateLinkage,
                                        llvm::ConstantArray::get(type, values), "yugo.gpu.table");
    }
    // Embedders may supply their own compiled images. Never let a different
    // argument size or resource map reach the runtime for the same kernel ID.
    bool valid_bundle(const DeviceArtifacts& bundle) const {
        if (bundle.additional.size() >= YUGO_GPU_MAX_IMAGES ||
            bundle.entries.size() != source_.entries.size() || !source_.device_target() ||
            !same_device_target(*source_.device_target(), bundle.target)) {
            return false;
        }
        std::set<std::string> profiles;
        size_t count = 1 + bundle.additional.size();
        auto valid = [&](const DeviceImage& image) {
            if (image.bytes.empty() || image.api != bundle.api || image.api != image.target.api ||
                image.entries.size() != bundle.entries.size() ||
                image.language != image.target.name || !profiles.insert(image.language).second) {
                return false;
            }
            if (image.api == DeviceApi::Cuda &&
                !gpu::valid_cuda_image(image.format, image.bytes,
                                       gpu::cuda_capability(image.language))) {
                return false;
            }
            if (!image.fallback_ptx.empty() &&
                (image.api != DeviceApi::Cuda || image.format != YUGO_GPU_FORMAT_CUBIN ||
                 ++count > YUGO_GPU_MAX_IMAGES ||
                 !gpu::valid_cuda_image(YUGO_GPU_FORMAT_PTX, image.fallback_ptx,
                                        gpu::cuda_capability(image.language)))) {
                return false;
            }
            for (size_t k = 0; k < image.entries.size(); ++k) {
                const auto& expected = bundle.entries[k];
                const auto& entry = image.entries[k];
                if (entry.stage != source_.entries[k].stage || entry.symbol != expected.symbol ||
                    entry.argument_size != expected.argument_size ||
                    entry.argument_alignment != expected.argument_alignment ||
                    entry.resources != expected.resources) {
                    return false;
                }
            }
            return std::all_of(image.sites.begin(), image.sites.end(), [&](const auto& site) {
                return site.span.file.value <= sources_.size();
            });
        };
        return valid(bundle) &&
               std::all_of(bundle.additional.begin(), bundle.additional.end(), valid);
    }
    static bool needs_bundle(const DeviceArtifacts* device) {
        // Even one cubin needs format-aware discovery before the first allocation.
        return device && (!device->additional.empty() || device->format == YUGO_GPU_FORMAT_CUBIN ||
                          !device->fallback_ptx.empty());
    }
    bool bundled_device() const {
        return needs_bundle(device_);
    }
    void append_device_images(const DeviceImage& image, std::vector<llvm::Constant*>& images) {
        auto i32 = builder_.getInt32Ty();
        auto i64 = builder_.getInt64Ty();
        auto ptr = builder_.getPtrTy();
        auto resource_type = llvm::StructType::get(context_, {i32, i32, i32});
        auto entry_type = llvm::StructType::get(context_, {ptr, i32, i32, i32, ptr, i32, i32, i32});
        auto site_type = llvm::StructType::get(context_, {ptr, i32, i32, ptr});
        auto library_type =
            llvm::StructType::get(context_, {i32, i32, ptr, i64, i32, ptr, i32, ptr, ptr});
        auto word = [&](uint64_t value) { return builder_.getInt32(static_cast<uint32_t>(value)); };
        std::vector<llvm::Constant*> entries;
        for (const auto& entry : image.entries) {
            if (entry.stage != cfg::EntryStage::Compute) {
                break; // Only the compute prefix is dispatchable through the runtime.
            }
            std::vector<llvm::Constant*> resources;
            for (const auto& resource : entry.resources) {
                resources.push_back(llvm::ConstantStruct::get(
                    resource_type,
                    {word(resource.offset), word(resource.element_size), word(resource.writable)}));
            }
            entries.push_back(llvm::ConstantStruct::get(
                entry_type, {constant_string(entry.symbol), word(entry.argument_size),
                             word(entry.argument_alignment), word(resources.size()),
                             constant_array(resource_type, resources),
                             word(std::min<uint64_t>(entry.group_capacity, UINT32_MAX)),
                             word((entry.full_subgroups ? YUGO_GPU_ENTRY_FULL_SUBGROUPS : 0) |
                                  (entry.ptx_offset << YUGO_GPU_ENTRY_PTX_SHIFT)),
                             word(entry.dynamic_shared_bytes)}));
        }
        std::vector<llvm::Constant*> sites;
        for (const auto& site : image.sites) {
            auto position = sources_.position(site.span);
            auto file = site.span.file ? sources_.output_name(site.span.file) : "<unknown>";
            sites.push_back(llvm::ConstantStruct::get(
                site_type, {constant_string(file), word(position.line), word(position.column),
                            constant_string(site.message)}));
        }
        auto entry_table = constant_array(entry_type, entries);
        auto site_table = constant_array(site_type, sites);
        auto language = constant_string(image.language);
        auto append = [&](uint32_t format, std::string_view data) {
            auto bytes = llvm::ConstantDataArray::get(
                context_, llvm::ArrayRef<uint8_t>(reinterpret_cast<const uint8_t*>(data.data()),
                                                  data.size()));
            auto code =
                new llvm::GlobalVariable(module_, bytes->getType(), true,
                                         llvm::GlobalValue::PrivateLinkage, bytes, "yugo.gpu.code");
            code->setAlignment(llvm::Align(16));
            images.push_back(llvm::ConstantStruct::get(
                library_type,
                {word(YUGO_GPU_LIBRARY_VERSION), word(format), code, builder_.getInt64(data.size()),
                 word(entries.size()), entry_table, word(sites.size()), site_table, language}));
        };
        append(image.format, image.bytes);
        if (!image.fallback_ptx.empty()) {
            append(YUGO_GPU_FORMAT_PTX, image.fallback_ptx);
        }
    }
    llvm::Constant* device_library(SourceSpan span) {
        if (device_library_ || !device_) {
            if (!device_ && !device_reported_) {
                diagnostics_.error("E0300", span,
                                   "a GPU dispatch needs the module's device code; build kernels "
                                   "with yugoc, which compiles them for the GPU target");
                device_reported_ = true;
            }
            return device_library_;
        }
        std::vector<llvm::Constant*> images;
        append_device_images(*device_, images);
        auto library = images.front();
        if (bundled_device()) {
            for (const auto& image : device_->additional) {
                append_device_images(image, images);
            }
            // Mirrors YugoGpuBundle. The table owns per-image limits, resources and
            // trap sites. Kernel ordinals were checked before emitting host code.
            auto i32 = builder_.getInt32Ty();
            auto bundle = llvm::StructType::get(context_, {i32, i32, builder_.getPtrTy()});
            library = llvm::ConstantStruct::get(
                bundle, {builder_.getInt32(YUGO_GPU_BUNDLE_VERSION),
                         builder_.getInt32(static_cast<uint32_t>(images.size())),
                         constant_array(library->getType(), images)});
        }
        device_library_ = new llvm::GlobalVariable(
            module_, library->getType(), true, llvm::GlobalValue::PrivateLinkage, library,
            bundled_device() ? "yugo.gpu.bundle" : "yugo.gpu.library");
        return device_library_;
    }
    llvm::Value* abi_scratch(llvm::Type* first, llvm::Type* second) {
        auto& layout = module_.getDataLayout();
        auto size = std::max(layout.getTypeAllocSize(first), layout.getTypeAllocSize(second));
        llvm::IRBuilder<> entry(&builder_.GetInsertBlock()->getParent()->getEntryBlock(),
                                builder_.GetInsertBlock()->getParent()->getEntryBlock().begin());
        auto pointer = entry.CreateAlloca(llvm::ArrayType::get(builder_.getInt8Ty(), size), nullptr,
                                          "abi.storage");
        pointer->setAlignment(std::max(
            {llvm::Align(8), layout.getABITypeAlign(first), layout.getABITypeAlign(second)}));
        return pointer;
    }
    llvm::Value* abi_coerce(llvm::Value* value, llvm::Type* target, unsigned read_offset = 0,
                            unsigned write_offset = 0) {
        if (value->getType() == target && !read_offset && !write_offset) {
            return value;
        }
        auto scratch = abi_scratch(value->getType(), target);
        auto size = std::max(module_.getDataLayout().getTypeAllocSize(value->getType()),
                             module_.getDataLayout().getTypeAllocSize(target));
        builder_.CreateMemSet(scratch, builder_.getInt8(0), size, llvm::MaybeAlign(1));
        auto at = [&](unsigned offset) -> llvm::Value* {
            return offset ? builder_.CreateConstGEP1_64(builder_.getInt8Ty(), scratch, offset)
                          : scratch;
        };
        builder_.CreateStore(value, at(write_offset));
        return builder_.CreateLoad(target, at(read_offset));
    }
    std::vector<llvm::Value*> call_arguments(const ABISignature& plan,
                                             std::span<const mir::LocalId> operands,
                                             size_t first = 0) {
        std::vector<llvm::Value*> result;
        for (size_t i = 0; i < operands.size(); ++i) {
            auto index = first + i;
            bool by_address = index < plan.parameters.size() && plan.parameters[index].by_address;
            result.push_back(by_address ? locals_[operands[i].value] : value(operands[i]));
        }
        return result;
    }
    llvm::Value* call_destination(const ABISignature& plan, const mir::Instruction& in) {
        return plan.result.by_address && in.result && !ssa_locals_[in.result.value]
                   ? locals_[in.result.value]
                   : nullptr;
    }
    llvm::Value* abi_call(const ABISignature& plan, llvm::Value* target,
                          const std::vector<llvm::Value*>& values,
                          llvm::Value* destination = nullptr) {
        std::vector<llvm::Value*> arguments;
        llvm::Value* output = nullptr;
        if (plan.result.indirect) {
            output = plan.result.by_address && destination
                         ? destination
                         : abi_scratch(type(plan.result.source), type(plan.result.source));
            arguments.push_back(output);
        }
        for (size_t i = 0; i < values.size(); ++i) {
            auto parameter = plan.parameters[i];
            if (parameter.split) {
                auto pieces = abi_coerce(values[i], parameter.machine, parameter.coerce_offset);
                arguments.push_back(builder_.CreateExtractValue(pieces, 0));
                arguments.push_back(builder_.CreateExtractValue(pieces, 1));
            } else if (parameter.by_address) {
                arguments.push_back(values[i]);
            } else if (parameter.indirect) {
                auto temporary = abi_scratch(type(parameter.source), type(parameter.source));
                if (source_.target.os == OperatingSystem::Windows) {
                    auto alignment = layouts_.layout(parameter.source)->alignment;
                    llvm::cast<llvm::AllocaInst>(temporary)->setAlignment(
                        llvm::Align(std::max(16u, alignment)));
                }
                builder_.CreateStore(values[i], temporary);
                arguments.push_back(temporary);
            } else {
                arguments.push_back(parameter.reference ? values[i]
                                                        : abi_coerce(values[i], parameter.machine,
                                                                     parameter.coerce_offset));
            }
        }
        auto call = builder_.CreateCall(plan.type, target, arguments);
        if (plan.result.source == mir::builtin(mir::Builtin::Never)) {
            call->setDoesNotReturn();
        }
        abi_attributes(call, plan);
        if (output && output == destination) {
            return nullptr;
        }
        if (output) {
            return builder_.CreateLoad(type(plan.result.source), output);
        }
        return call->getType()->isVoidTy()
                   ? call
                   : abi_coerce(call, type(plan.result.source), 0, plan.result.coerce_offset);
    }
    llvm::FunctionType* signature(const mir::Function& function) {
        return abi_signature(function.result, function.parameters, function.variadic,
                             function.stdcall)
            .type;
    }
    // musttail cannot pass storage in the current frame. Reuse incoming argument/result
    // storage, staging overlapping moves so no destination destroys another source.
    void tail_call(const ABISignature& plan, llvm::Value* target,
                   std::span<const mir::LocalId> operands) {
        auto function = builder_.GetInsertBlock()->getParent();
        if (plan.type != function->getFunctionType() || operands.size() != plan.parameters.size() ||
            first_argument_.size() != plan.parameters.size()) {
            diagnostics_.error("E0902", function_->span,
                               "tail call prototype differs from its caller's");
            builder_.CreateUnreachable();
            return;
        }
        std::vector<llvm::Value*> arguments;
        if (plan.result.indirect) {
            arguments.push_back(function->getArg(0));
        }
        struct Move {
            llvm::Value* source;
            llvm::Value* value;
            llvm::Value* destination;
            mir::TypeId type;
        };
        std::vector<Move> moves;
        size_t copies = 0;
        bool fresh = true;
        for (size_t i = 0; i < operands.size(); ++i) {
            const auto& parameter = plan.parameters[i];
            auto incoming = function->getArg(first_argument_[i]);
            if (parameter.split) {
                auto span =
                    abi_coerce(value(operands[i]), parameter.machine, parameter.coerce_offset);
                arguments.push_back(builder_.CreateExtractValue(span, 0));
                arguments.push_back(builder_.CreateExtractValue(span, 1));
            } else if (parameter.by_address) {
                auto storage = locals_[operands[i].value];
                if (storage != incoming) {
                    moves.push_back({storage, nullptr, incoming, parameter.source});
                    ++copies;
                    fresh &= llvm::isa<llvm::AllocaInst>(storage);
                }
                arguments.push_back(incoming);
            } else if (parameter.indirect) {
                moves.push_back({nullptr, value(operands[i]), incoming, parameter.source});
                arguments.push_back(incoming);
            } else {
                arguments.push_back(parameter.reference
                                        ? value(operands[i])
                                        : abi_coerce(value(operands[i]), parameter.machine,
                                                     parameter.coerce_offset));
            }
        }
        if (copies > 1 && !fresh) {
            for (auto& move : moves) {
                if (move.source) {
                    auto staging = entry_alloca(type(move.type));
                    copy_value(staging, move.source, move.type);
                    move.source = staging;
                }
            }
        }
        for (const auto& move : moves) {
            if (move.source) {
                copy_value(move.destination, move.source, move.type);
            } else {
                builder_.CreateStore(move.value, move.destination);
            }
        }
        if (trace_name_) {
            // The caller's frame ends here; the callee reports its own entry.
            runtime("_yugo_rt_trace_exit", builder_.getVoidTy(), {trace_name_});
        }
        auto call = builder_.CreateCall(plan.type, target, arguments);
        call->setTailCallKind(llvm::CallInst::TCK_MustTail);
        abi_attributes(call, plan);
        if (plan.result.source == mir::builtin(mir::Builtin::Never)) {
            call->setDoesNotReturn();
        }
        if (call->getType()->isVoidTy()) {
            builder_.CreateRetVoid();
        } else {
            builder_.CreateRet(call);
        }
    }

    std::vector<unsigned> first_argument_;
    bool instrument_functions_ = false, tracing_ = false;
    const DeviceArtifacts* device_ = nullptr;
    llvm::GlobalVariable* device_library_ = nullptr;
    bool device_reported_ = false;
    llvm::MDNode* control_tbaa_ = nullptr;
    std::unordered_map<uint32_t, bool> frozen_;
    llvm::MDNode* value_tbaa_ = nullptr;
    llvm::Constant* trace_name_ = nullptr;
    bool traced(const mir::Function& function) const {
        return !function.external && !function.artificial && !function.coroutine &&
               (instrument_functions_ || function.traced);
    }

    // Debug-info hooks. The emitted instructions never depend on these; spills that
    // make views and frames findable by debuggers are unconditional.
    bool described_ = false;
    static bool debugger_visible(const mir::Local& local) {
        switch (local.origin) {
        case mir::LocalOrigin::Source:
        case mir::LocalOrigin::Parameter:
        case mir::LocalOrigin::Capture:
            return !local.name.empty();
        case mir::LocalOrigin::Synthesized:
            return !local.name.empty() && local.name.front() != '$';
        case mir::LocalOrigin::Temporary:
            return false;
        }
        return false;
    }
    void declare(size_t local, llvm::Value* storage, llvm::ArrayRef<uint64_t> expression = {}) {
        if (described_ && debug_->full() && debugger_visible(function_->locals[local])) {
            debug_->declare(mir::LocalId{static_cast<uint32_t>(local)}, storage, expression,
                            builder_.GetInsertBlock());
        }
    }
    void declare_live(size_t local, llvm::Value* storage,
                      llvm::ArrayRef<uint64_t> expression = {}) {
        if (described_ && debug_->full() && debugger_visible(function_->locals[local])) {
            debug_->declare_live(mir::LocalId{static_cast<uint32_t>(local)}, storage, expression,
                                 builder_.GetInsertBlock());
        }
    }
    void locate(mir::ScopeId scope, SourceSpan span) {
        if (described_) {
            builder_.SetCurrentDebugLocation(debug_->location(scope, span));
        }
    }
    // Glue has no source body; with debug info it gets an artificial subprogram so
    // callees inlined into it keep their locations (otherwise it has none).
    void glue_location(llvm::Function* function) {
        builder_.SetCurrentDebugLocation(debug_ ? debug_->artificial(function) : llvm::DebugLoc());
    }
    void locate_prologue() {
        if (described_) {
            builder_.SetCurrentDebugLocation(debug_->location({}, {}));
        }
    }
    void begin_locals() {
        column_parameter_spans_.clear();
        locals_.assign(function_->locals.size(), nullptr);
        live_.assign(function_->locals.size(), nullptr);
        blocks_.assign(function_->blocks.size(), nullptr);
        constants_.assign(function_->locals.size(), std::nullopt);
        std::vector<uint32_t> definitions(function_->locals.size());
        for (size_t b = 1; b < function_->blocks.size(); ++b) {
            for (const auto& in : function_->blocks[b].instructions) {
                if (in.result) {
                    ++definitions[in.result.value];
                    if (in.op == mir::Op::Constant &&
                        source_.types.integer(function_->locals[in.result.value].type)) {
                        constants_[in.result.value] = in.integer;
                    }
                }
                if (in.op == mir::Op::Store && in.place.base.is_local()) {
                    ++definitions[in.place.base.value];
                }
                for (auto output : in.outputs) {
                    ++definitions[output.value];
                }
            }
        }
        for (size_t i = 1; i < constants_.size(); ++i) {
            if (definitions[i] != 1 || function_->locals[i].parameter) {
                constants_[i].reset();
            }
        }
        ssa_temporaries(definitions);
        field_homes(definitions);
    }
    // A field home requires an unused destination and no intervening access to it. Move
    // elision requires disjoint value lifetimes and no escaping source address.
    void field_homes(const std::vector<uint32_t>& definitions) {
        auto count = function_->locals.size();
        homes_.assign(count, {});
        if (function_->coroutine) {
            return;
        }
        std::vector<uint32_t> operands(count, 0);
        std::vector<bool> other(count, false), addressed(count, false);
        for (size_t b = 1; b < function_->blocks.size(); ++b) {
            const auto& block = function_->blocks[b];
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                const auto& in = block.instructions[i];
                for (auto local : in.operands) {
                    ++operands[local.value];
                }
                if (in.place.base.is_local() && in.place.base && in.op != mir::Op::Drop) {
                    other[in.place.base.value] = true;
                    addressed[in.place.base.value] =
                        addressed[in.place.base.value] ||
                        (in.op != mir::Op::Load && in.op != mir::Op::Move &&
                         in.op != mir::Op::Store && in.op != mir::Op::PlaceTag &&
                         !mir::transient_address(source_, *function_, block, i));
                }
                for (const auto& projection : in.place.projections) {
                    if (projection.index) {
                        other[projection.index.value] = true;
                    }
                }
            }
            if (block.terminator.value) {
                other[block.terminator.value.value] = true;
            }
        }
        auto writes_storage = [](mir::Op op) {
            return op == mir::Op::ArrayRepeat || op == mir::Op::Construct ||
                   op == mir::Op::Variant || op == mir::Op::Call || op == mir::Op::IndirectCall ||
                   op == mir::Op::DynamicCall;
        };
        auto in_place = [&](const mir::Instruction& in) {
            if ((in.op != mir::Op::Construct && in.op != mir::Op::Variant) || !in.result ||
                !large(function_->locals[in.result.value].type)) {
                return false;
            }
            auto type = function_->locals[in.result.value].type;
            if (in.op == mir::Op::Variant) {
                return !source_.types.enumeration(type).representation;
            }
            if (source_.types[type].kind != mir::TypeKind::Record) {
                return true;
            }
            const auto& record = source_.types.record(type);
            return !record.c_layout.explicit_layout && !record.union_layout && !record.simd;
        };
        // Positions are (block << 32) | (index + 1); zero is none.
        std::vector<uint64_t> named(count, 0), defined(count, 0);
        for (size_t b = 1; b < function_->blocks.size(); ++b) {
            const auto& instructions = function_->blocks[b].instructions;
            for (size_t u = 0; u < instructions.size(); ++u) {
                const auto& in = instructions[u];
                auto at = [&](size_t index) { return uint64_t(b) << 32 | (index + 1); };
                bool constructs = in_place(in);
                if (in.op == mir::Op::Store && in.initializing && in.operands.size() == 1 &&
                    in.place.base.is_local()) {
                    auto operand = in.operands[0];
                    const auto& local = function_->locals[operand.value];
                    auto slot = in.place.base.local();
                    if (!local.parameter && local.name.empty() &&
                        local.origin == mir::LocalOrigin::Temporary && large(local.type) &&
                        definitions[operand.value] == 1 && operands[operand.value] == 1 &&
                        !other[operand.value] && defined[operand.value] >= at(0)) {
                        auto d = (defined[operand.value] & 0xffffffff) - 1;
                        if (writes_storage(instructions[d].op) && named[slot.value] < at(d)) {
                            bool whole = in.place.projections.empty();
                            homes_[operand.value] = {
                                slot, whole ? 0 : in.place.projections[0].field, false, 0, whole};
                        }
                    }
                }
                for (uint32_t field = 0; field < in.operands.size(); ++field) {
                    auto operand = in.operands[field];
                    const auto& local = function_->locals[operand.value];
                    if (local.parameter || !local.name.empty() ||
                        local.origin != mir::LocalOrigin::Temporary || !large(local.type) ||
                        definitions[operand.value] != 1 || operands[operand.value] != 1 ||
                        other[operand.value] || defined[operand.value] < at(0)) {
                        continue;
                    }
                    auto d = (defined[operand.value] & 0xffffffff) - 1;
                    const auto& defining = instructions[d];
                    if (constructs && writes_storage(defining.op) && operand != in.result &&
                        named[in.result.value] < at(d)) {
                        homes_[operand.value] = {in.result, field, in.op == mir::Op::Variant,
                                                 in.variant};
                        continue;
                    }
                    if (defining.op != mir::Op::Move || !defining.place.base.is_local() ||
                        !defining.place.projections.empty()) {
                        continue;
                    }
                    auto source = defining.place.base.local();
                    if (addressed[source.value] || named[source.value] != at(d) ||
                        in.result == source ||
                        std::find(in.operands.begin(), in.operands.end(), source) !=
                            in.operands.end() ||
                        std::find(in.outputs.begin(), in.outputs.end(), source) !=
                            in.outputs.end() ||
                        (in.place.base.is_local() && in.place.base.local() == source)) {
                        continue;
                    }
                    // No drop of %t reads the storage after its use.
                    if (source_.types.needs_drop(local.type)) {
                        auto consumed = mir::consumed_operands(source_, *function_, in);
                        if (std::find(consumed.begin(), consumed.end(), operand) ==
                            consumed.end()) {
                            continue;
                        }
                    }
                    homes_[operand.value] = {source, 0, false, 0, true};
                }
                auto name = [&](mir::LocalId local) {
                    if (local) {
                        named[local.value] = at(u);
                    }
                };
                name(in.result);
                for (auto local : in.operands) {
                    name(local);
                }
                for (auto local : in.outputs) {
                    name(local);
                }
                if (in.place.base.is_local() && in.place.base) {
                    name(in.place.base.local());
                }
                for (const auto& projection : in.place.projections) {
                    name(projection.index);
                }
                if (in.result) {
                    defined[in.result.value] = at(u);
                }
            }
        }
    }
    llvm::Value* home_address(mir::LocalId local, unsigned depth = 0) {
        if (locals_[local.value] || depth > 64) {
            return locals_[local.value];
        }
        const auto& home = homes_[local.value];
        auto owner = home_address(home.owner, depth + 1);
        auto owner_type = function_->locals[home.owner.value].type;
        llvm::Value* address = nullptr;
        if (home.moved) {
            address = owner;
        } else if (home.payload) {
            auto payload_type =
                source_.types.enumeration(owner_type).variants[home.variant].payload;
            address =
                builder_.CreateStructGEP(type(payload_type), payload_address(owner_type, owner),
                                         field_element(payload_type, home.field));
        } else if (source_.types[owner_type].kind == mir::TypeKind::Array) {
            address = builder_.CreateInBoundsGEP(
                type(owner_type), owner, {builder_.getInt64(0), builder_.getInt64(home.field)});
        } else {
            address = builder_.CreateStructGEP(type(owner_type), owner,
                                               field_element(owner_type, home.field));
        }
        return locals_[local.value] = address;
    }
    // Emit reachable blocks after their dominators so SSA definitions precede uses;
    // unreachable blocks follow.
    std::vector<uint32_t> emission_order() const {
        const auto& blocks = function_->blocks;
        std::vector<uint32_t> post;
        post.reserve(blocks.size());
        std::vector<uint8_t> state(blocks.size(), 0);
        auto successors = [&](uint32_t b) {
            const auto& term = blocks[b].terminator;
            std::array<uint32_t, 2> next{0, 0};
            if (term.kind == mir::TermKind::Jump) {
                next[0] = term.first.value;
            } else if (term.kind == mir::TermKind::Branch || term.kind == mir::TermKind::Suspend) {
                next = {term.first.value, term.second.value};
            }
            return next;
        };
        std::vector<std::pair<uint32_t, uint32_t>> stack{{1, 0}};
        state[1] = 1;
        while (!stack.empty()) {
            auto& [b, k] = stack.back();
            auto next = successors(b);
            if (k < 2) {
                auto target = next[k++];
                if (target && !state[target]) {
                    state[target] = 1;
                    stack.push_back({target, 0});
                }
                continue;
            }
            post.push_back(b);
            stack.pop_back();
        }
        std::vector<uint32_t> order(post.rbegin(), post.rend());
        for (uint32_t b = 1; b < blocks.size(); ++b) {
            if (!state[b]) {
                order.push_back(b);
            }
        }
        return order;
    }
    void ssa_temporaries(const std::vector<uint32_t>& definitions) {
        auto count = function_->locals.size();
        ssa_locals_.assign(count, false);
        ssa_values_.assign(count, nullptr);
        unmentioned_.assign(count, false);
        if (function_->coroutine) {
            return;
        }
        auto mentioned = mir::mentioned_locals(*function_);
        for (size_t i = 1; i < count; ++i) {
            unmentioned_[i] = !mentioned[i] && !function_->locals[i].parameter;
        }
        std::vector<bool> pure(count, false), other(count, false);
        auto value_uses = [](const mir::Instruction& in) {
            return in.op == mir::Op::Binary || in.op == mir::Op::Unary || in.op == mir::Op::Cast ||
                   in.op == mir::Op::LaneUnary || in.op == mir::Op::LaneBinary ||
                   in.op == mir::Op::Store || in.op == mir::Op::Construct ||
                   (in.op == mir::Op::Assert && in.operands.size() == 1);
        };
        for (size_t b = 1; b < function_->blocks.size(); ++b) {
            for (const auto& in : function_->blocks[b].instructions) {
                if (in.result) {
                    pure[in.result.value] = in.op == mir::Op::Binary || in.op == mir::Op::Unary ||
                                            in.op == mir::Op::Cast || in.op == mir::Op::Constant ||
                                            in.op == mir::Op::Load || in.op == mir::Op::Move;
                }
                if (!value_uses(in)) {
                    for (auto operand : in.operands) {
                        other[operand.value] = true;
                    }
                }
                for (auto output : in.outputs) {
                    other[output.value] = true;
                }
                if (in.place.base.is_local() && in.op != mir::Op::Drop) {
                    other[in.place.base.value] = true;
                }
            }
        }
        for (size_t i = 1; i < count; ++i) {
            const auto& local = function_->locals[i];
            ssa_locals_[i] = definitions[i] == 1 && pure[i] && !other[i] && !local.parameter &&
                             local.name.empty() && source_.types.scalar(local.type) &&
                             !source_.types.needs_drop(local.type);
        }
    }
    void coroutine_body(size_t index) {
        auto function = functions_[index];
        const auto& info = *function_->coroutine;
        const auto& frame = source_.types.coroutine(info.frame);
        auto state = function->getArg(0);
        coroutine_context_ = function->getArg(1);
        auto output = function->getArg(3);
        auto entry = llvm::BasicBlock::Create(context_, "entry", function);
        builder_.SetInsertPoint(entry);
        if (source_.target.os == OperatingSystem::Windows && function_->exported && !source_.main) {
            // DLL globals must initialize outside the loader lock, even on a foreign thread.
            runtime("_yugo_rt_windows_initialize", builder_.getVoidTy(), {});
        }
        begin_locals();
        out_slots();
        // Debuggers find resident locals relative to this spilled frame address.
        auto frame_address = builder_.CreateAlloca(builder_.getPtrTy(), nullptr, "frame.address");
        builder_.CreateStore(state, frame_address);
        std::vector<int64_t> slot_of(function_->locals.size(), -1);
        for (size_t k = 0; k < info.resident.size(); ++k) {
            slot_of[info.resident[k].value] = static_cast<int64_t>(k);
        }
        for (size_t i = 1; i < function_->locals.size(); ++i) {
            const auto& local = function_->locals[i];
            bool owned = local.convention == mir::Convention::Owned;
            if (slot_of[i] >= 0) {
                auto k = static_cast<size_t>(slot_of[i]);
                auto slot = frame_slot(state, frame.slots[k + 1]);
                // A borrowed parameter's slot holds its view; the view is the place.
                bool view = !owned && source_.types[local.type].kind != mir::TypeKind::Dynamic;
                locals_[i] =
                    view ? builder_.CreateLoad(builder_.getPtrTy(), slot, local.name) : slot;
                if (view) {
                    declare(i, frame_address,
                            {llvm::dwarf::DW_OP_deref, llvm::dwarf::DW_OP_plus_uconst,
                             frame.slots[k + 1], llvm::dwarf::DW_OP_deref});
                } else {
                    declare(i, frame_address,
                            {llvm::dwarf::DW_OP_deref, llvm::dwarf::DW_OP_plus_uconst,
                             frame.slots[k + 1]});
                }
                if (owned && source_.types.needs_drop(local.type)) {
                    live_[i] = frame_slot(state, frame.flags[k]);
                    declare_live(
                        i, frame_address,
                        {llvm::dwarf::DW_OP_deref, llvm::dwarf::DW_OP_plus_uconst, frame.flags[k]});
                }
                continue;
            }
            locals_[i] = builder_.CreateAlloca(type(local.type), nullptr, local.name);
            declare(i, locals_[i]);
            if (source_.types.needs_drop(local.type)) {
                live_[i] =
                    builder_.CreateAlloca(builder_.getInt1Ty(), nullptr, local.name + ".live");
                builder_.CreateStore(builder_.getInt1(false), live_[i]);
                declare_live(i, live_[i]);
            }
        }
        for (size_t b = 1; b < blocks_.size(); ++b) {
            blocks_[b] = llvm::BasicBlock::Create(context_, "bb" + std::to_string(b), function);
        }
        locate(mir::ScopeId{1}, function_->span);
        auto poll = frame.poll;
        coroutine_output_ = output;
        coroutine_poll_ = poll;
        auto policy = cfg::coroutine_policy(info.kind);
        auto current = builder_.CreateLoad(builder_.getInt32Ty(), state, "state");
        if (policy.fused) {
            // A finished generator keeps producing none.
            auto finished = llvm::BasicBlock::Create(context_, "finished", function);
            auto resumable = llvm::BasicBlock::Create(context_, "resumable", function);
            builder_.CreateCondBr(
                builder_.CreateICmpEQ(current, builder_.getInt32(frame_completed)), finished,
                resumable);
            builder_.SetInsertPoint(finished);
            store_case(poll, output, 0u);
            builder_.CreateRetVoid();
            builder_.SetInsertPoint(resumable);
        } else {
            guard(builder_.CreateICmpEQ(current, builder_.getInt32(frame_completed)),
                  function_->span, YUGO_TRAP_STATE,
                  info.kind == cfg::CoroutineKind::Future
                      ? std::string("a completed future was polled again")
                      : std::string("a completed ") + policy.noun + " was resumed again");
        }
        guard(builder_.CreateICmpEQ(current, builder_.getInt32(frame_running)), function_->span,
              YUGO_TRAP_STATE,
              info.kind == cfg::CoroutineKind::Future
                  ? std::string("a future was polled while it is running")
                  : std::string(cfg::coroutine_article(info.kind)) + policy.noun +
                        " was resumed while it is running");
        builder_.CreateStore(builder_.getInt32(frame_running), state);
        auto invalid = llvm::BasicBlock::Create(context_, "invalid.state", function);
        auto dispatch = builder_.CreateSwitch(current, invalid);
        for (size_t b = 1; b < blocks_.size(); ++b) {
            const auto& term = function_->blocks[b].terminator;
            if (term.kind != mir::TermKind::Suspend) {
                continue;
            }
            auto resume =
                llvm::BasicBlock::Create(context_, "resume" + std::to_string(b), function);
            dispatch->addCase(builder_.getInt32(static_cast<uint32_t>(b)), resume);
            builder_.SetInsertPoint(resume);
            builder_.CreateCondBr(function->getArg(2), blocks_[term.second.value],
                                  blocks_[term.first.value]);
        }
        builder_.SetInsertPoint(invalid);
        trap(function_->span, YUGO_TRAP_STATE, "invalid coroutine state");
        for (size_t b = 1; b < blocks_.size(); ++b) {
            builder_.SetInsertPoint(blocks_[b]);
            for (auto& in : function_->blocks[b].instructions) {
                locate(in.scope, in.span);
                instruction(in);
            }
            const auto& term = function_->blocks[b].terminator;
            locate(term.scope, term.span);
            switch (term.kind) {
            case mir::TermKind::Jump:
                builder_.CreateBr(blocks_[term.first.value]);
                break;
            case mir::TermKind::Branch:
                builder_.CreateCondBr(value(term.value), blocks_[term.first.value],
                                      blocks_[term.second.value]);
                break;
            case mir::TermKind::Suspend: {
                const auto& block = function_->blocks[b].instructions;
                auto last = block.empty() ? std::optional<mir::Op>{} : block.back().op;
                auto produced = last == mir::Op::CoroutineRequest ? cfg::StepCase::Requested
                                : last == mir::Op::CoroutineYield ? cfg::StepCase::Yielded
                                                                  : cfg::StepCase::Pending;
                builder_.CreateStore(builder_.getInt32(static_cast<uint32_t>(b)), state);
                store_case(poll, output, cfg::step_tag(info.kind, produced));
                builder_.CreateRetVoid();
                break;
            }
            case mir::TermKind::Return:
                builder_.CreateStore(builder_.getInt32(frame_completed), state);
                store_case(poll, output, 0u);
                if (term.value) {
                    builder_.CreateStore(value(term.value), payload_address(poll, output));
                }
                builder_.CreateRetVoid();
                break;
            case mir::TermKind::Cancel:
                builder_.CreateStore(builder_.getInt32(frame_completed), state);
                builder_.CreateRetVoid();
                break;
            case mir::TermKind::Unreachable:
                builder_.CreateUnreachable();
                break;
            default:
                break;
            }
        }
        coroutine_context_ = nullptr;
        coroutine_output_ = nullptr;
        coroutine_poll_ = {};
    }
    void body(size_t index) {
        function_ = &source_.functions[index];
        if (function_->external) {
            return;
        }
        pointer_guards_.reset(source_.types, *function_);
        ++functions_emitted_;
        described_ = debug_ && debug_->begin(mir::FunctionId{static_cast<uint32_t>(index)});
        // Prologue setup has no location, so debuggers stop at the first statement.
        builder_.SetCurrentDebugLocation(llvm::DebugLoc());
        emit_body(index);
        if (debug_) {
            debug_->end();
        }
        described_ = false;
        builder_.SetCurrentDebugLocation(llvm::DebugLoc());
    }
    void snapshot_column_parameters() {
        auto selected = column_parameter_fields(source_.types, *function_);
        for (size_t i = 1; i < selected.size(); ++i) {
            if (selected[i].empty()) {
                continue;
            }
            const auto& local = function_->locals[i];
            const auto& fields = source_.types.record(local.type).fields;
            llvm::Value* count = nullptr;
            llvm::Value* mismatch = builder_.getFalse();
            for (auto field : selected[i]) {
                auto pointer = builder_.CreateStructGEP(type(local.type), locals_[i],
                                                        field_element(local.type, field));
                auto descriptor = builder_.CreateLoad(type(fields[field].type), pointer);
                auto length = builder_.CreateExtractValue(descriptor, 1);
                if (!count) {
                    count = length;
                } else {
                    mismatch = builder_.CreateOr(mismatch, builder_.CreateICmpNE(length, count));
                }
                column_parameter_spans_[(uint64_t(i) << 32) | field] =
                    builder_.CreateInsertValue(descriptor, count, 1);
            }
            // A legitimate columns view has one row count. Check rather than assume
            // this for arbitrary input MIR before sharing bounds facts across fields.
            if (selected[i].size() > 1) {
                guard(mismatch, local.span, YUGO_TRAP_STATE, "inconsistent column view lengths");
            }
        }
    }
    // A large result can be built in the caller's slot. When returns use
    // different locals, only share it between private temporaries defined in
    // their own return blocks. Their lifetimes cannot overlap on any path.
    std::vector<bool> direct_returns() const {
        std::vector<bool> slots(function_->locals.size());
        mir::LocalId first;
        bool single = true;
        for (const auto& block : function_->blocks) {
            const auto& term = block.terminator;
            if (term.kind == mir::TermKind::Return && term.value) {
                single &= !first || first == term.value;
                first = term.value;
            }
        }
        if (single) {
            if (first && !function_->locals[first.value].parameter) {
                slots[first.value] = true;
            }
            return slots;
        }
        std::vector<bool> used(slots.size());
        for (const auto& block : function_->blocks) {
            const auto& term = block.terminator;
            bool defines_return = false;
            for (const auto& in : block.instructions) {
                if (in.result) {
                    auto i = in.result.value;
                    const auto& local = function_->locals[i];
                    if (term.kind == mir::TermKind::Return && term.value == in.result) {
                        defines_return = true;
                        slots[i] = !local.parameter &&
                                   local.origin == mir::LocalOrigin::Temporary &&
                                   local.name.empty();
                    } else {
                        used[i] = true;
                    }
                }
                for (auto id : in.operands) {
                    used[id.value] = true;
                }
                for (auto id : in.outputs) {
                    used[id.value] = true;
                }
                if (in.place.base.is_local()) {
                    used[in.place.base.value] = true;
                }
            }
            if (term.value && !defines_return) {
                used[term.value.value] = true;
            }
        }
        for (size_t i = 1; i < slots.size(); ++i) {
            slots[i] = slots[i] && !used[i];
        }
        return slots;
    }
    void emit_body(size_t index) {
        if (function_->coroutine) {
            coroutine_body(index);
            return;
        }
        if (function_->naked) {
            // No parameter storage, prologue, trace or tick: the assembly is the function.
            // LLVM forbids using a naked function's arguments; its sym operands are constants.
            builder_.SetInsertPoint(llvm::BasicBlock::Create(context_, "entry", functions_[index]));
            for (const auto& block : function_->blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op == mir::Op::Asm) {
                        asm_call(in, {});
                    }
                }
            }
            builder_.CreateUnreachable();
            return;
        }
        auto function = functions_[index];
        auto plan = abi_signature(function_->result, function_->parameters);
        std::vector<unsigned> first_argument;
        for (unsigned i = 0, argument = plan.result.indirect ? 1 : 0; i < plan.parameters.size();
             ++i) {
            first_argument.push_back(argument);
            argument += plan.parameters[i].split ? 2 : 1;
        }
        first_argument_ = first_argument;
        auto return_slots = plan.result.by_address ? direct_returns() : std::vector<bool>{};
        auto entry = llvm::BasicBlock::Create(context_, "entry", function);
        builder_.SetInsertPoint(entry);
        if (source_.target.os == OperatingSystem::Windows && function_->exported && !source_.main) {
            // DLL globals must initialize outside the loader lock, even on a foreign thread.
            runtime("_yugo_rt_windows_initialize", builder_.getVoidTy(), {});
        }
        begin_locals();
        out_slots();
        // Parameter setup is compiler-generated (line 0), so the prologue ends at the
        // first statement after every parameter is stored: function breakpoints then
        // stop at that statement with valid parameters.
        locate_prologue();
        for (size_t i = 1; i < function_->locals.size(); ++i) {
            const auto& local = function_->locals[i];
            if (local.parameter && local.convention != mir::Convention::Owned) {
                auto incoming = function->getArg(first_argument[i - 1]);
                if (source_.types[local.type].kind == mir::TypeKind::Dynamic) {
                    locals_[i] = builder_.CreateAlloca(type(local.type), nullptr, local.name);
                    builder_.CreateStore(incoming, locals_[i]);
                    declare(i, locals_[i]);
                } else {
                    locals_[i] = incoming;
                    // The view is spilled in every build so debuggers can reach the
                    // referenced value; optimization removes the dead store.
                    auto view =
                        builder_.CreateAlloca(builder_.getPtrTy(), nullptr, local.name + ".view");
                    builder_.CreateStore(incoming, view);
                    declare(i, view, {llvm::dwarf::DW_OP_deref});
                }
            } else if ((local.parameter && plan.parameters[i - 1].by_address) ||
                       (plan.result.by_address && return_slots[i])) {
                locals_[i] =
                    local.parameter ? function->getArg(first_argument[i - 1]) : function->getArg(0);
                auto view =
                    builder_.CreateAlloca(builder_.getPtrTy(), nullptr, local.name + ".storage");
                builder_.CreateStore(locals_[i], view);
                declare(i, view, {llvm::dwarf::DW_OP_deref});
                if (source_.types.needs_drop(local.type)) {
                    live_[i] =
                        builder_.CreateAlloca(builder_.getInt1Ty(), nullptr, local.name + ".live");
                    builder_.CreateStore(builder_.getInt1(local.parameter), live_[i]);
                    declare_live(i, live_[i]);
                }
            } else if (unmentioned_[i]) {
                continue;
            } else if (homes_[i].owner) {
                if (source_.types.needs_drop(local.type)) {
                    live_[i] =
                        builder_.CreateAlloca(builder_.getInt1Ty(), nullptr, local.name + ".live");
                    builder_.CreateStore(builder_.getInt1(false), live_[i]);
                }
            } else if (!ssa_locals_[i]) {
                auto slot = builder_.CreateAlloca(type(local.type), nullptr, local.name);
                locals_[i] = slot;
                if (!optimizing_ && !local.parameter && local.name.empty() &&
                    local.origin == mir::LocalOrigin::Temporary) {
                    PromoteTemporarySlots::mark(slot);
                }
                if (local.parameter) {
                    auto parameter = plan.parameters[i - 1];
                    llvm::Value* incoming = function->getArg(first_argument[i - 1]);
                    // Darwin arm64 SelectionDAG can elide a store of an aggregate
                    // argument and use its incoming stack slots as local storage.
                    // Narrow fields occupy word slots there, unlike their packed
                    // local offsets. Materialize the value before the O0 spill.
                    if (!optimizing_ && incoming->getType()->isAggregateType() &&
                        target_c_abi(source_.target) == CAbi::DarwinAapcs64) {
                        incoming = builder_.CreateFreeze(incoming);
                    }
                    if (parameter.split) {
                        auto span = builder_.CreateInsertValue(
                            llvm::UndefValue::get(parameter.machine), incoming, 0);
                        incoming = builder_.CreateInsertValue(
                            span, function->getArg(first_argument[i - 1] + 1), 1);
                        incoming =
                            abi_coerce(incoming, type(local.type), 0, parameter.coerce_offset);
                    } else {
                        incoming = parameter.indirect
                                       ? builder_.CreateLoad(type(local.type), incoming)
                                       : abi_coerce(incoming, type(local.type), 0,
                                                    parameter.coerce_offset);
                    }
                    builder_.CreateStore(incoming, locals_[i]);
                }
                declare(i, locals_[i]);
                if (source_.types.needs_drop(local.type)) {
                    live_[i] =
                        builder_.CreateAlloca(builder_.getInt1Ty(), nullptr, local.name + ".live");
                    builder_.CreateStore(builder_.getInt1(local.parameter), live_[i]);
                    declare_live(i, live_[i]);
                }
            }
        }
        for (size_t i = 1; i < function_->locals.size(); ++i) {
            if (homes_[i].owner) {
                home_address(mir::LocalId{static_cast<uint32_t>(i)});
            }
        }
        snapshot_column_parameters();
        for (size_t b = 1; b < blocks_.size(); ++b) {
            blocks_[b] = llvm::BasicBlock::Create(context_, "bb" + std::to_string(b), function);
        }
        trace_name_ = nullptr;
        if (traced(*function_)) {
            trace_name_ = builder_.CreateGlobalString(function_->name, "yugo.trace.name");
            runtime("_yugo_rt_trace_enter", builder_.getVoidTy(), {trace_name_});
        }
        builder_.CreateBr(blocks_[1]);
        for (auto b : emission_order()) {
            builder_.SetInsertPoint(blocks_[b]);
            pointer_guards_.begin(b);
            for (auto& in : function_->blocks[b].instructions) {
                locate(in.scope, in.span);
                instruction(in);
                pointer_guards_.advance(in);
            }
            if (const auto& body = function_->blocks[b].instructions;
                !body.empty() && body.back().tail) {
                continue;
            }
            const auto& term = function_->blocks[b].terminator;
            locate(term.scope, term.span);
            switch (term.kind) {
            case mir::TermKind::Jump:
                builder_.CreateBr(blocks_[term.first.value]);
                break;
            case mir::TermKind::Branch:
                builder_.CreateCondBr(value(term.value), blocks_[term.first.value],
                                      blocks_[term.second.value]);
                break;
            case mir::TermKind::Return:
                if (trace_name_) {
                    runtime("_yugo_rt_trace_exit", builder_.getVoidTy(), {trace_name_});
                }
                if (term.value) {
                    if (plan.result.by_address) {
                        if (!return_slots[term.value.value]) {
                            copy_value(function->getArg(0), locals_[term.value.value],
                                       function_->result);
                        }
                        builder_.CreateRetVoid();
                    } else if (plan.result.indirect) {
                        builder_.CreateStore(value(term.value), function->getArg(0));
                        builder_.CreateRetVoid();
                    } else {
                        builder_.CreateRet(abi_coerce(value(term.value), plan.result.machine,
                                                      plan.result.coerce_offset));
                    }
                } else {
                    builder_.CreateRetVoid();
                }
                break;
            case mir::TermKind::Unreachable:
                builder_.CreateUnreachable();
                break;
            default:
                break;
            }
        }
    }
    void report_function_sizes(const std::unordered_map<std::string, size_t>& unoptimized) {
        std::unordered_map<std::string, size_t> optimized;
        for (auto& function : module_) {
            optimized[function.getName().str()] = function.getInstructionCount();
        }
        std::vector<std::pair<size_t, std::string>> largest;
        size_t total = 0, total_after = 0;
        for (const auto& [name, count] : unoptimized) {
            largest.emplace_back(count, name);
            total += count;
        }
        for (const auto& [name, count] : optimized) {
            total_after += count;
        }
        std::sort(largest.begin(), largest.end(), std::greater<>());
        auto& out = llvm::errs();
        out << "llvm-ir-size: " << total << " instructions before optimization, " << total_after
            << " after\n";
        for (size_t i = 0; i < largest.size() && i < 40; ++i) {
            auto found = optimized.find(largest[i].second);
            out << "llvm-ir-size: " << largest[i].first << " "
                << (found == optimized.end() ? 0 : found->second) << " " << largest[i].second
                << "\n";
        }
    }
    // Control fields never overlap payload bytes and are reached only through tagged
    // control helpers. Runtime calls, bulk memory operations and atomics stay untagged,
    // so TBAA cannot hide their writes. Reinterpreting handles grants no control access.
    void tag_value_accesses() {
        for (auto& function : module_) {
            for (auto& block : function) {
                for (auto& instruction : block) {
                    if ((llvm::isa<llvm::LoadInst>(instruction) ||
                         llvm::isa<llvm::StoreInst>(instruction)) &&
                        !instruction.getMetadata(llvm::LLVMContext::MD_tbaa)) {
                        instruction.setMetadata(llvm::LLVMContext::MD_tbaa, value_tbaa_);
                    }
                }
            }
        }
    }
    // The feature set is authoritative: features it lacks are disabled, whatever the CPU
    // name would imply.
    std::string llvm_cpu_features(CpuFeatures features) const {
        std::string text;
        for (const auto& info : cpu_feature_table()) {
            if (!info.available_on(source_.target.architecture) || info.llvm.empty()) {
                continue;
            }
            text += text.empty() ? "" : ",";
            text += (features.contains(info.feature) ? "+" : "-") + std::string(info.llvm);
        }
        // LLVM models CRC32 separately from SSE4.2; the CPUID SSE4.2 bit promises both.
        if (is_x86(source_.target.architecture)) {
            text += features.contains(CpuFeature::Sse42) ? ",+crc32" : ",-crc32";
        }
        if (source_.target.architecture == Architecture::Arm64 &&
            source_.target.environment == Environment::BareMetal) {
            // LLVM gates SMC on +el3 even for an EL1 guest calling firmware.
            // Permit the mnemonic without enabling FP/SIMD or changing hosted targets.
            text += ",+el3";
        }
        if (source_.target.architecture == Architecture::Arm64 &&
            source_.target.os != OperatingSystem::MacOS &&
            target_reserves_platform_register(source_.target)) {
            text += ",+reserve-x18";
        }
        if (source_.target.architecture == Architecture::X86) {
            text += ",+cx8,+x87";
            if (!features.contains(CpuFeature::Sse2)) {
                text += ",-mmx,-sse,-sse2";
            }
        }
        if (!source_.target.simd && source_.target.architecture == Architecture::Arm64) {
            text += ",-fp-armv8,-neon";
        }
        if (strict_align_) {
            text += ",+strict-align";
        }
        return text;
    }
    // Per-function target-features replaces the target machine's list, so repeat the
    // complete build feature set before adding function-specific features.
    void cpu_attributes() {
        auto build = llvm_cpu_features(source_.target.cpu_features);
        for (auto& function : module_) {
            if (!function.isDeclaration()) {
                function.addFnAttr("target-cpu", source_.target.cpu);
                if (!build.empty()) {
                    function.addFnAttr("target-features", build);
                }
            }
        }
        for (size_t i = 1; i < functions_.size(); ++i) {
            if (functions_[i] && !functions_[i]->isDeclaration() &&
                !source_.functions[i].cpu_features.empty()) {
                functions_[i]->addFnAttr("target-features",
                                         llvm_cpu_features(source_.target.cpu_features |
                                                           source_.functions[i].cpu_features));
            }
        }
    }
    // Frame chains and unwind tables must exist independently of debug information
    // so runtime backtraces and profilers can walk generated frames.
    void unwind_attributes() {
        // Without runtime unwinding, nounwind is required even on glue; otherwise LLVM
        // still emits .eh_frame.
        if (source_.target.is_wasm()) {
            return;
        }
        bool tables = source_.target.has_runtime();
        for (auto& function : module_) {
            // A naked function has no frame and no unwind information to describe.
            if (!function.isDeclaration() && !function.hasFnAttribute(llvm::Attribute::Naked)) {
                function.addFnAttr("frame-pointer", "non-leaf");
                if (tables) {
                    function.setUWTableKind(llvm::UWTableKind::Async);
                } else {
                    function.addFnAttr(llvm::Attribute::NoUnwind);
                }
            }
        }
        module_.setFramePointer(llvm::FramePointerKind::NonLeaf);
        if (tables) {
            module_.setUwtable(llvm::UWTableKind::Async);
        }
    }
    void branch_protection() {
        if (!sign_return_address_ && !branch_targets_) {
            return;
        }
        for (auto& function : module_) {
            if (function.isDeclaration() || function.hasFnAttribute(llvm::Attribute::Naked)) {
                continue;
            }
            if (sign_return_address_) {
                function.addFnAttr("sign-return-address", "non-leaf");
                function.addFnAttr("sign-return-address-key", "a_key");
            }
            if (branch_targets_) {
                function.addFnAttr("branch-target-enforcement");
            }
        }
        if (branch_targets_) {
            module_.addModuleFlag(llvm::Module::Min, "branch-target-enforcement", 2);
        }
        if (sign_return_address_) {
            module_.addModuleFlag(llvm::Module::Min, "sign-return-address", 2);
        }
    }
    // Reject floating and vector types before LLVM can introduce soft-float calls or
    // scalarize operations forbidden by the target.
    bool no_vector_types() {
        auto bad = [&](llvm::Type* type) {
            if (source_.target.is_wasm() && (type->isFloatTy() || type->isDoubleTy())) {
                return false;
            }
            return type->isVectorTy() || type->isFloatingPointTy();
        };
        for (auto& function : module_) {
            for (auto& block : function) {
                for (auto& instruction : block) {
                    bool found = bad(instruction.getType());
                    for (auto& operand : instruction.operands()) {
                        found = found || bad(operand->getType());
                    }
                    if (found) {
                        diagnostics_.error("E0902", {},
                                           "internal: '" + function.getName().str() +
                                               "' uses floating-point or vector values in a "
                                               "build without FP/SIMD registers");
                        return false;
                    }
                }
            }
        }
        return true;
    }
    // Accesses use MIR types, so static storage may use packed byte runs and relocation slots.
    llvm::Type* static_type(mir::GlobalId global, llvm::Type* storage) {
        const auto& data = source_.statics[global.value];
        if (data.bytes.empty() && data.relocations.empty()) {
            return storage;
        }
        auto size = layouts_.layout(source_.globals[global.value].type).value().size;
        if (data.relocations.empty()) {
            return llvm::ArrayType::get(builder_.getInt8Ty(), size);
        }
        std::vector<llvm::Type*> fields;
        uint64_t at = 0;
        for (const auto& relocation : data.relocations) {
            if (relocation.offset > at) {
                fields.push_back(
                    llvm::ArrayType::get(builder_.getInt8Ty(), relocation.offset - at));
            }
            fields.push_back(builder_.getPtrTy());
            at = relocation.offset + relocation.bytes(source_.target.layout);
        }
        if (size > at) {
            fields.push_back(llvm::ArrayType::get(builder_.getInt8Ty(), size - at));
        }
        return llvm::StructType::get(context_, fields, true);
    }
    void static_contents() {
        std::vector<llvm::GlobalVariable*> strings(source_.static_strings.size());
        auto pointer = [&](const mir::Relocation& relocation) -> llvm::Constant* {
            llvm::Constant* base = nullptr;
            if (relocation.kind == mir::Relocation::Kind::Function) {
                return declared(relocation.target);
            }
            if (relocation.kind == mir::Relocation::Kind::Global) {
                base = global(relocation.target);
            } else {
                auto& literal = strings[relocation.target];
                if (!literal) {
                    auto text = llvm::ConstantDataArray::getString(
                        context_, source_.static_strings[relocation.target]);
                    literal = new llvm::GlobalVariable(module_, text->getType(), true,
                                                       llvm::GlobalValue::PrivateLinkage, text,
                                                       "yugo.static_string");
                    literal->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
                    literal->setAlignment(llvm::Align(1));
                }
                base = literal;
            }
            if (!relocation.addend) {
                return base;
            }
            return llvm::ConstantExpr::getInBoundsGetElementPtr(
                builder_.getInt8Ty(), base, builder_.getInt64(relocation.addend));
        };
        for (size_t g = 1; g < globals_.size(); ++g) {
            const auto& data = source_.statics[g];
            if (!data.present || source_.globals[g].external || !owns(source_.globals[g])) {
                continue;
            }
            auto* storage = globals_[g];
            auto* value_type = storage->getValueType();
            if (data.bytes.empty() && data.relocations.empty()) {
                storage->setInitializer(llvm::Constant::getNullValue(value_type));
                continue;
            }
            auto size = layouts_.layout(source_.globals[g].type).value().size;
            std::vector<uint8_t> bytes = data.bytes;
            bytes.resize(size, 0);
            auto run = [&](uint64_t begin, uint64_t end) {
                return llvm::ConstantDataArray::get(
                    context_, llvm::ArrayRef<uint8_t>(bytes.data() + begin, end - begin));
            };
            if (data.relocations.empty()) {
                storage->setInitializer(run(0, size));
                continue;
            }
            std::vector<llvm::Constant*> fields;
            uint64_t at = 0;
            for (const auto& relocation : data.relocations) {
                if (relocation.offset > at) {
                    fields.push_back(run(at, relocation.offset));
                }
                fields.push_back(pointer(relocation));
                at = relocation.offset + relocation.bytes(source_.target.layout);
            }
            if (size > at) {
                fields.push_back(run(at, size));
            }
            storage->setInitializer(
                llvm::ConstantStruct::get(llvm::cast<llvm::StructType>(value_type), fields));
        }
    }
    void place(llvm::GlobalObject& object, const cfg::Placement& placement) {
        if (!placement.section.empty()) {
            object.setSection(placement.section);
        }
        if (placement.retained) {
            llvm::appendToUsed(module_, {&object});
        } else if (placement.used) {
            llvm::appendToCompilerUsed(module_, {&object});
        }
    }
    // Statically linked objects resolve every symbol within the image or module: without
    // dso_local, LLVM would still reach external data through the GOT (clang's -fno-PIE).
    void static_symbols() {
        if (source_.target.has_runtime()) {
            return;
        }
        for (auto& function : module_) {
            if (!function.isIntrinsic()) {
                function.setDSOLocal(true);
                if (source_.target.is_wasm()) {
                    // Host imports can share names with libc functions but have arbitrary behavior.
                    function.addFnAttr("no-builtins");
                }
            }
        }
        for (auto& global : module_.globals()) {
            if (!global.getName().starts_with("llvm.")) {
                global.setDSOLocal(true);
            }
        }
    }
    // Debug info, raw offsets and value renderers use MIR member offsets directly.
    bool member_offsets_agree(mir::TypeId id, llvm::Type* lowered) {
        auto kind = source_.types[id].kind;
        auto structure = llvm::dyn_cast<llvm::StructType>(lowered);
        if (kind == mir::TypeKind::Enum) {
            auto shape = enum_shape(id);
            if (shape.kind == cfg::EnumShape::Kind::Represented) {
                return lowered->isIntegerTy();
            }
            if (shape.kind == cfg::EnumShape::Kind::Niche) {
                return lowered ==
                       type(source_.types.enumeration(id).variants[shape.dataful].payload);
            }
            return structure &&
                   module_.getDataLayout().getStructLayout(structure)->getElementOffset(1) ==
                       shape.payload_offset;
        }
        if ((kind != mir::TypeKind::Record && kind != mir::TypeKind::Tuple) ||
            source_.types.record(id).c_layout.explicit_layout ||
            source_.types.record(id).c_layout.opaque || source_.types.record(id).union_layout ||
            source_.types.record(id).simd) {
            return true;
        }
        const auto& offsets = layouts_.field_offsets(id);
        bool aligned = source_.types.record(id).alignment != 0;
        if (!structure || offsets.size() + aligned != structure->getNumElements()) {
            return false;
        }
        auto layout = module_.getDataLayout().getStructLayout(structure);
        for (unsigned i = 0; i < offsets.size(); ++i) {
            if (layout->getElementOffset(field_element(id, i)) != offsets[i]) {
                return false;
            }
        }
        return true;
    }
    void emit_reachable_bodies() {
        llvm::SmallPtrSet<llvm::Constant*, 32> seen;
        llvm::SmallVector<llvm::Constant*, 64> work;
        auto enter = [&](llvm::Value* value) {
            auto constant = llvm::dyn_cast<llvm::Constant>(value);
            if (constant &&
                (llvm::isa<llvm::GlobalValue>(constant) || constant->getNumOperands() != 0) &&
                seen.insert(constant).second) {
                work.push_back(constant);
            }
        };
        for (auto& global : module_.global_values()) {
            if (!global.hasLocalLinkage()) {
                enter(&global);
            }
        }
        while (!work.empty()) {
            auto value = work.pop_back_val();
            if (auto function = llvm::dyn_cast<llvm::Function>(value)) {
                if (auto found = definitions_.find(function); found != definitions_.end()) {
                    body(found->second);
                }
                for (auto& block : *function) {
                    for (auto& instruction : block) {
                        for (auto& operand : instruction.operands()) {
                            enter(operand);
                        }
                    }
                }
            }
            for (auto& operand : value->operands()) {
                enter(operand);
            }
        }
        if (unit_) {
            // Internal copies encourage LLVM to inline across modules; linkonce definitions inhibit
            // that optimization. Optimized units therefore keep one copy per using unit.
            for (size_t i = 1; i < functions_.size(); ++i) {
                if (functions_[i] && !functions_[i]->isDeclaration() &&
                    emission(source_.functions[i]) == Emission::Shared && !optimizing_) {
                    auto* shared = functions_[i];
                    shared->setLinkage(llvm::GlobalValue::LinkOnceODRLinkage);
                    shared->setVisibility(llvm::GlobalValue::HiddenVisibility);
                    // COFF needs a named COMDAT to coalesce the same specialization
                    // emitted by several module objects. Linkage alone is insufficient.
                    if (source_.target.os == OperatingSystem::Windows) {
                        shared->setComdat(module_.getOrInsertComdat(shared->getName()));
                    }
                }
                // Another module's inlinable body: this object never defines it.
                if (functions_[i] && !functions_[i]->isDeclaration() &&
                    emission(source_.functions[i]) == Emission::Available) {
                    functions_[i]->setLinkage(llvm::GlobalValue::AvailableExternallyLinkage);
                }
            }
        }
    }
    unsigned codegen_parts(size_t per_part) const {
        size_t instructions = 0;
        for (const auto& function : module_) {
            for (const auto& block : function) {
                instructions += block.size();
            }
        }
        if (!module_.getModuleInlineAsm().empty()) {
            return 1;
        }
        return static_cast<unsigned>(
            std::clamp<size_t>(instructions / std::max<size_t>(per_part, 1), 1, 16));
    }
    // Split parts travel as bitcode because SplitModule shares this LLVM context;
    // each codegen worker needs its own context and target machine.
    std::vector<std::string> split_codegen(unsigned parts, unsigned jobs) {
        struct Part {
            std::string bitcode, object;
            std::vector<AsmProblem> problems;
            std::vector<FrameProblem> frames;
            bool done = false;
        };
        std::vector<Part> work;
        llvm::SplitModule(module_, parts, [&](std::unique_ptr<llvm::Module> part) {
            work.emplace_back();
            llvm::raw_string_ostream stream(work.back().bitcode);
            llvm::WriteBitcodeToFile(*part, stream);
        });
        std::atomic<size_t> next{0};
        auto body = [&](unsigned) {
            for (auto index = next.fetch_add(1); index < work.size(); index = next.fetch_add(1)) {
                auto& part = work[index];
                llvm::LLVMContext context;
                context.setDiscardValueNames(true);
                context.setDiagnosticHandler(
                    std::make_unique<CodegenDiagnostics>(part.problems, part.frames));
                auto parsed =
                    llvm::parseBitcodeFile(llvm::MemoryBufferRef(part.bitcode, "part"), context);
                if (!parsed) {
                    llvm::consumeError(parsed.takeError());
                    continue;
                }
                auto machine = make_target_();
                llvm::SmallVector<char, 0> bytes;
                llvm::raw_svector_ostream stream(bytes);
                llvm::legacy::PassManager passes;
                if (!machine || machine->addPassesToEmitFile(passes, stream, nullptr,
                                                             llvm::CodeGenFileType::ObjectFile)) {
                    continue;
                }
                passes.run(**parsed);
                part.object.assign(bytes.begin(), bytes.end());
                part.done = true;
            }
        };
        run_workers(std::min<unsigned>(worker_count(jobs), static_cast<unsigned>(work.size())),
                    body);
        std::vector<std::string> objects;
        for (auto& part : work) {
            if (!part.done) {
                return {};
            }
            asm_problems_.insert(asm_problems_.end(), part.problems.begin(), part.problems.end());
            objects.push_back(std::move(part.object));
        }
        return objects;
    }
    // Unused declarations, witness tables and generated glue retain internal linkage.
    // GlobalDCE removes them at every optimization level, including entire dead cycles.
    void remove_unreferenced() {
        llvm::LoopAnalysisManager loops;
        llvm::FunctionAnalysisManager functions;
        llvm::CGSCCAnalysisManager cgscc;
        llvm::ModuleAnalysisManager modules;
        llvm::PassBuilder passes(target_.get());
        passes.registerModuleAnalyses(modules);
        passes.registerCGSCCAnalyses(cgscc);
        passes.registerFunctionAnalyses(functions);
        passes.registerLoopAnalyses(loops);
        passes.crossRegisterProxies(loops, functions, cgscc, modules);
        llvm::ModulePassManager pipeline;
        pipeline.addPass(llvm::GlobalDCEPass());
        pipeline.run(module_, modules);
    }
    void inline_always() {
        llvm::LoopAnalysisManager loops;
        llvm::FunctionAnalysisManager functions;
        llvm::CGSCCAnalysisManager cgscc;
        llvm::ModuleAnalysisManager modules;
        llvm::PassBuilder passes(target_.get());
        passes.registerModuleAnalyses(modules);
        passes.registerCGSCCAnalyses(cgscc);
        passes.registerFunctionAnalyses(functions);
        passes.registerLoopAnalyses(loops);
        passes.crossRegisterProxies(loops, functions, cgscc, modules);
        llvm::ModulePassManager pipeline;
        pipeline.addPass(llvm::AlwaysInlinerPass(false));
        pipeline.addPass(llvm::createModuleToFunctionPassAdaptor(PromoteTemporarySlots()));
        pipeline.addPass(llvm::createModuleToFunctionPassAdaptor(FormConstantSwitches()));
        pipeline.run(module_, modules);
    }
    bool check() {
        std::string message;
        llvm::raw_string_ostream stream(message);
        if (llvm::verifyModule(module_, &stream)) {
            diagnostics_.error("E0902", {}, "LLVM verification failed: " + message);
            return false;
        }
        return true;
    }

    llvm::Function* declare(size_t i) {
        const auto& fn = source_.functions[i];
        if (fn.dynamic_interface) {
            return nullptr;
        }
        if (fn.coroutine) {
            // step(frame, context, cancel, output) resumes or cancels in place.
            auto pointer = builder_.getPtrTy();
            functions_[i] = llvm::Function::Create(
                llvm::FunctionType::get(builder_.getVoidTy(),
                                        {pointer, pointer, builder_.getInt1Ty(), pointer}, false),
                llvm::Function::InternalLinkage, fn.symbol + ".step", module_);
            functions_[i]->addFnAttr(llvm::Attribute::NoUnwind);
            function_names_[i] = functions_[i]->getName().str();
            if (unit_ && emission(fn) != Emission::Shared) {
                link_across_units(functions_[i]);
            }
            return declared_function(i, fn);
        }
        functions_[i] = llvm::Function::Create(
            signature(fn),
            !fn.external && !fn.exported && &fn != machine_root_ ? llvm::Function::InternalLinkage
            : fn.placement.weak                                  ? llvm::Function::WeakAnyLinkage
                                                                 : llvm::Function::ExternalLinkage,
            fn.symbol, module_);
        functions_[i]->addFnAttr(llvm::Attribute::NoUnwind);
        function_names_[i] = functions_[i]->getName().str();
        if (unit_ && !fn.external && emission(fn) != Emission::Shared) {
            if (!fn.exported) {
                link_across_units(functions_[i]);
            } else if (emission(fn) == Emission::Declare) {
                functions_[i]->setLinkage(llvm::Function::ExternalLinkage);
            }
        }
        if (emission(fn) != Emission::Declare && emission(fn) != Emission::Available) {
            place(*functions_[i], fn.placement);
            if (fn.exported && source_.target.os == OperatingSystem::Windows && !source_.main) {
                functions_[i]->setDLLStorageClass(llvm::GlobalValue::DLLExportStorageClass);
            }
        }
        if (fn.placement.alignment) {
            functions_[i]->setAlignment(llvm::Align(fn.placement.alignment));
        }
        if (&fn == machine_root_) {
            functions_[i]->addFnAttr(llvm::Attribute::NoInline);
        } else if (fn.inline_policy == cfg::InlinePolicy::Always) {
            functions_[i]->addFnAttr(llvm::Attribute::AlwaysInline);
        } else if (fn.inline_policy == cfg::InlinePolicy::Available) {
            functions_[i]->addFnAttr(llvm::Attribute::InlineHint);
        } else if (fn.inline_policy == cfg::InlinePolicy::Never) {
            functions_[i]->addFnAttr(llvm::Attribute::NoInline);
        }
        if (fn.cold) {
            functions_[i]->addFnAttr(llvm::Attribute::Cold);
            if (optimizing_) {
                functions_[i]->addFnAttr(llvm::Attribute::OptimizeForSize);
            }
        }
        if (fn.result == mir::builtin(mir::Builtin::Never)) {
            functions_[i]->addFnAttr(llvm::Attribute::NoReturn);
        }
        // An environment's own memcpy and friends, written in Yugo: LLVM must not turn
        // their loops into calls to themselves.
        if (fn.exported &&
            (fn.symbol == "memcpy" || fn.symbol == "memmove" || fn.symbol == "memset" ||
             fn.symbol == "memcmp" || fn.symbol == "bcmp")) {
            functions_[i]->addFnAttr("no-builtins");
        }
        if (fn.naked) {
            functions_[i]->addFnAttr(llvm::Attribute::Naked);
            functions_[i]->addFnAttr(llvm::Attribute::NoInline);
        }
        const auto plan = abi_signature(fn.result, fn.parameters, fn.variadic, fn.stdcall);
        if (&fn == machine_root_ && machine_abi_) {
            record_machine_abi(plan);
        }
        abi_attributes(functions_[i], plan);
        return declared_function(i, fn);
    }
    llvm::Function* declared_function(size_t i, const mir::Function& fn) {
        if (!fn.external && emission(fn) != Emission::Declare) {
            definitions_.try_emplace(functions_[i], i);
            if (lazy_ && debug_) {
                debug_->describe(mir::FunctionId{static_cast<uint32_t>(i)}, functions_[i]);
            }
        }
        return functions_[i];
    }
    llvm::Function* declared(size_t i) {
        return functions_[i] ? functions_[i] : declare(i);
    }
    bool lazy_ = false;
    bool optimizing_ = false;
    llvm::DenseMap<llvm::Function*, size_t> definitions_;

  public:
    // Release debug metadata before the context that owns it. Member destruction
    // order alone would leave debug_ untracking freed metadata.
    ~Emitter() {
        debug_.reset();
    }
    Emitter(const mir::Module& source, const Sources& sources, Diagnostics& diagnostics)
        : source_(source), sources_(sources), diagnostics_(diagnostics),
          layouts_(source.types, source.target), types_(source.types.size()),
          functions_(source.functions.size()), function_names_(source.functions.size()),
          globals_(source.globals.size()), global_ready_(source.globals.size()),
          drop_functions_(source.types.size()), retain_functions_(source.types.size()) {}
    struct PhaseClock {
        std::vector<BackendPhase> phases;
        std::chrono::steady_clock::time_point last = std::chrono::steady_clock::now();
        void mark(const char* name) {
            auto now = std::chrono::steady_clock::now();
            phases.push_back({name, std::chrono::duration<double, std::milli>(now - last).count()});
            last = now;
        }
    };
    BackendOutput run(const BackendOptions& options) {
        PhaseClock clock;
        auto output = emit(options, clock);
        output.phases = std::move(clock.phases);
        output.functions_emitted = functions_emitted_;
        return output;
    }
    BackendOutput emit(const BackendOptions& options, PhaseClock& clock) {
        // Native objects do not expose LLVM temporary names; source names remain in
        // DWARF. Keep readable local names for --emit-llvm and embedding IR output.
        context_.setDiscardValueNames(options.kind != OutputKind::LLVM);
        unit_ = options.unit;
        if (options.machine_root) {
            if (options.machine_root.value >= source_.functions.size() ||
                source_.target.architecture != Architecture::Arm64) {
                diagnostics_.error("E0901", {}, "invalid ARM64 machine proof root");
                return {};
            }
            machine_root_ = &source_.functions.at(options.machine_root.value);
            machine_abi_ = options.machine_abi;
            machine_annotations_ = options.machine_annotations;
        }
        if (!(options.unit && options.verified) && !mir::verify(source_, diagnostics_)) {
            return {};
        }
        if (needs_bundle(options.device) && !valid_bundle(*options.device)) {
            diagnostics_.error("E0622", {}, "inconsistent GPU images or kernel argument layouts");
            return {};
        }
        static std::once_flag initialized;
        std::call_once(initialized, [] {
            LLVMInitializeAArch64TargetInfo();
            LLVMInitializeAArch64Target();
            LLVMInitializeAArch64TargetMC();
            LLVMInitializeAArch64AsmPrinter();
            LLVMInitializeAArch64AsmParser();
            LLVMInitializeX86TargetInfo();
            LLVMInitializeX86Target();
            LLVMInitializeX86TargetMC();
            LLVMInitializeX86AsmPrinter();
            LLVMInitializeX86AsmParser();
#ifdef YUGO_LLVM_WASM
            LLVMInitializeWebAssemblyTargetInfo();
            LLVMInitializeWebAssemblyTarget();
            LLVMInitializeWebAssemblyTargetMC();
            LLVMInitializeWebAssemblyAsmPrinter();
#endif
        });
        if (source_.target.is_wasm()) {
#ifndef YUGO_LLVM_WASM
            diagnostics_.error("E0300", {},
                               "wasm32 code generation needs LLVM with the "
                               "WebAssembly target; use --check or --emit-mir");
            return {};
#endif
            if (options.strict_align || options.sign_return_address || options.branch_targets ||
                options.instrument_functions || options.device || options.stack_report ||
                options.max_frame) {
                diagnostics_.error("E0842", {},
                                   "wasm32 does not support native code protection, "
                                   "instrumentation, GPU or stack reports");
                return {};
            }
        }
        const auto& architecture = architecture_info(source_.target.architecture);
        if (!architecture.native_codegen ||
            (is_x86(source_.target.architecture) && !source_.target.has_runtime())) {
            diagnostics_.error("E0300", {},
                               std::string(architecture.name) +
                                   " is recognized for checking, but native code generation "
                                   "is not implemented; use --check or --emit-mir");
            return {};
        }
        llvm::Triple triple(llvm::Triple::normalize(target_llvm_triple(source_.target)));
        if ((!triple.isAArch64() && !triple.isX86() && !source_.target.is_wasm()) ||
            (source_.target.has_runtime() && !triple.isOSDarwin() && !triple.isOSLinux() &&
             !triple.isOSWindows())) {
            diagnostics_.error(
                "E0300", {},
                "this backend supports x86 macOS/Linux/Windows and arm64 macOS, Linux and "
                "environments without the Yugo runtime");
            return {};
        }
        std::string error;
        const auto* target = llvm::TargetRegistry::lookupTarget(triple, error);
        if (!target) {
            diagnostics_.error("E0300", {}, error);
            return {};
        }
        auto level = options.optimization == 0 ? llvm::CodeGenOptLevel::None
                                               : llvm::CodeGenOptLevel::Default;
        // Only build-wide FP16 support selects native half arithmetic; per-function features
        // must not change this lowering.
        fullfp16_ = source_.target.cpu_features.contains(CpuFeature::Fp16) && source_.target.simd;
        sign_return_address_ = options.sign_return_address;
        branch_targets_ = options.branch_targets;
        strict_align_ = options.strict_align;
        trap_messages_ = options.trap_messages;
        if (trap_messages_ == TrapMessages::Default) {
            trap_messages_ = source_.target.is_wasm() ? TrapMessages::None
                             : environment_info(source_.target.environment).trap_text
                                 ? TrapMessages::Full
                                 : TrapMessages::Location;
        }
        // Align hot loops to 32-byte fetch blocks so unrelated preceding code does not
        // change their instruction-fetch alignment.
        llvm::TargetOptions target_options;
        if (options.optimization > 0 && !source_.target.is_wasm()) {
            target_options.LoopAlignment = 32;
        }
        // ELF constructors go in .init_array, the only list ld.lld links into
        // __init_array_start/end and the freestanding start walks (a .ctors entry never ran).
        target_options.UseInitArray = true;
        // Runtime-free loaders cannot process GOT relocations; use static relocation.
        bool environment = !source_.target.has_runtime();
        // Incremental COFF objects contain whole modules. Give /opt:ref a separate
        // section per function so unused Win32 wrappers don't retain DLL imports.
        target_options.FunctionSections = environment || triple.isOSBinFormatCOFF();
        target_options.DataSections = environment;
        make_target_ = [=, this]() {
            auto machine = std::unique_ptr<llvm::TargetMachine>(target->createTargetMachine(
                triple, source_.target.cpu, llvm_cpu_features(source_.target.cpu_features),
                target_options, environment ? llvm::Reloc::Static : llvm::Reloc::PIC_, std::nullopt,
                level));
            // On Darwin ARM64, GlobalISel packs narrow aggregate fields into
            // adjacent stack bytes while its SelectionDAG fallback uses word
            // slots. A fallback in just one function breaks the calling convention.
            if (machine && triple.isAArch64() && triple.isOSDarwin() &&
                level == llvm::CodeGenOptLevel::None) {
                machine->setGlobalISel(false);
                machine->setO0WantsFastISel(false);
            }
            return machine;
        };
        target_ = make_target_();
        if (!target_) {
            diagnostics_.error("E0300", {}, "could not construct LLVM target");
            return {};
        }
        module_.setTargetTriple(triple);
        module_.setDataLayout(target_->createDataLayout());
        // LLVM consumes the frontend's resolved data model; it must never silently
        // substitute its host or default pointer layout, even in a scalar-only module.
        const auto& expected_target = source_.target.layout;
        const auto& llvm_layout = module_.getDataLayout();
        if (llvm_layout.isLittleEndian() != expected_target.little_endian ||
            llvm_layout.getPointerSizeInBits(0) != expected_target.data_pointer.bits ||
            llvm_layout.getPointerABIAlignment(0).value() !=
                expected_target.data_pointer.alignment ||
            llvm_layout.getIndexSizeInBits(0) != expected_target.data_pointer.index_bits ||
            expected_target.function_pointer != expected_target.data_pointer ||
            (source_.target.has_runtime() &&
             expected_target !=
                 runtime_data_layout(source_.target.architecture, source_.target.os))) {
            diagnostics_.error("E0902", {},
                               "LLVM or the runtime ABI disagrees with the target data layout");
            return {};
        }
        context_.setDiagnosticHandler(
            std::make_unique<CodegenDiagnostics>(asm_problems_, frame_problems_));
        // One layout: every unit lowers the same types, so the program unit checks for all.
        for (uint32_t i = 1; i < source_.types.size() && (!unit_ || *unit_ == 0); ++i) {
            auto id = mir::TypeId{i};
            auto lowered = type(id);
            if (source_.types[id].kind == mir::TypeKind::Never ||
                source_.types[id].kind == mir::TypeKind::Void ||
                source_.types[id].kind == mir::TypeKind::Dynamic ||
                (source_.types[id].kind == mir::TypeKind::Record &&
                 source_.types.record(id).c_layout.opaque)) {
                continue;
            }
            auto expected = layouts_.layout(id);
            if (module_.getDataLayout().getTypeAllocSize(lowered) != expected->size ||
                module_.getDataLayout().getABITypeAlign(lowered).value() != expected->alignment ||
                !member_offsets_agree(id, lowered)) {
                diagnostics_.error("E0902", {},
                                   "LLVM disagrees with MIR layout of '" + source_.types[id].name +
                                       "'");
                return {};
            }
        }
        if (options.debug_info != DebugInfoLevel::None) {
            debug_ = std::make_unique<llvm_backend::DebugEmitter>(
                module_, source_, sources_, layouts_, options.debug_info, options.optimization > 0,
                compile_unit_file());
        }
        {
            llvm::MDBuilder metadata(context_);
            auto root = metadata.createTBAARoot("yugo");
            auto control = metadata.createTBAAScalarTypeNode("yugo control", root);
            auto value = metadata.createTBAAScalarTypeNode("yugo value", root);
            control_tbaa_ = metadata.createTBAAStructTagNode(control, control, 0);
            value_tbaa_ = metadata.createTBAAStructTagNode(value, value, 0);
        }
        for (size_t g = 1; g < globals_.size(); ++g) {
            const auto& global = source_.globals[g];
            if (global.external || !owns(global)) {
                if (!unit_) {
                    declare_global(g);
                }
                continue;
            }
            auto storage_type = type(global.type);
            if (source_.statics[g].present) {
                auto linkage = !global.exported        ? llvm::GlobalValue::InternalLinkage
                               : global.placement.weak ? llvm::GlobalValue::WeakAnyLinkage
                                                       : llvm::GlobalValue::ExternalLinkage;
                globals_[g] = new llvm::GlobalVariable(
                    module_, static_type(mir::GlobalId{static_cast<uint32_t>(g)}, storage_type),
                    !global.mutable_global && !mir::holds_cell(source_.types, global.type), linkage,
                    nullptr, global.exported ? global.symbol : global_symbol(global));
                auto natural = layouts_.layout(global.type).value().alignment;
                globals_[g]->setAlignment(
                    llvm::Align(std::max<uint64_t>(natural, global.placement.alignment)));
                place(*globals_[g], global.placement);
                if (global.exported && source_.target.os == OperatingSystem::Windows &&
                    !source_.main) {
                    globals_[g]->setDLLStorageClass(llvm::GlobalValue::DLLExportStorageClass);
                }
            } else {
                globals_[g] = new llvm::GlobalVariable(
                    module_, storage_type, false, llvm::GlobalValue::InternalLinkage,
                    llvm::Constant::getNullValue(storage_type), global_symbol(global));
                global_ready_[g] = new llvm::GlobalVariable(
                    module_, builder_.getInt8Ty(), false, llvm::GlobalValue::InternalLinkage,
                    builder_.getInt8(0), global_symbol(global, "ready"));
                if (unit_) {
                    link_across_units(global_ready_[g]);
                }
            }
            if (unit_ && !global.exported) {
                link_across_units(globals_[g]);
            }
            if (debug_) {
                debug_->describe_global(mir::GlobalId{static_cast<uint32_t>(g)}, globals_[g]);
            }
        }
        optimizing_ = options.optimization > 0;
        lazy_ = unit_.has_value();
        // FunctionIds depend on lowering requests; symbol order keeps object layout stable.
        std::vector<size_t> ordered;
        if (!lazy_) {
            for (size_t i = 1; i < functions_.size(); ++i) {
                ordered.push_back(i);
            }
            std::stable_sort(ordered.begin(), ordered.end(), [&](size_t a, size_t b) {
                return source_.functions[a].symbol < source_.functions[b].symbol;
            });
            for (auto i : ordered) {
                declare(i);
            }
        } else {
            // Other modules can change FunctionId order, so define this unit in symbol order.
            std::vector<size_t> own;
            for (size_t i = 1; i < functions_.size(); ++i) {
                if (!source_.functions[i].external &&
                    emission(source_.functions[i]) == Emission::Define) {
                    own.push_back(i);
                }
            }
            std::sort(own.begin(), own.end(), [&](size_t a, size_t b) {
                return source_.functions[a].symbol < source_.functions[b].symbol;
            });
            for (auto i : own) {
                declare(i);
            }
        }
        // A test keeps its own frame for failure traces: it is not inlined into the
        // dispatcher (whose merged arms have no line information) and its last call is
        // not a sibling call.
        for (const auto& test : source_.tests) {
            if (test.entry.value < functions_.size() && functions_[test.entry.value]) {
                functions_[test.entry.value]->addFnAttr(llvm::Attribute::NoInline);
                functions_[test.entry.value]->addFnAttr("disable-tail-calls", "true");
            }
        }
        if (debug_ && !lazy_) {
            for (auto i : ordered) {
                if (functions_[i] && emission(source_.functions[i]) != Emission::Declare) {
                    debug_->describe(mir::FunctionId{static_cast<uint32_t>(i)}, functions_[i]);
                }
            }
        }
        static_contents();
        instrument_functions_ = options.instrument_functions;
        tracing_ = source_.target.runtime == RuntimeFlavor::Instrumented;
        device_ = options.device;
        for (size_t i = 1; i < source_.functions.size(); ++i) {
            const auto& function = source_.functions[i];
            // `debug.trace` marks also need the trace written when main returns.
            tracing_ = tracing_ || traced(function) ||
                       (function.external && function.symbol == "_yugo_sys_trace_mark");
        }
        std::vector<uint8_t> reached;
        if (!source_.target.has_runtime()) {
            reached = mir::environment_reach(source_).reached;
            if (source_.target.is_wasm()) {
                for (size_t i = 1; i < reached.size(); ++i) {
                    const auto& fn = source_.functions[i];
                    if (reached[i] && fn.external && !fn.dynamic_interface) {
                        functions_[i]->addFnAttr("wasm-import-module", "env");
                        functions_[i]->addFnAttr("wasm-import-name", fn.symbol);
                    }
                }
            }
        }
        if (options.keep_unreferenced || !source_.target.has_runtime()) {
            for (size_t i = 1; i < functions_.size(); ++i) {
                if (!reached.empty() && !reached[i] && !source_.functions[i].external) {
                    builder_.SetInsertPoint(
                        llvm::BasicBlock::Create(context_, "unreached", functions_[i]));
                    builder_.CreateUnreachable();
                    continue;
                }
                body(i);
            }
        }
        if (unit_ && *unit_ != 0) {
        } else if (!source_.target.has_runtime()) {
        } else if (source_.main && options.entry_wrapper) {
            auto fn = llvm::Function::Create(
                llvm::FunctionType::get(
                    builder_.getInt32Ty(),
                    {builder_.getInt32Ty(), builder_.getPtrTy(), builder_.getPtrTy()}, false),
                llvm::Function::ExternalLinkage, "main", module_);
            glue_location(fn);
            builder_.SetInsertPoint(llvm::BasicBlock::Create(context_, "entry", fn));
            runtime(runtime_abi_symbol(source_.target), builder_.getVoidTy(), {});
            auto initialized = runtime("_yugo_rt_process_initialize", builder_.getInt32Ty(),
                                       {fn->getArg(0), fn->getArg(1), fn->getArg(2)});
            guard(builder_.CreateICmpNE(initialized, builder_.getInt32(0)), {}, YUGO_TRAP_RUNTIME,
                  "process snapshot initialization failed");
            runtime("_yugo_rt_crash_initialize", builder_.getVoidTy(), {});
            if (source_.initializer) {
                builder_.CreateCall(declared(source_.initializer.value));
            }
            auto result = builder_.CreateCall(declared(source_.main.value));
            auto code = result->getType()->isVoidTy()
                            ? builder_.getInt32(0)
                            : builder_.CreateIntCast(result, builder_.getInt32Ty(), true);
            if (tracing_) {
                runtime("_yugo_rt_trace_finish", builder_.getVoidTy(), {code});
            }
            builder_.CreateRet(code);
        } else {
            auto ctor =
                llvm::Function::Create(llvm::FunctionType::get(builder_.getVoidTy(), false),
                                       llvm::Function::InternalLinkage, "yugo.initialize", module_);
            glue_location(ctor);
            builder_.SetInsertPoint(llvm::BasicBlock::Create(context_, "entry", ctor));
            runtime(runtime_abi_symbol(source_.target), builder_.getVoidTy(), {});
            if (source_.initializer) {
                builder_.CreateCall(declared(source_.initializer.value));
            }
            builder_.CreateRetVoid();
            llvm::appendToGlobalCtors(module_, ctor, 65535);
        }
        if (!options.keep_unreferenced && source_.target.has_runtime()) {
            emit_reachable_bodies();
        }
        if (abi_exhausted_) {
            diagnostics_.error("E0300", {},
                               "x86-64 C ABI classification exceeded 65536 fields or 128 nesting "
                               "levels; pass this aggregate through a pointer");
            return {};
        }
        tag_value_accesses();
        unwind_attributes();
        cpu_attributes();
        static_symbols();
        branch_protection();
        if (!source_.target.simd && source_.target.architecture != Architecture::X86 &&
            !no_vector_types()) {
            return {};
        }
        if (debug_) {
            debug_->finalize();
        }
        module_.addModuleFlag(llvm::Module::Warning, "yugo.borrow.checked",
                              source_.borrow_checked ? 1 : 0);
        module_.addModuleFlag(llvm::Module::Warning, "yugo.overflow.checked",
                              source_.overflow_checked ? 1 : 0);
        if (!options.keep_unreferenced) {
            remove_unreferenced();
        }
        if (!runtime_without_runtime_.empty()) {
            diagnostics_.error("E0902", {},
                               "internal: the runtime symbol " + runtime_without_runtime_ +
                                   " reached a build without the Yugo runtime");
            return {};
        }
        if (!check()) {
            return {};
        }
        clock.mark("llvm-ir");
        std::unordered_map<std::string, size_t> unoptimized;
        if (options.report_passes) {
            for (auto& function : module_) {
                unoptimized[function.getName().str()] = function.getInstructionCount();
            }
        }
        if (options.optimization) {
            llvm::PassInstrumentationCallbacks callbacks;
            std::optional<llvm::TimePassesHandler> pass_timer;
            if (options.report_passes) {
                pass_timer.emplace(true);
                pass_timer->setOutStream(llvm::errs());
                pass_timer->registerCallbacks(callbacks);
            }
            llvm::LoopAnalysisManager loops;
            llvm::FunctionAnalysisManager functions;
            llvm::CGSCCAnalysisManager cgscc;
            llvm::ModuleAnalysisManager modules;
            llvm::PipelineTuningOptions tuning;
            tuning.SLPVectorization = options.optimization >= 2 && source_.target.simd;
            // Without FP/SIMD registers there is nothing to vectorize into.
            tuning.LoopVectorization = source_.target.simd;
            llvm::PassBuilder passes(target_.get(), tuning, std::nullopt,
                                     options.report_passes ? &callbacks : nullptr);
            if (options.optimization >= 2 && source_.target.simd) {
                passes.registerLateLoopOptimizationsEPCallback(
                    [this](llvm::LoopPassManager& pipeline, llvm::OptimizationLevel) {
                        pipeline.addPass(PeelBufferLoops(control_tbaa_));
                    });
            }
            if (options.optimization >= 2) {
                passes.registerVectorizerStartEPCallback(
                    [](llvm::FunctionPassManager& pipeline, llvm::OptimizationLevel) {
                        pipeline.addPass(EliminateCursorBounds());
                    });
            }
            passes.registerPeepholeEPCallback(
                [](llvm::FunctionPassManager& pipeline, llvm::OptimizationLevel) {
                    pipeline.addPass(SplitAggregatePhis());
                });
            if (deep_single_use_chain(module_)) {
                passes.registerPipelineEarlySimplificationEPCallback(
                    [](llvm::ModulePassManager& pipeline, llvm::OptimizationLevel level,
                       llvm::ThinOrFullLTOPhase) {
                        pipeline.addPass(llvm::ModuleInlinerPass(
                            llvm::getInlineParams(level.getSpeedupLevel(), level.getSizeLevel())));
                    });
            }
            passes.registerModuleAnalyses(modules);
            passes.registerCGSCCAnalyses(cgscc);
            passes.registerFunctionAnalyses(functions);
            passes.registerLoopAnalyses(loops);
            passes.crossRegisterProxies(loops, functions, cgscc, modules);
            if (options.optimization >= 2 && source_.target.simd) {
                auto early = lane_loop_pipeline();
                for (auto& function : module_) {
                    auto it = definitions_.find(&function);
                    if (it != definitions_.end() && !function.isDeclaration() &&
                        has_lane_loop(source_.types, source_.functions[it->second]) &&
                        function.getInstructionCount() <= 4096) {
                        early.run(function, functions);
                    }
                }
            }
            auto level = options.optimization == 1   ? llvm::OptimizationLevel::O1
                         : options.optimization == 3 ? llvm::OptimizationLevel::O3
                                                     : llvm::OptimizationLevel::O2;
            auto pipeline = passes.buildPerModuleDefaultPipeline(level);
            if (options.optimization >= 2 && source_.target.architecture == Architecture::Arm64) {
                pipeline.addPass(llvm::createModuleToFunctionPassAdaptor(PairAffineUpdates()));
            }
            pipeline.run(module_, modules);
            if (pass_timer) {
                pass_timer->print();
            }
            if (!check()) {
                return {};
            }
        } else {
            inline_always();
            if (!check()) {
                return {};
            }
        }
        clock.mark("llvm-opt");
        if (options.report_passes) {
            report_function_sizes(unoptimized);
        }
        if (options.kind == OutputKind::LLVM) {
            std::string output;
            llvm::raw_string_ostream stream(output);
            module_.print(stream, nullptr);
            clock.mark("llvm-codegen");
            return {std::move(output), true, {}, {}};
        }
        if (options.max_frame) {
            frame_limits(options.max_frame);
        }
        bool analyze = options.stack_report || diagnostics_.warning_enabled("W0009");
        StackGraph graph;
        llvm::SmallString<128> usage;
        if (analyze) {
            graph = stack_graph();
            if (llvm::sys::fs::createTemporaryFile("yugo-stack", "su", usage)) {
                diagnostics_.error("E0300", {}, "could not create a stack-usage file");
                return {};
            }
            target_->Options.StackUsageOutput = std::string(usage);
        }
        std::string unit_key;
        if (unit_ && options.unit_cache && options.kind == OutputKind::Object && !analyze) {
            llvm::SmallVector<char, 0> bitcode;
            llvm::raw_svector_ostream bitstream(bitcode);
            llvm::WriteBitcodeToFile(module_, bitstream);
            Sha256 digest;
            digest.update("yugo-unit-object-2\n");
            digest.update(source_.target.runtime_profile.identity());
            digest.update(target_->getTargetCPU().str() + "\n" +
                          target_->getTargetFeatureString().str() + "\n" +
                          std::to_string(options.optimization) + "\n");
            digest.update(std::string_view(bitcode.data(), bitcode.size()));
            unit_key = hex_digest(digest.finish());
            if (auto cached = options.unit_cache->load(unit_key)) {
                clock.mark("llvm-object-reuse");
                BackendOutput output{std::move(*cached), true, {}, {}};
                output.reused = true;
                output.unit_key = std::move(unit_key);
                return output;
            }
        }
        if (options.split_codegen && !unit_ && options.kind == OutputKind::Object && !analyze &&
            !options.max_frame && !options.device && source_.target.has_runtime()) {
            if (auto parts = codegen_parts(options.split_instructions); parts > 1) {
                auto objects = split_codegen(parts, options.jobs);
                clock.mark("llvm-codegen");
                if (objects.empty()) {
                    diagnostics_.error("E0300", {}, "parallel code generation failed");
                    return {};
                }
                if (!report_asm_problems()) {
                    return {};
                }
                BackendOutput output{std::move(objects.front()), true, {}, {}};
                output.library_objects.assign(std::make_move_iterator(objects.begin() + 1),
                                              std::make_move_iterator(objects.end()));
                output.codegen_parts = objects.size();
                return output;
            }
        }
        llvm::SmallVector<char, 0> bytes;
        {
            // The AsmPrinter appends stack-usage lines and closes its file when the passes are
            // destroyed.
            llvm::raw_svector_ostream stream(bytes);
            llvm::legacy::PassManager passes;
            auto file_type = options.kind == OutputKind::Assembly
                                 ? llvm::CodeGenFileType::AssemblyFile
                                 : llvm::CodeGenFileType::ObjectFile;
            if (target_->addPassesToEmitFile(passes, stream, nullptr, file_type)) {
                diagnostics_.error("E0300", {}, "target cannot emit requested format");
                return {};
            }
            passes.run(module_);
        }
        clock.mark("llvm-codegen");
        std::string report;
        if (analyze) {
            target_->Options.StackUsageOutput.clear();
            bool measured = stack_frames(graph, std::string(usage));
            llvm::sys::fs::remove(usage);
            if (!measured) {
                diagnostics_.error("E0300", {}, "could not read the stack-usage file");
                return {};
            }
            auto estimates = stack::estimate(graph.functions);
            report_unknown_stack(graph, estimates);
            if (options.stack_report) {
                stack::Header header{source_.target.triple, options.optimization,
                                     options.max_frame};
                report = stack::report(header, graph.functions, estimates).dump() + "\n";
            }
        }
        report_frames();
        if (!report_asm_problems()) {
            return {};
        }
        BackendOutput output{std::string(bytes.begin(), bytes.end()), true, {}, std::move(report)};
        if (!unit_key.empty() && !diagnostics_.has_errors()) {
            options.unit_cache->store(unit_key, output.bytes);
        }
        output.unit_key = std::move(unit_key);
        return output;
    }
};
} // namespace
// SelectionDAG legalization can recurse once per block node, exhausting an 8 MiB stack
// on long inlined functions. Run emission on a 256 MiB stack.
BackendOutput emit_llvm(const mir::Module& module, const Sources& sources, Diagnostics& diagnostics,
                        const BackendOptions& options) {
    struct Job {
        const mir::Module& module;
        const Sources& sources;
        Diagnostics& diagnostics;
        const BackendOptions& options;
        BackendOutput result;
    } job{module, sources, diagnostics, options, {}};
    auto body = [](void* context) -> void* {
        auto& job = *static_cast<Job*>(context);
        job.result = Emitter(job.module, job.sources, job.diagnostics).run(job.options);
        return nullptr;
    };
    pthread_attr_t attributes;
    pthread_t thread;
    bool started = pthread_attr_init(&attributes) == 0 &&
                   pthread_attr_setstacksize(&attributes, size_t{256} << 20) == 0 &&
                   pthread_create(&thread, &attributes, body, &job) == 0;
    pthread_attr_destroy(&attributes);
    if (!started) {
        body(&job);
    } else {
        pthread_join(thread, nullptr);
    }
    return std::move(job.result);
}
std::string unit_emission_blocker(const mir::Module& module, const BackendOptions& options) {
    if (options.kind != OutputKind::Object) {
        return "the output is not an object";
    }
    if (options.optimization != 0 && !options.optimized_units) {
        return "optimized builds keep whole-program optimization";
    }
    if (!module.target.has_runtime()) {
        return "builds without the Yugo runtime check their whole image";
    }
    if (options.device || !module.entries.empty() || module.device_operations) {
        return "GPU entry points are partitioned over the whole program";
    }
    if (options.keep_unreferenced || options.report_passes || options.stack_report ||
        options.max_frame) {
        return "a whole-program backend option is set";
    }
    if (!module.stable_symbols) {
        return "two definitions share a stable symbol";
    }
    // Symbols link units together: each must name one definition.
    std::unordered_set<std::string> names;
    for (size_t g = 1; g < module.globals.size(); ++g) {
        const auto& global = module.globals[g];
        if (!names.insert(global.external || global.exported ? global.symbol : global.name)
                 .second) {
            return "two globals share a name";
        }
    }
    names.clear();
    for (size_t i = 1; i < module.functions.size(); ++i) {
        const auto& function = module.functions[i];
        if (function.dynamic_interface) {
            continue;
        }
        // Foreign declarations may repeat a C symbol; definitions may not.
        if (!function.external && !names.insert(function.symbol).second) {
            return "two functions share a symbol";
        }
    }
    return {};
}
UnitOutput emit_llvm_units(const mir::Module& module, const Sources& sources,
                           Diagnostics& diagnostics, const BackendOptions& options,
                           const std::vector<std::string>& names, unsigned jobs) {
    UnitOutput output;
    if (!mir::verify(module, diagnostics)) {
        return output;
    }
    std::vector<bool> present(std::max<size_t>(names.size(), 1), false);
    present[0] = true;
    auto mark = [&](uint32_t owner) {
        if (owner < present.size()) {
            present[owner] = true;
        }
    };
    for (size_t i = 1; i < module.functions.size(); ++i) {
        const auto& function = module.functions[i];
        if (!function.external && !function.blocks.empty() &&
            function.unit_kind == cfg::UnitKind::Declaration) {
            mark(function.owner);
        }
    }
    for (size_t g = 1; g < module.globals.size(); ++g) {
        if (!module.globals[g].external) {
            mark(module.globals[g].owner);
        }
    }
    // A recorded object stands for its whole module, also where this program's MIR holds
    // none of it (LoweringScope::Reached).
    if (options.preloaded) {
        for (const auto& entry : *options.preloaded) {
            mark(entry.first);
        }
    }
    struct Job {
        uint32_t unit = 0;
        Diagnostics diagnostics;
        BackendOutput result;
        bool skipped = false, mismatch = false;
    };
    std::vector<Job> work;
    for (uint32_t unit = 0; unit < present.size(); ++unit) {
        if (present[unit]) {
            work.emplace_back();
            work.back().unit = unit;
            work.back().diagnostics.configure(diagnostics.warning_options());
        }
    }
    struct Pool {
        const mir::Module& module;
        const Sources& sources;
        const BackendOptions& options;
        std::vector<Job>& work;
        std::atomic<size_t> next{0};
    } pool{module, sources, options, work};
    auto body = [](void* context) -> void* {
        auto& pool = *static_cast<Pool*>(context);
        for (auto index = pool.next.fetch_add(1); index < pool.work.size();
             index = pool.next.fetch_add(1)) {
            auto& job = pool.work[index];
            const BackendOptions::PreloadedObject* preloaded = nullptr;
            if (pool.options.preloaded) {
                if (auto found = pool.options.preloaded->find(job.unit);
                    found != pool.options.preloaded->end()) {
                    preloaded = &found->second;
                }
            }
            if (preloaded && !pool.options.check_preloaded) {
                job.result.success = true;
                job.result.bytes = preloaded->bytes;
                job.result.reused = true;
                job.result.unit_key = preloaded->key;
                job.skipped = true;
                continue;
            }
            auto options = pool.options;
            options.unit = job.unit;
            options.verified = true;
            job.result = Emitter(pool.module, pool.sources, job.diagnostics).run(options);
            job.mismatch = preloaded && job.result.success && job.result.unit_key != preloaded->key;
        }
        return nullptr;
    };
    if (jobs == 0) {
        jobs = std::max(1u, std::thread::hardware_concurrency());
    }
    jobs = std::min<unsigned>({jobs, 64u, static_cast<unsigned>(work.size())});
    std::vector<pthread_t> threads;
    for (unsigned i = 0; i < jobs; ++i) {
        pthread_attr_t attributes;
        pthread_t thread;
        if (pthread_attr_init(&attributes) == 0) {
            if (pthread_attr_setstacksize(&attributes, size_t{256} << 20) == 0 &&
                pthread_create(&thread, &attributes, body, &pool) == 0) {
                threads.push_back(thread);
            }
            pthread_attr_destroy(&attributes);
        }
    }
    if (threads.empty()) {
        body(&pool);
    }
    for (auto thread : threads) {
        pthread_join(thread, nullptr);
    }
    output.success = true;
    std::map<std::string, double> phases;
    std::vector<std::string> phase_order;
    for (auto& job : work) {
        // Unit diagnostics name the same sources; merging never adds a file.
        merge_diagnostics(job.diagnostics, sources, diagnostics, const_cast<Sources&>(sources));
        output.success = output.success && job.result.success;
        if (job.mismatch) {
            diagnostics.error("E0901", {},
                              "internal compiler error: the .modul record of module '" +
                                  names[job.unit] +
                                  "' names an object its code no longer compiles to "
                                  "(YUGO_MODULE_CACHE_VERIFY)");
            output.success = false;
        }
        output.functions_emitted += job.result.functions_emitted;
        for (const auto& phase : job.result.phases) {
            if (!phases.contains(phase.name)) {
                phase_order.push_back(phase.name);
            }
            phases[phase.name] += phase.milliseconds;
        }
        output.objects.push_back({job.unit, job.unit ? names[job.unit] : std::string(),
                                  std::move(job.result.bytes), job.result.reused,
                                  std::move(job.result.unit_key), job.skipped});
    }
    for (const auto& name : phase_order) {
        output.phases.push_back({name, phases[name]});
    }
    if (!output.success) {
        output.objects.clear();
    }
    return output;
}
} // namespace yugo
