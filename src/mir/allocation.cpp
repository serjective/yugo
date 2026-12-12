#include "yugo/mir.h"

namespace yugo::mir {
using cfg::RawOp;
namespace {
static_assert(static_cast<unsigned>(RawOp::MetalSimdSum) == 202,
              "classify new raw operations in raw_allocates");
bool raw_allocates(RawOp op) {
    if (op >= RawOp::GpuAvailable && op <= RawOp::GpuPointer) {
        return true;
    }
    return op == RawOp::SystemAllocate || op == RawOp::AllocatorAllocate;
}
}

std::string_view allocation_kind_name(AllocationKind kind) {
    switch (kind) {
    case AllocationKind::Heap:
        return "a bare.Heap allocation";
    case AllocationKind::Runtime:
        return "the runtime's allocator";
    case AllocationKind::Foreign:
        return "a foreign function not declared @no_alloc";
    case AllocationKind::Indirect:
        return "a call whose target cannot be checked";
    }
    return "";
}

std::vector<AllocationSite> allocation_sites(const Module& module, const Function& function,
                                             const CallTargets& targets) {
    std::vector<AllocationSite> result;
    auto found = [&](SourceSpan span, AllocationKind kind, std::string subject) {
        result.push_back({span, kind, std::move(subject)});
    };
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            switch (in.op) {
            case Op::Call:
                if (in.callee && in.callee.value < module.functions.size()) {
                    const auto& callee = module.functions[in.callee.value];
                    if (callee.allocates) {
                        found(in.span, AllocationKind::Heap, "this call");
                    } else if (callee.external && !callee.no_alloc) {
                        found(in.span, AllocationKind::Foreign, "this call");
                    }
                }
                break;
            case Op::IndirectCall:
            case Op::DynamicCall:
            case Op::CallableConsume:
                if (!targets.of(function, in)) {
                    found(in.span, AllocationKind::Indirect, "this call");
                }
                break;
            case Op::Raw:
                if (raw_allocates(in.raw)) {
                    found(in.span, AllocationKind::Runtime, "this allocation");
                }
                break;
            case Op::OwnerAllocate:
                found(in.span, AllocationKind::Runtime, "this owner");
                break;
            case Op::OwnerTakeUnique:
                found(in.span, AllocationKind::Runtime, "this conversion to Unique");
                break;
            case Op::StorageAllocate:
            case Op::StorageAllocateZeroed:
                found(in.span, AllocationKind::Runtime, "this collection storage");
                break;
            case Op::AllocatorCreate:
                found(in.span, AllocationKind::Runtime, "this allocator");
                break;
            case Op::ArenaCreate:
                found(in.span, AllocationKind::Runtime, "this arena");
                break;
            case Op::ThreadSpawn:
                found(in.span, AllocationKind::Runtime, "this thread");
                break;
            case Op::GpuSubmit:
            case Op::GpuHandle:
            case Op::KernelReference:
                found(in.span, AllocationKind::Runtime, "this GPU operation");
                break;
            case Op::CompileTimeQuery:
            case Op::Constant:
            case Op::Load:
            case Op::Move:
            case Op::Store:
            case Op::GlobalInit:
            case Op::Drop:
            case Op::Unary:
            case Op::Binary:
            case Op::LaneUnary:
            case Op::LaneBinary:
            case Op::Cast:
            case Op::FunctionAddress:
            case Op::DynamicBorrow:
            case Op::DynamicErase:
            case Op::DynamicUpcast:
            case Op::OwnerExtract:
            case Op::SystemAllocator:
            case Op::OwnerDowngrade:
            case Op::OwnerUpgrade:
            case Op::OwnerShare:
            case Op::SpanFromArray:
            case Op::SpanSplit:
            case Op::SpanReadOnly:
            case Op::SpanReborrow:
            case Op::SpanCount:
            case Op::StorageCount:
            case Op::StorageCapacity:
            case Op::StorageAllocator:
            case Op::StorageAppend:
            case Op::StoragePop:
            case Op::StoragePopFront:
            case Op::StorageMove:
            case Op::StorageTruncate:
            case Op::StorageAppendBytes:
            case Op::StorageExtendUninit:
            case Op::StorageSpan:
            case Op::ArenaAllocator:
            case Op::ArenaReset:
            case Op::GuardAcquire:
            case Op::ThreadJoin:
            case Op::Trap:
            case Op::Construct:
            case Op::ArrayRepeat:
            case Op::Variant:
            case Op::Tag:
            case Op::PlaceTag:
            case Op::ExtractPayload:
            case Op::Unpack:
            case Op::Address:
            case Op::Print:
            case Op::Assert:
            case Op::CoroutinePoll:
            case Op::CoroutineContext:
            case Op::CoroutineInput:
            case Op::CoroutineYield:
            case Op::CoroutineRequest:
            case Op::GpuNative:
            case Op::Asm:
            case Op::OutAddress:
            case Op::OutCommit:
                break;
            }
        }
    }
    return result;
}

std::vector<uint8_t> may_allocate(const Module& module) {
    const auto& functions = module.functions;
    CallTargets targets(module);
    std::vector<uint8_t> sites(functions.size(), 0);
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (!functions[f].external && !functions[f].gpu_entry) {
            sites[f] = !allocation_sites(module, functions[f], targets).empty();
        }
    }
    return may_reach(module, std::move(sites), &targets);
}
}
