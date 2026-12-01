#ifndef YUGO_LLVM_TEMPORARY_SLOTS_H
#define YUGO_LLVM_TEMPORARY_SLOTS_H
#include <cstddef>
#include <llvm/ADT/SmallVector.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/PassManager.h>
#include <llvm/Transforms/Utils/PromoteMemToReg.h>

namespace yugo {
// O0 still gives source variables stable storage. Only anonymous MIR temporaries
// are marked, independently of debug-info settings. The marker survives mandatory
// inlining, so its newly exposed load/store traffic can be removed too.
class PromoteTemporarySlots : public llvm::PassInfoMixin<PromoteTemporarySlots> {
    static constexpr auto marker = "yugo.temporary";

  public:
    static void mark(llvm::AllocaInst* slot) {
        slot->setMetadata(marker, llvm::MDNode::get(slot->getContext(), {}));
    }
    llvm::PreservedAnalyses run(llvm::Function& function, llvm::FunctionAnalysisManager&) {
        if (function.isDeclaration()) {
            return llvm::PreservedAnalyses::all();
        }
        // Bound the input to dominance/SSA construction, including use-list scans.
        // A single promotion round avoids repeated rescans of pointer chains.
        std::size_t remaining = std::size_t{1} << 20;
        for (const auto& block : function) {
            for (const auto& instruction : block) {
                std::size_t cost = 1 + std::size_t(instruction.getNumOperands());
                if (cost > remaining) {
                    return llvm::PreservedAnalyses::all();
                }
                remaining -= cost;
            }
        }
        llvm::SmallVector<llvm::AllocaInst*, 32> slots;
        for (auto& instruction : function.getEntryBlock()) {
            auto* slot = llvm::dyn_cast<llvm::AllocaInst>(&instruction);
            if (slot && slot->getMetadata(marker) && llvm::isAllocaPromotable(slot)) {
                slots.push_back(slot);
            }
        }
        if (slots.empty()) {
            return llvm::PreservedAnalyses::all();
        }
        // LLVM rejects address-observed slots and volatile accesses. It handles
        // joins and loop-carried values without moving checks or changing the CFG.
        llvm::DominatorTree dominance(function);
        llvm::PromoteMemToReg(slots, dominance);
        llvm::PreservedAnalyses kept;
        kept.preserveSet<llvm::CFGAnalyses>();
        return kept;
    }
};
} // namespace yugo
#endif
