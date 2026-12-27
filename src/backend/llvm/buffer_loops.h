#ifndef YUGO_LLVM_BUFFER_LOOPS_H
#define YUGO_LLVM_BUFFER_LOOPS_H
#include <llvm/Analysis/LoopInfo.h>
#include <llvm/Analysis/ScalarEvolution.h>
#include <llvm/IR/Instructions.h>
#include <llvm/Transforms/Scalar/LoopPassManager.h>
#include <llvm/Transforms/Utils/LoopPeel.h>

namespace yugo {
// A buffer subscript loads the storage count and begin offset. A prior subscript
// can trap, so LICM cannot always speculate those loads into the preheader.
// Executing the first iteration normally gives GVN dominating loads to reuse.
// The vectorizer still has to prove bounds and alias safety for the remainder.
class PeelBufferLoops : public llvm::PassInfoMixin<PeelBufferLoops> {
    llvm::MDNode* control_;

    bool candidate(llvm::Loop& loop) const {
        if (!loop.isInnermost() || loop.getNumBlocks() < 2 || loop.getNumBlocks() > 8 ||
            !loop.isLoopSimplifyForm() || !loop.isRotatedForm()) {
            return false;
        }
        // Only target guarded, straight-line kernels. This is a profitability
        // filter, never an assertion that accesses are independent.
        bool header_load = false;
        bool payload_store = false;
        auto* latch = loop.getLoopLatch();
        unsigned size = 0;
        for (auto* block : loop.blocks()) {
            if (block != latch) {
                auto* branch = llvm::dyn_cast<llvm::BranchInst>(block->getTerminator());
                if (!branch || !branch->isConditional()) {
                    return false;
                }
                auto* exit = branch->getSuccessor(loop.contains(branch->getSuccessor(0)) ? 1 : 0);
                if (!llvm::isa<llvm::UnreachableInst>(exit->getTerminator())) {
                    return false;
                }
            }
            for (auto& inst : *block) {
                if (++size > 64) {
                    return false;
                }
                if (auto* load = llvm::dyn_cast<llvm::LoadInst>(&inst)) {
                    if (!load->isSimple()) {
                        return false;
                    }
                    header_load |= block != loop.getHeader() &&
                                   load->getMetadata(llvm::LLVMContext::MD_tbaa) == control_ &&
                                   loop.isLoopInvariant(load->getPointerOperand());
                } else if (auto* store = llvm::dyn_cast<llvm::StoreInst>(&inst)) {
                    if (!store->isSimple() ||
                        store->getMetadata(llvm::LLVMContext::MD_tbaa) == control_) {
                        return false;
                    }
                    payload_store = true;
                } else if (inst.mayReadOrWriteMemory() || inst.mayHaveSideEffects() ||
                           llvm::isa<llvm::CallBase>(inst)) {
                    return false;
                }
            }
        }
        return header_load && payload_store;
    }

  public:
    explicit PeelBufferLoops(llvm::MDNode* control) : control_(control) {}

    llvm::PreservedAnalyses run(llvm::Loop& loop, llvm::LoopAnalysisManager&,
                                llvm::LoopStandardAnalysisResults& ar, llvm::LPMUpdater&) {
        if (ar.MSSA || !candidate(loop) || !llvm::canPeel(&loop)) {
            return llvm::PreservedAnalyses::all();
        }
        // Several exits trap. Ask for the trip count on the normal exit.
        unsigned trips = ar.SE.getSmallConstantTripCount(&loop, loop.getLoopLatch());
        if (trips && trips <= 8) {
            return llvm::PreservedAnalyses::all();
        }
        // Peeling two elements preserves 16-byte alignment for contiguous
        // 64-bit rows that start aligned. No alignment is assumed or promised.
        llvm::ValueToValueMapTy peeled;
        if (!llvm::peelLoop(&loop, 2, false, &ar.LI, &ar.SE, ar.DT, &ar.AC, true, peeled)) {
            return llvm::PreservedAnalyses::all();
        }
        return llvm::getLoopPassPreservedAnalyses();
    }
};
} // namespace yugo
#endif
