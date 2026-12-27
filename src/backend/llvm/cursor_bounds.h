#ifndef YUGO_LLVM_CURSOR_BOUNDS_H
#define YUGO_LLVM_CURSOR_BOUNDS_H
#include <llvm/Analysis/LazyValueInfo.h>
#include <llvm/Analysis/LoopInfo.h>
#include <llvm/IR/ConstantRange.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/PatternMatch.h>
#include <llvm/Transforms/Utils/LoopUtils.h>
#include <optional>

namespace yugo {
// In-place filters and partitions often read at i and write at a cursor
// advanced by a Boolean. Prove cursor <= i < limit at the header. Both
// indices start at the same constant below limit. On each backedge i + 1
// has not reached limit, and cursor advances by at most one. Neither can
// wrap before the exit, even if the additions use wrapping arithmetic.
class EliminateCursorBounds : public llvm::PassInfoMixin<EliminateCursorBounds> {
    struct Check {
        llvm::BranchInst* guard;
        llvm::ICmpInst* done;
        llvm::BasicBlock* predecessor;
    };

    static std::optional<Check> candidate(llvm::Loop& loop,
                                          llvm::FunctionAnalysisManager& analyses) {
        using namespace llvm::PatternMatch;
        if (loop.getNumBlocks() != 2) {
            return {};
        }
        auto* pre = loop.getLoopPredecessor();
        auto* latch = loop.getLoopLatch();
        if (!pre || !latch || !llvm::isa<llvm::BranchInst>(pre->getTerminator())) {
            return {};
        }
        auto* header = loop.getHeader();
        auto* guard = llvm::dyn_cast<llvm::BranchInst>(header->getTerminator());
        auto* exit = llvm::dyn_cast<llvm::BranchInst>(latch->getTerminator());
        if (!guard || !guard->isConditional() || guard->getSuccessor(0) != latch ||
            !llvm::isa<llvm::UnreachableInst>(guard->getSuccessor(1)->getTerminator()) || !exit ||
            !exit->isConditional() || exit->getSuccessor(1) != header ||
            loop.contains(exit->getSuccessor(0))) {
            return {};
        }
        auto* check = llvm::dyn_cast<llvm::ICmpInst>(guard->getCondition());
        auto* done = llvm::dyn_cast<llvm::ICmpInst>(exit->getCondition());
        if (!check || check->getPredicate() != llvm::ICmpInst::ICMP_ULT || !done ||
            done->getPredicate() != llvm::ICmpInst::ICMP_EQ || !done->hasOneUse()) {
            return {};
        }
        auto* limit = check->getOperand(1);
        auto* next = done->getOperand(0);
        llvm::Value* scan = nullptr;
        if (done->getOperand(1) != limit || !loop.isLoopInvariant(limit) ||
            !match(next, m_Add(m_Value(scan), m_One()))) {
            return {};
        }
        auto* cursor = llvm::dyn_cast<llvm::PHINode>(check->getOperand(0));
        auto* index = llvm::dyn_cast<llvm::PHINode>(scan);
        if (!cursor || !index || cursor->getParent() != header || index->getParent() != header ||
            index->getIncomingValueForBlock(latch) != next) {
            return {};
        }
        auto* start = llvm::dyn_cast<llvm::ConstantInt>(index->getIncomingValueForBlock(pre));
        llvm::Value* bit = nullptr;
        if (!start || cursor->getIncomingValueForBlock(pre) != start ||
            !match(cursor->getIncomingValueForBlock(latch),
                   m_c_Add(m_Specific(cursor), m_ZExt(m_Value(bit)))) ||
            !bit->getType()->isIntegerTy(1)) {
            return {};
        }
        auto& ranges = analyses.getResult<llvm::LazyValueAnalysis>(*header->getParent());
        // Only the entering edge needs to prove start < limit. Querying the
        // header can lose this bound when merging with the backedge.
        auto bound = ranges.getConstantRangeOnEdge(limit, pre, header);
        if (bound.isEmptySet() || !bound.getUnsignedMin().ugt(start->getValue())) {
            return {};
        }
        return Check{guard, done, pre};
    }

  public:
    llvm::PreservedAnalyses run(llvm::Function& function, llvm::FunctionAnalysisManager& analyses) {
        auto& loops = analyses.getResult<llvm::LoopAnalysis>(function);
        llvm::SmallVector<Check, 4> checks;
        for (auto* loop : loops.getLoopsInPreorder()) {
            if (auto check = candidate(*loop, analyses)) {
                checks.push_back(*check);
            }
        }
        if (checks.empty()) {
            return llvm::PreservedAnalyses::all();
        }
        // Finish range queries before changing branches. Pick a single value
        // for the exit limit across iterations even if it contains undef bits.
        for (auto [guard, done, predecessor] : checks) {
            llvm::IRBuilder<> builder(predecessor->getTerminator());
            done->setOperand(1, builder.CreateFreeze(done->getOperand(1)));
            // Pair short ARM64 scans to amortize the loop branch. Let LLVM
            // check legality and generate the odd tail. Respect existing hints.
            auto* loop = loops.getLoopFor(guard->getParent());
            if (!loop->getLoopID() &&
                loop->getHeader()->size() + loop->getLoopLatch()->size() <= 32 &&
                function.getParent()->getTargetTriple().isAArch64()) {
                llvm::addStringMetadataToLoop(loop, "llvm.loop.unroll.count", 2);
            }
            guard->setCondition(llvm::ConstantInt::getTrue(function.getContext()));
        }
        return llvm::PreservedAnalyses::none();
    }
};
} // namespace yugo
#endif
