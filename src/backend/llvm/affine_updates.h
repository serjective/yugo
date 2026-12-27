#ifndef YUGO_LLVM_AFFINE_UPDATES_H
#define YUGO_LLVM_AFFINE_UPDATES_H
#include <llvm/Analysis/AssumptionCache.h>
#include <llvm/Analysis/LoopInfo.h>
#include <llvm/Analysis/ScalarEvolution.h>
#include <llvm/Analysis/TargetTransformInfo.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/PatternMatch.h>
#include <llvm/IR/ValueHandle.h>
#include <llvm/Transforms/Utils/Local.h>
#include <llvm/Transforms/Utils/LoopSimplify.h>
#include <llvm/Transforms/Utils/LoopUtils.h>
#include <llvm/Transforms/Utils/UnrollLoop.h>
#include <optional>

namespace yugo {
// A delimited scan often has a long dependency chain through a multiply,
// an add and a select. Compose adjacent updates to put just one multiply-add
// on the loop-carried path per pair. Other consumers, such as a running
// total, can still observe the intermediate value.
class PairAffineUpdates : public llvm::PassInfoMixin<PairAffineUpdates> {
    struct Step {
        llvm::SelectInst* select;
        llvm::Value* previous = nullptr;
        llvm::ConstantInt* scale = nullptr;
        llvm::ConstantInt* bias = nullptr;
        llvm::Value* input = nullptr;
    };

    static std::optional<Step> step(llvm::Value* value) {
        using namespace llvm::PatternMatch;
        auto* select = llvm::dyn_cast<llvm::SelectInst>(value);
        if (!select || !match(select->getTrueValue(), m_Zero())) {
            return {};
        }
        Step result{select};
        auto product = m_OneUse(m_Mul(m_Value(result.previous), m_ConstantInt(result.scale)));
        auto* update = select->getFalseValue();
        // Reassociation can attach the constant offset to the product.
        if (!match(update, m_c_Add(product, m_Value(result.input))) &&
            !match(update,
                   m_c_Add(m_Add(product, m_ConstantInt(result.bias)), m_Value(result.input)))) {
            return {};
        }
        // Limit this to scans that test and accumulate the same input item.
        llvm::Value* item = nullptr;
        llvm::CmpPredicate pred;
        if (!match(result.input, m_ZExt(m_Value(item))) || !llvm::isa<llvm::LoadInst>(item) ||
            !match(select->getCondition(), m_ICmp(pred, m_Specific(item), m_ConstantInt())) ||
            !llvm::ICmpInst::isEquality(pred)) {
            return {};
        }
        return result;
    }

    static llvm::Value* term(llvm::IRBuilder<>& builder, const Step& part) {
        return part.bias ? builder.CreateAdd(part.input, part.bias) : part.input;
    }

    static void compose(llvm::PHINode& state) {
        if (state.getBasicBlockIndex(state.getParent()) < 0) {
            return;
        }
        auto second = step(state.getIncomingValueForBlock(state.getParent()));
        if (!second) {
            return;
        }
        auto first = step(second->previous);
        if (!first || first->previous != &state) {
            return;
        }
        llvm::IRBuilder<> builder(second->select);
        auto* zero = llvm::ConstantInt::get(state.getType(), 0);
        // A pair maps x to (a2*a1)*x + (a2*b1 + b2) in wrapping arithmetic.
        // On reset both coefficients of a step are zero. Freeze each predicate
        // once for its two uses. Select the second reset last to mask a poison
        // first term, and freeze x because mul poison, 0 is still poison.
        auto* reset1 = builder.CreateFreeze(first->select->getCondition());
        auto* reset2 = builder.CreateFreeze(second->select->getCondition());
        auto* scale = builder.CreateMul(first->scale, second->scale);
        scale = builder.CreateSelect(reset1, zero, scale);
        scale = builder.CreateSelect(reset2, zero, scale);
        auto* sum = builder.CreateSelect(reset1, zero, term(builder, *first));
        sum = builder.CreateMul(sum, second->scale);
        sum = builder.CreateAdd(sum, term(builder, *second));
        sum = builder.CreateSelect(reset2, zero, sum);
        auto* base = builder.CreateMul(builder.CreateFreeze(&state), scale);
        second->select->replaceAllUsesWith(builder.CreateAdd(base, sum, "paired.update"));
        llvm::RecursivelyDeleteTriviallyDeadInstructions(second->select);
    }

    static llvm::PHINode* candidate(llvm::BasicBlock& block) {
        auto* branch = llvm::dyn_cast<llvm::BranchInst>(block.getTerminator());
        if (!branch || !branch->isConditional() ||
            (branch->getSuccessor(0) != &block && branch->getSuccessor(1) != &block) ||
            block.size() > 32) {
            return nullptr;
        }
        for (auto& inst : block) {
            if (inst.mayHaveSideEffects() || llvm::isa<llvm::CallBase>(inst)) {
                return nullptr;
            }
        }
        for (auto& phi : block.phis()) {
            if (!phi.getType()->isIntegerTy(64) || phi.getNumIncomingValues() != 2) {
                continue;
            }
            auto part = step(phi.getIncomingValueForBlock(&block));
            if (part && part->previous == &phi) {
                return &phi;
            }
        }
        return nullptr;
    }

  public:
    llvm::PreservedAnalyses run(llvm::Function& function, llvm::FunctionAnalysisManager& analyses) {
        llvm::SmallVector<llvm::WeakVH, 4> candidates;
        for (auto& block : function) {
            if (auto* state = candidate(block)) {
                candidates.push_back(state);
            }
        }
        if (candidates.empty()) {
            return llvm::PreservedAnalyses::all();
        }
        auto& loops = analyses.getResult<llvm::LoopAnalysis>(function);
        auto& dom = analyses.getResult<llvm::DominatorTreeAnalysis>(function);
        auto& evolution = analyses.getResult<llvm::ScalarEvolutionAnalysis>(function);
        auto& assumptions = analyses.getResult<llvm::AssumptionAnalysis>(function);
        auto& target = analyses.getResult<llvm::TargetIRAnalysis>(function);
        llvm::SmallVector<llvm::WeakVH, 4> pairs;
        for (auto& handle : candidates) {
            auto* state = llvm::dyn_cast_or_null<llvm::PHINode>(handle);
            if (!state) {
                continue;
            }
            auto* loop = loops.getLoopFor(state->getParent());
            if (!loop || loop->getNumBlocks() != 1 || !loop->isSafeToClone() || loop->getLoopID() ||
                !evolution.hasLoopInvariantBackedgeTakenCount(loop) ||
                evolution.getSmallConstantTripCount(loop)) {
                continue;
            }
            llvm::simplifyLoop(loop, &dom, &loops, &evolution, &assumptions, nullptr, false);
            if (!loop->isLoopSimplifyForm()) {
                continue;
            }
            llvm::formLCSSA(*loop, dom, &loops, &evolution);
            // LLVM owns trip-count guards, the odd final iteration and all
            // side effects. Only reassociate when both steps still match.
            llvm::UnrollLoopOptions options{.Count = 2,
                                            .Force = false,
                                            .Runtime = true,
                                            .AllowExpensiveTripCount = false,
                                            .UnrollRemainder = false,
                                            .ForgetAllSCEV = false,
                                            .SCEVExpansionBudget = 8};
            auto result = llvm::UnrollLoop(loop, options, &loops, &evolution, &dom, &assumptions,
                                           &target, nullptr, true);
            if (result == llvm::LoopUnrollResult::PartiallyUnrolled && loop->getNumBlocks() == 1) {
                pairs.push_back(handle);
            }
        }
        // Finish using scalar evolution before changing loop-carried values.
        for (auto& handle : pairs) {
            if (auto* state = llvm::dyn_cast_or_null<llvm::PHINode>(handle)) {
                compose(*state);
            }
        }
        return llvm::PreservedAnalyses::none();
    }
};
} // namespace yugo
#endif
