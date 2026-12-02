#ifndef YUGO_LLVM_CONSTANT_SWITCHES_H
#define YUGO_LLVM_CONSTANT_SWITCHES_H
#include <cstddef>
#include <llvm/ADT/DenseSet.h>
#include <llvm/ADT/SmallPtrSet.h>
#include <llvm/ADT/SmallVector.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/PassManager.h>
#include <llvm/Transforms/Utils/BasicBlockUtils.h>
#include <llvm/Transforms/Utils/Local.h>
#include <optional>

namespace yugo {
// Pattern lowering keeps ordered tests in MIR. After temporary promotion, pure
// equality chains can use LLVM switch dispatch even at O0. Leave the choice of
// jump tables, trees and comparisons to the configured target backend.
class FormConstantSwitches : public llvm::PassInfoMixin<FormConstantSwitches> {
    struct Comparison {
        llvm::BranchInst* branch;
        llvm::ICmpInst* condition;
        llvm::Value* subject;
        llvm::ConstantInt* key;
        llvm::BasicBlock* matched;
        llvm::BasicBlock* retry;
    };

    static std::optional<Comparison> comparison(llvm::BasicBlock& block) {
        auto* branch = llvm::dyn_cast<llvm::BranchInst>(block.getTerminator());
        if (!branch || !branch->isConditional() ||
            branch->getSuccessor(0) == branch->getSuccessor(1)) {
            return {};
        }
        auto* condition = llvm::dyn_cast<llvm::ICmpInst>(branch->getCondition());
        if (!condition || condition->getParent() != &block || !condition->isEquality()) {
            return {};
        }
        auto* subject = condition->getOperand(0);
        auto* key = llvm::dyn_cast<llvm::ConstantInt>(condition->getOperand(1));
        if (!key) {
            key = llvm::dyn_cast<llvm::ConstantInt>(subject);
            subject = condition->getOperand(1);
        }
        if (!key || llvm::isa<llvm::Constant>(subject)) {
            return {};
        }
        unsigned match = condition->getPredicate() == llvm::CmpInst::ICMP_EQ ? 0 : 1;
        return Comparison{branch,
                          condition,
                          subject,
                          key,
                          branch->getSuccessor(match),
                          branch->getSuccessor(1 - match)};
    }

    static bool same_subject(llvm::Value* left, llvm::Value* right) {
        // Enum tags may be separate extracts of the same saved aggregate. Do not
        // equate loads: even equal addresses can observe different mutable state.
        for (unsigned depth = 0; depth != 16; ++depth) {
            if (left == right) {
                return true;
            }
            auto* a = llvm::dyn_cast<llvm::ExtractValueInst>(left);
            auto* b = llvm::dyn_cast<llvm::ExtractValueInst>(right);
            if (!a || !b || a->getIndices() != b->getIndices()) {
                return false;
            }
            left = a->getAggregateOperand();
            right = b->getAggregateOperand();
        }
        return left == right;
    }

    static bool pure_test(const Comparison& test) {
        auto* block = test.branch->getParent();
        for (auto& instruction : *block) {
            if (&instruction == test.branch || llvm::isa<llvm::DbgInfoIntrinsic>(instruction)) {
                continue;
            }
            if (&instruction != test.condition && !llvm::isa<llvm::ExtractValueInst>(instruction)) {
                return false;
            }
            // No value defined in a bypassed block may escape into an arm or
            // later test. The root's saved subject already dominates every arm.
            for (auto* user : instruction.users()) {
                auto* use = llvm::dyn_cast<llvm::Instruction>(user);
                if (!use ||
                    (use->getParent() != block && !llvm::isa<llvm::DbgInfoIntrinsic>(use))) {
                    return false;
                }
            }
        }
        return true;
    }

  public:
    llvm::PreservedAnalyses run(llvm::Function& function, llvm::FunctionAnalysisManager&) {
        if (function.isDeclaration()) {
            return llvm::PreservedAnalyses::all();
        }
        std::size_t remaining = std::size_t{1} << 20;
        for (auto& block : function) {
            for (auto& instruction : block) {
                std::size_t cost = 1 + std::size_t(instruction.getNumOperands());
                if (cost > remaining) {
                    return llvm::PreservedAnalyses::all();
                }
                remaining -= cost;
            }
        }
        bool changed = false;
        llvm::DenseSet<llvm::BasicBlock*> examined;
        for (auto& block : function) {
            if (!examined.insert(&block).second) {
                continue;
            }
            auto first = comparison(block);
            if (!first || !first->matched->phis().empty()) {
                continue;
            }
            llvm::SmallVector<Comparison, 16> chain{*first};
            llvm::SmallPtrSet<llvm::ConstantInt*, 32> keys;
            keys.insert(first->key);
            while (chain.size() < 4096) {
                auto& last = chain.back();
                auto* next = last.retry;
                if (examined.contains(next) ||
                    next->getSinglePredecessor() != last.branch->getParent()) {
                    break;
                }
                auto test = comparison(*next);
                if (!test || !same_subject(first->subject, test->subject) ||
                    !test->matched->phis().empty() || !pure_test(*test) ||
                    !keys.insert(test->key).second) {
                    break;
                }
                examined.insert(next);
                chain.push_back(*test);
            }
            // Avoid expanding tiny branches. PHI-bearing targets need explicit
            // edge/value translation; leave those chains unchanged for now.
            if (chain.size() < 4 || !chain.back().retry->phis().empty()) {
                continue;
            }
            auto* selection = llvm::SwitchInst::Create(first->subject, chain.back().retry,
                                                       static_cast<unsigned>(chain.size()));
            for (const auto& test : chain) {
                selection->addCase(test.key, test.matched);
            }
            llvm::ReplaceInstWithInst(first->branch, selection);
            changed = true;
        }
        if (!changed) {
            return llvm::PreservedAnalyses::all();
        }
        llvm::removeUnreachableBlocks(function);
        return llvm::PreservedAnalyses::none();
    }
};
} // namespace yugo
#endif
