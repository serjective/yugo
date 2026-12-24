#ifndef YUGO_LLVM_LANE_LOOPS_H
#define YUGO_LLVM_LANE_LOOPS_H
#include "yugo/mir.h"
#include <llvm/Transforms/InstCombine/InstCombine.h>
#include <llvm/Transforms/Scalar/LoopPassManager.h>
#include <llvm/Transforms/Scalar/LoopRotation.h>
#include <llvm/Transforms/Scalar/SROA.h>
#include <llvm/Transforms/Scalar/SimplifyCFG.h>
#include <llvm/Transforms/Vectorize/LoopVectorize.h>

namespace yugo {
inline bool stores_lane(const mir::Types& types, const mir::Function& fn,
                        const mir::Instruction& in, uint64_t width) {
    auto base = in.place.base.local();
    const auto& path = in.place.projections;
    if (in.op != mir::Op::Store || !base || path.size() != 2 ||
        path[0].kind != mir::ProjectionKind::Field || path[0].field != 0 ||
        path[1].kind != mir::ProjectionKind::Index) {
        return false;
    }
    auto type = fn.locals[base.value].type;
    return types[type].kind == mir::TypeKind::Record && types.record(type).simd &&
           types.array(types.record(type).fields[0].type).count == width;
}

// Select small helpers that map 0..<N over the lanes of an N-wide vector.
// This is a cost filter only. It grants no alias, bounds or arithmetic
// guarantees. LLVM must still prove the loop safe to vectorize.
inline bool has_lane_loop(const mir::Types& types, const mir::Function& fn) {
    using enum mir::Op;
    if (fn.coroutine || fn.naked || fn.blocks.size() > 256) {
        return false;
    }
    for (const auto& pre : fn.blocks) {
        const auto& init = pre.instructions;
        if (pre.terminator.kind != mir::TermKind::Jump || init.size() < 3) {
            continue;
        }
        // Range lowering emits the two bounds followed by the counter store.
        const auto& start = init[init.size() - 3];
        const auto& end = init[init.size() - 2];
        const auto& counter = init.back();
        if (start.op != Constant || start.integer != 0 || end.op != Constant ||
            counter.op != Store || counter.operands[0] != start.result) {
            continue;
        }
        auto header_id = pre.terminator.first;
        const auto& header = fn.blocks[header_id.value];
        if (header.terminator.kind != mir::TermKind::Branch || header.instructions.size() != 1) {
            continue;
        }
        const auto& test = header.instructions.front();
        if (test.op != Binary || test.binary != mir::Binary::Less ||
            test.operands[0] != counter.place.base.local() || test.operands[1] != end.result) {
            continue;
        }
        const auto& body = fn.blocks[header.terminator.first.value];
        if (body.terminator.kind != mir::TermKind::Jump) {
            continue;
        }
        const auto& latch = fn.blocks[body.terminator.first.value].terminator;
        if (latch.kind != mir::TermKind::Jump || latch.first != header_id) {
            continue;
        }
        for (const auto& in : body.instructions) {
            if (stores_lane(types, fn, in, end.integer)) {
                return true;
            }
        }
    }
    return false;
}

// Keep the loop intact until the loop vectorizer has seen it. After forced
// inlining and unrolling, even a few dependent rounds can exceed SLP's
// search depth. Promote the index, fold proven guards, then rotate the
// loop so LLVM can see its fixed trip count and vectorize the whole map.
inline llvm::FunctionPassManager lane_loop_pipeline() {
    llvm::FunctionPassManager passes;
    passes.addPass(llvm::SROAPass(llvm::SROAOptions::ModifyCFG));
    passes.addPass(llvm::InstCombinePass());
    passes.addPass(llvm::SimplifyCFGPass());
    passes.addPass(llvm::createFunctionToLoopPassAdaptor(llvm::LoopRotatePass()));
    passes.addPass(llvm::LoopVectorizePass());
    passes.addPass(llvm::SimplifyCFGPass());
    return passes;
}
} // namespace yugo
#endif
