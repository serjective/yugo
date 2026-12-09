#ifndef YUGO_MIR_INTERPRET_ASM_H
#define YUGO_MIR_INTERPRET_ASM_H
#include "interpreter_memory.h"
#include <functional>

// Executes the typed steps of a structured asm block (cfg::AsmBlock::steps) with the
// architecture's instruction semantics over concrete values.
namespace yugo::mir::interpreter_detail {
struct AsmHost {
    // Charges one interpreter step at a source span; throws when the budget is spent.
    std::function<void(SourceSpan)> tick;
    // Reports a trap at a source span; never returns.
    std::function<void(SourceSpan, std::string)> trap;
};
// `inputs` are the values of the instruction's operands, in order. Returns the result value
// (empty when the block has no outputs).
Value run_asm_block(const Module& module, Memory& memory, const Function& function,
                    const Instruction& instruction, const std::vector<Value>& inputs,
                    const AsmHost& host);
}
#endif
