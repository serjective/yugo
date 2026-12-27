#ifndef YUGO_MACHINE_CODE_H
#define YUGO_MACHINE_CODE_H
#include "yugo/mir.h"

namespace yugo {
// Byte offsets relative to the retained entry symbol. Slot i describes
// AsmBlock::operands[i] in the final register allocation.
struct MachineBlock {
    uint32_t entry = 0, end = 0;
    std::vector<unsigned> registers;
};
struct MachineInstruction {
    uint32_t word = 0, definitions = 0;
    bool flags = false;
};
struct MachineCode {
    std::vector<MachineInstruction> instructions;
    std::vector<MachineBlock> blocks;
    std::vector<uint32_t> returns;
    std::string error;
    SourceSpan location;
    bool block_only = false;
};
// Emit a standalone ARM64 object and check a second, annotated emission
// against its text. No LLVM objects escape this boundary.
MachineCode arm64_machine_code(const mir::Module& module, mir::FunctionId id,
                               const Sources& sources, bool blocks_only);
} // namespace yugo
#endif
