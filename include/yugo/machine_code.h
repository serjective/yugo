#ifndef YUGO_MACHINE_CODE_H
#define YUGO_MACHINE_CODE_H
#include "yugo/mir.h"

namespace yugo {
// Integer ABI after signature lowering. The implicit sret pointer uses X8
// and is not an argument slot. Slots 0..7 are registers; later ones have
// explicit byte offsets because Darwin packs narrow stack arguments.
struct MachineSlot {
    unsigned bytes = 0, offset = 0;
};
struct MachineABI {
    std::vector<MachineSlot> slots;
    unsigned stack_bytes = 0;
    bool indirect_result = false, packed_result = false;
};
// Byte offsets relative to the retained entry symbol. Slot i describes
// AsmBlock::operands[i] in the final register allocation.
struct MachineBlock {
    uint32_t entry = 0, end = 0;
    std::vector<unsigned> registers;
};
struct MachineInstruction {
    uint32_t word = 0, definitions = 0;
    bool flags = false, failure = false;
};
struct MachinePanic {
    uint32_t offset;
    std::string symbol;
};
struct MachineCode {
    MachineABI abi;
    std::vector<MachineInstruction> instructions;
    std::vector<MachineBlock> blocks;
    std::vector<uint32_t> returns;
    std::vector<MachinePanic> panics;
    uint32_t frame_size = 0;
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
