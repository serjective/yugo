#ifndef YUGO_CFG_ASM_H
#define YUGO_CFG_ASM_H
#include "yugo/support.h"
#include "yugo/target.h"
#include <algorithm>
#include <bit>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// AsmBlock stores no type IDs: operand and result locals supply types for each instance.
namespace yugo::cfg {
using AsmId = Id<struct AsmTag>; // asm_blocks[value]; value 0 is a valid block.
enum class AsmDirection : uint8_t {
    In,
    Out,     // Writes one output, possibly before the inputs are read (early clobber).
    LateOut, // Writes one output after the inputs are read (may share an input's register).
    InOut,
    Sym,
    // Any architecture: holds one register of class `scratch` for the whole block, chosen
    // by the backend. The instruction passes no
    // operand for it and its result has no field for it; the value left in it is dropped.
    Scratch
};
struct AsmOperand {
    AsmDirection direction = AsmDirection::In;
    AsmRegister reg;
    // General or Vector for a Scratch operand, which names no register; None otherwise.
    AsmRegisterClass scratch = AsmRegisterClass::None;
    // Only x86-64 YMM scratch operands need a 32-byte allocation.
    bool wide = false;
};
constexpr uint32_t asm_no_operand = UINT32_MAX;
struct AsmSegment {
    std::string text;
    uint32_t operand = asm_no_operand;
    char modifier = 0;
    uint32_t offset = 0;
};
// A structured block also records its instructions as typed steps, in the order they run
// when no branch is taken. The text in `segments` is what the backend assembles; the steps
// are what the interpreter executes and the proof generator reasons about, so the two must
// describe the same instructions. Opcode, view, condition and word codes belong to the
// module's architecture (arm64: include/yugo/cfg/arm64_asm.h). Steps name operands by index
// and machine registers by number: no types, no syntax.
enum class AsmArgument : uint8_t { Register, Immediate, Memory, List, Label, Word };
enum class AsmWriteback : uint8_t { None, Pre, Post };
struct AsmRegisterUse {
    // AsmBlock::operands index. asm_no_operand for a pinned register, named by `pin`, and for
    // an absent register (an unused Memory index).
    uint32_t operand = asm_no_operand;
    AsmRegister pin;
    uint8_t view = 0;
    int8_t lane = -1; // The lane index written in brackets, or -1.
    bool present() const {
        return operand != asm_no_operand || pin.kind != AsmRegisterClass::None;
    }
};
struct AsmStepOperand {
    AsmArgument kind = AsmArgument::Immediate;
    AsmRegisterUse reg;   // Register: the register. Memory: the base.
    AsmRegisterUse index; // Memory: the index register, when present.
    // Immediate: the value. Memory: the displacement. Label: the step the label precedes
    // (steps.size() for a label at the end). List: its lane index or -1. Word: its amount.
    int64_t value = 0;
    uint8_t word = 0;        // Word: the word code. Memory: the index's extension word.
    bool has_amount = false; // Word, or Memory with an index: an amount was written in `amount`.
    uint8_t amount = 0;
    AsmWriteback writeback = AsmWriteback::None; // Memory. Post: the next operand is the step.
    uint8_t count = 0; // List: this many Register operands follow as its members.
};
constexpr uint8_t asm_no_condition = UINT8_MAX;
struct AsmStep {
    uint16_t opcode = 0;
    uint8_t condition = asm_no_condition;
    uint8_t count = 0;  // Operands, including the members that follow a List.
    uint32_t first = 0; // The first of them in AsmBlock::step_operands.
    uint32_t line = 0;  // The emitted line, an index into line_spans.
};
// What the author stated about a loop of a printed block, for the proof generator. The
// interpreter and the backend ignore it.
struct AsmLoop {
    uint32_t head = 0;   // The step a backward branch returns to.
    uint32_t unroll = 0; // Run the body at most this many times and prove the loop has left.
    // Nonzero: the loop has invariant clauses, held by the proof program under this key.
    uint32_t contract = 0;
};
// A loop found in the steps: every step a backward branch targets is a head, and its body
// runs to the last step that branches back to it.
struct AsmLoopRange {
    uint32_t head = 0, last = 0;
    uint32_t unroll = 0, contract = 0; // From the AsmLoop at this head, else 0.
};
enum AsmOption : uint8_t {
    AsmPure = 1u << 0,
    AsmNoMemory = 1u << 1,
    AsmReadonly = 1u << 2,
    AsmPreservesFlags = 1u << 3,
    AsmNoReturn = 1u << 4
};
struct AsmBlock {
    std::vector<AsmSegment> segments;
    std::vector<AsmOperand> operands;
    uint8_t options = 0;
    uint32_t general_clobbers = 0, vector_clobbers = 0;
    // A written YMM register/clobber or :y view requires AVX even after aliases are
    // canonicalized to one vector register number. Operand widths are checked separately.
    bool uses_ymm = false;
    SourceSpan template_span;
    std::vector<std::pair<uint32_t, uint32_t>> source_map;
    // A block printed from parsed instructions records the source of each emitted line here,
    // one span per line, and leaves source_map empty. A template block leaves this empty.
    std::vector<SourceSpan> line_spans;
    // Typed instructions of a printed block; empty for a template block.
    std::vector<AsmStep> steps;
    std::vector<AsmStepOperand> step_operands;
    // Loop annotations, by ascending head.
    std::vector<AsmLoop> loops;
    bool naked = false;
    bool has(AsmOption option) const {
        return options & option;
    }
};
inline bool asm_reads(AsmDirection direction) {
    return direction == AsmDirection::In || direction == AsmDirection::InOut ||
           direction == AsmDirection::Sym;
}
inline bool asm_writes(AsmDirection direction) {
    return direction == AsmDirection::Out || direction == AsmDirection::LateOut ||
           direction == AsmDirection::InOut;
}
inline std::pair<size_t, size_t> asm_arity(const AsmBlock& block) {
    size_t inputs = 0, outputs = 0;
    for (const auto& operand : block.operands) {
        inputs += asm_reads(operand.direction);
        outputs += asm_writes(operand.direction);
    }
    return {inputs, outputs};
}
inline SourceSpan asm_source_span(const AsmBlock& block, uint32_t begin, uint32_t end) {
    if (block.source_map.empty() || end <= begin) {
        return block.template_span;
    }
    auto source = [&](uint32_t offset) {
        auto point = block.source_map.front();
        for (const auto& candidate : block.source_map) {
            if (candidate.first > offset) {
                break;
            }
            point = candidate;
        }
        return point.second + (offset - point.first);
    };
    return {block.template_span.file, source(begin), source(end - 1) + 1};
}
constexpr size_t asm_step_limit = 4096, asm_step_operand_limit = 8;
constexpr uint32_t asm_unroll_limit = 64;
constexpr size_t asm_template_limit = 16384, asm_line_limit = 512, asm_operand_limit = 64,
                 asm_clobber_limit = 64;
struct AsmRegisterDemand {
    unsigned general = 0, vector = 0;
};
// The registers one block may hold at once on an architecture, counting every register
// operand and every clobber no operand names; nullopt where no budget has been measured,
// and the backend's allocation failure is the only report.
// arm64: LLVM allocates 29 general registers on macOS (30 or 31 elsewhere) and all 32
// vector registers; past that its optimizing allocator searches for seconds before failing.
// 26 keeps the base pointer and two more registers free.
constexpr std::optional<AsmRegisterDemand> asm_register_limit(Architecture architecture) {
    switch (architecture) {
    case Architecture::Arm64:
        return AsmRegisterDemand{26, 32};
    case Architecture::X86:
        return AsmRegisterDemand{5, 8};
    case Architecture::X86_64:
    case Architecture::Wasm32:
    case Architecture::RiscV64:
        return std::nullopt;
    }
    return std::nullopt;
}
// `classes` gives the register class of each operand (None for sym). An operand and a clobber
// cannot share a register, so a clobber counts unless an operand names that register.
inline AsmRegisterDemand asm_register_demand(const AsmBlock& block,
                                             const std::vector<AsmRegisterClass>& classes) {
    AsmRegisterDemand demand;
    uint32_t named_general = 0, named_vector = 0;
    for (size_t i = 0; i < block.operands.size() && i < classes.size(); ++i) {
        demand.general += classes[i] == AsmRegisterClass::General;
        demand.vector += classes[i] == AsmRegisterClass::Vector;
        auto reg = block.operands[i].reg;
        if (reg.number >= 32) {
            continue;
        }
        if (reg.kind == AsmRegisterClass::General) {
            named_general |= uint32_t{1} << reg.number;
        } else if (reg.kind == AsmRegisterClass::Vector) {
            named_vector |= uint32_t{1} << reg.number;
        }
    }
    demand.general += static_cast<unsigned>(std::popcount(block.general_clobbers & ~named_general));
    demand.vector += static_cast<unsigned>(std::popcount(block.vector_clobbers & ~named_vector));
    return demand;
}
// Empty when `step` is well formed for `block` on `architecture`: its operands lie in the
// block, registers name operands or pins, labels name steps, and the architecture's own
// codes are in range. `classes` gives each block operand's register class (None for sym).
std::string asm_step_problem(Architecture architecture, const AsmBlock& block, const AsmStep& step,
                             const std::vector<AsmRegisterClass>& classes);
// One step in the MIR dump: the mnemonic, then operands by index, view code and value.
std::string asm_step_text(Architecture architecture, const AsmBlock& block, const AsmStep& step);
// The loops of a printed block, outermost first by ascending head. `problem` is set when an
// annotation is malformed (a head that no step branches back to, a bound out of range,
// heads out of order). `irreducible` is set when the loops are legal assembly that the
// structured passes cannot follow: two loops that overlap without nesting, or a branch from
// outside a loop into its body.
std::vector<AsmLoopRange> asm_loop_ranges(const AsmBlock& block, std::string& problem,
                                          bool& irreducible);
inline size_t asm_line_count(const AsmBlock& block) {
    size_t lines = 1;
    for (const auto& segment : block.segments) {
        lines += static_cast<size_t>(std::count(segment.text.begin(), segment.text.end(), '\n'));
    }
    return lines;
}
} // namespace yugo::cfg
#endif
