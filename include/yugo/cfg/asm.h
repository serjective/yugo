#ifndef YUGO_CFG_ASM_H
#define YUGO_CFG_ASM_H
#include "yugo/support.h"
#include "yugo/target.h"
#include <cstdint>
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
    Sym
};
struct AsmOperand {
    AsmDirection direction = AsmDirection::In;
    AsmRegister reg;
};
constexpr uint32_t asm_no_operand = UINT32_MAX;
struct AsmSegment {
    std::string text;
    uint32_t operand = asm_no_operand;
    char modifier = 0;
    uint32_t offset = 0;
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
constexpr size_t asm_template_limit = 16384, asm_line_limit = 512, asm_operand_limit = 64,
                 asm_clobber_limit = 64;
}
#endif
