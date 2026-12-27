#include "yugo/cfg/arm64_asm.h"
#include "yugo/cfg/x86_asm.h"
#include <algorithm>

// Structural checks and the dump form of typed asm steps. The shape rules are the same for
// every architecture; each architecture adds the rules of its own opcodes, views and words.
namespace yugo::cfg {
namespace {
std::string register_problem(const AsmBlock& block, const AsmRegisterUse& use) {
    if (use.operand != asm_no_operand) {
        if (use.operand >= block.operands.size()) {
            return "a register names no operand of its block";
        }
        if (block.operands[use.operand].direction == AsmDirection::Sym) {
            return "a register names a sym operand";
        }
        if (use.pin.kind != AsmRegisterClass::None) {
            return "a register is both an operand and a pin";
        }
        return {};
    }
    if (use.pin.kind == AsmRegisterClass::None) {
        return "a register names neither an operand nor a pin";
    }
    return use.pin.number < 32 ? "" : "a pinned register is out of range";
}
AsmRegisterClass class_of(const AsmRegisterUse& use, const std::vector<AsmRegisterClass>& classes) {
    return use.operand != asm_no_operand
               ? (use.operand < classes.size() ? classes[use.operand] : AsmRegisterClass::None)
               : use.pin.kind;
}
std::string arm64_register_problem(const AsmRegisterUse& use,
                                   const std::vector<AsmRegisterClass>& classes) {
    if (use.view == 0 || use.view >= static_cast<uint8_t>(Arm64View::Count)) {
        return "a register has no arm64 view";
    }
    auto shape = arm64_view_shape(static_cast<Arm64View>(use.view));
    auto kind = class_of(use, classes);
    if (kind != AsmRegisterClass::None && shape.vector != (kind == AsmRegisterClass::Vector)) {
        return "a register view does not fit its class";
    }
    if (use.lane >= 0 && (!shape.vector || use.lane >= 128 / std::max<int>(shape.lane_bits, 1))) {
        return "a lane index is out of range";
    }
    return {};
}
std::string register_text(Architecture architecture, const AsmRegisterUse& use) {
    auto text = use.operand != asm_no_operand ? "%" + std::to_string(use.operand)
                                              : "$" + asm_register_name(use.pin, architecture);
    text += ":" + (is_x86(architecture) ? std::string(1, static_cast<char>(use.view))
                                        : std::to_string(use.view));
    if (use.lane >= 0) {
        text += "[" + std::to_string(use.lane) + "]";
    }
    return text;
}
} // namespace

std::string arm64_step_problem(const AsmBlock& block, const AsmStep& step,
                               const std::vector<AsmRegisterClass>& classes) {
    if (step.opcode >= static_cast<uint16_t>(Arm64Opcode::Count)) {
        return "an unknown arm64 opcode";
    }
    if (step.condition != asm_no_condition && step.condition > 15) {
        return "an unknown arm64 condition";
    }
    for (uint32_t i = step.first; i < step.first + step.count; ++i) {
        const auto& operand = block.step_operands[i];
        std::string problem;
        switch (operand.kind) {
        case AsmArgument::Register:
            problem = arm64_register_problem(operand.reg, classes);
            break;
        case AsmArgument::Memory:
            problem = arm64_register_problem(operand.reg, classes);
            if (problem.empty() && class_of(operand.reg, classes) == AsmRegisterClass::Vector) {
                problem = "a memory base is a vector register";
            }
            if (problem.empty() && operand.index.present()) {
                problem = arm64_register_problem(operand.index, classes);
            }
            if (problem.empty() && operand.word >= static_cast<uint8_t>(Arm64Word::Condition)) {
                problem = "a memory operand's extension is not a shift or extension word";
            }
            break;
        case AsmArgument::Word:
            if (operand.word >= static_cast<uint8_t>(Arm64Word::Count)) {
                problem = "an unknown arm64 operand word";
            }
            break;
        case AsmArgument::Immediate:
        case AsmArgument::List:
        case AsmArgument::Label:
            break;
        }
        if (!problem.empty()) {
            return problem;
        }
    }
    return {};
}

std::string asm_step_problem(Architecture architecture, const AsmBlock& block, const AsmStep& step,
                             const std::vector<AsmRegisterClass>& classes) {
    if (step.count > asm_step_operand_limit ||
        uint64_t{step.first} + step.count > block.step_operands.size()) {
        return "a step's operands lie outside its block";
    }
    if (step.line >= asm_line_count(block)) {
        return "a step names no line of its block";
    }
    for (uint32_t i = step.first; i < step.first + step.count; ++i) {
        const auto& operand = block.step_operands[i];
        std::string problem;
        switch (operand.kind) {
        case AsmArgument::Register:
            problem = register_problem(block, operand.reg);
            break;
        case AsmArgument::Memory:
            problem = register_problem(block, operand.reg);
            if (problem.empty() && operand.index.present()) {
                problem = register_problem(block, operand.index);
            }
            if (problem.empty() && operand.writeback > AsmWriteback::Post) {
                problem = "an unknown writeback";
            }
            if (problem.empty() && operand.writeback == AsmWriteback::Post &&
                i + 1 == step.first + step.count) {
                problem = "a post-indexed memory operand has no step operand after it";
            }
            break;
        case AsmArgument::List: {
            if (operand.count == 0 ||
                uint64_t{i} + operand.count >= uint64_t{step.first} + step.count) {
                problem = "a register list is empty or runs past its step";
            }
            for (uint32_t k = 1; problem.empty() && k <= operand.count; ++k) {
                if (block.step_operands[i + k].kind != AsmArgument::Register) {
                    problem = "a register list holds something other than registers";
                }
            }
            break;
        }
        case AsmArgument::Label:
            if (operand.value < 0 || static_cast<uint64_t>(operand.value) > block.steps.size()) {
                problem = "a label names no step of its block";
            }
            break;
        case AsmArgument::Immediate:
        case AsmArgument::Word:
            break;
        default:
            problem = "an unknown operand kind";
        }
        if (!problem.empty()) {
            return problem;
        }
    }
    switch (architecture) {
    case Architecture::Arm64:
        return arm64_step_problem(block, step, classes);
    case Architecture::X86:
    case Architecture::X86_64: {
        if (step.opcode >= std::size(x86_instructions) || step.condition != asm_no_condition) {
            return "invalid x86 opcode or condition";
        }
        const auto& op = x86_instructions[step.opcode];
        auto args = std::span(block.step_operands).subspan(step.first, step.count);
        for (auto& arg : args) {
            for (auto* use : {&arg.reg, &arg.index}) {
                if (!use->present()) {
                    continue;
                }
                if (auto problem = register_problem(block, *use); !problem.empty()) {
                    return problem;
                }
                if (use->view == 'y' && !block.uses_ymm) {
                    return "a YMM step needs upper register storage";
                }
                auto kind = class_of(*use, classes);
                if (kind == AsmRegisterClass::None ||
                    (kind == AsmRegisterClass::Vector) != x86_vector(use->view)) {
                    return "x86 register class does not match its view";
                }
                if (use->operand == asm_no_operand) {
                    if (!asm_register_problem(use->pin, true, architecture).empty() ||
                        !((kind == AsmRegisterClass::General ? block.general_clobbers
                                                             : block.vector_clobbers) &
                          (1u << use->pin.number))) {
                        return "invalid or unclobbered x86 pin";
                    }
                }
            }
        }
        if (op.name == "pblendvb" && !(block.vector_clobbers & 1u)) {
            return "implicit xmm0 mask missing from clobbers";
        }
        if (op.flags() && block.has(AsmPreservesFlags)) {
            return "x86 flag effects disagree with the block";
        }
        for (size_t i = 0; i < args.size(); ++i) {
            if (args[i].kind == AsmArgument::Memory && op.form != X86Form::Address &&
                (block.has(AsmNoMemory) ||
                 (!i && op.writes_destination() && block.has(AsmReadonly)))) {
                return "x86 memory effects disagree with the block";
            }
        }
        return x86_form_problem(architecture, op, args);
    }
    case Architecture::Wasm32:
    case Architecture::RiscV64:
        return "typed asm steps are not defined for this architecture";
    }
    return {};
}

std::string asm_step_text(Architecture architecture, const AsmBlock& block, const AsmStep& step) {
    std::string text = architecture == Architecture::Arm64
                           ? std::string(arm64_mnemonic(static_cast<Arm64Opcode>(step.opcode)))
                       : is_x86(architecture) && step.opcode < std::size(x86_instructions)
                           ? std::string(x86_instructions[step.opcode].name)
                           : "op" + std::to_string(step.opcode);
    if (step.condition != asm_no_condition) {
        text += "." + std::to_string(step.condition);
    }
    for (uint32_t i = step.first; i < step.first + step.count && i < block.step_operands.size();
         ++i) {
        const auto& operand = block.step_operands[i];
        text += " ";
        switch (operand.kind) {
        case AsmArgument::Register:
            text += register_text(architecture, operand.reg);
            break;
        case AsmArgument::Immediate:
            text += "#" + std::to_string(operand.value);
            break;
        case AsmArgument::Memory:
            text += "[" + register_text(architecture, operand.reg);
            if (operand.index.present()) {
                text += "+" + register_text(architecture, operand.index);
                if (is_x86(architecture) && operand.amount != 1) {
                    text += "*" + std::to_string(operand.amount);
                }
            }
            if (is_x86(architecture) && operand.word) {
                text += "." + std::string(operand.word == 8    ? "b"
                                          : operand.word == 16 ? "w"
                                          : operand.word == 64 ? "q"
                                                               : "d");
            } else if (operand.word || operand.has_amount) {
                text += " w" + std::to_string(operand.word) + "<<" + std::to_string(operand.amount);
            }
            if (operand.value) {
                text += " #" + std::to_string(operand.value);
            }
            text += operand.writeback == AsmWriteback::Pre    ? "]!"
                    : operand.writeback == AsmWriteback::Post ? "]+"
                                                              : "]";
            break;
        case AsmArgument::List:
            text += "{" + std::to_string(operand.count) + "}";
            if (operand.value >= 0) {
                text += "[" + std::to_string(operand.value) + "]";
            }
            break;
        case AsmArgument::Label:
            text += "->" + std::to_string(operand.value);
            break;
        case AsmArgument::Word:
            text += "w" + std::to_string(operand.word);
            if (operand.has_amount) {
                text += "<<" + std::to_string(operand.amount);
            }
            break;
        }
    }
    return text;
}
std::vector<AsmLoopRange> asm_loop_ranges(const AsmBlock& block, std::string& problem,
                                          bool& irreducible) {
    problem.clear();
    irreducible = false;
    struct Edge {
        uint32_t from, to;
    };
    std::vector<Edge> edges;
    std::vector<AsmLoopRange> ranges;
    for (uint32_t pc = 0; pc < block.steps.size(); ++pc) {
        const auto& step = block.steps[pc];
        for (uint32_t k = 0; k < step.count && step.first + k < block.step_operands.size(); ++k) {
            const auto& operand = block.step_operands[step.first + k];
            if (operand.kind != AsmArgument::Label || operand.value < 0) {
                continue;
            }
            auto target = static_cast<uint32_t>(operand.value);
            edges.push_back({pc, target});
            if (target > pc) {
                continue;
            }
            auto found = std::find_if(ranges.begin(), ranges.end(),
                                      [&](const AsmLoopRange& r) { return r.head == target; });
            if (found == ranges.end()) {
                ranges.push_back({target, pc, 0});
            } else {
                found->last = std::max(found->last, pc);
            }
        }
    }
    std::sort(ranges.begin(), ranges.end(), [](const AsmLoopRange& a, const AsmLoopRange& b) {
        return a.head != b.head ? a.head < b.head : a.last > b.last;
    });
    for (size_t i = 0; i < block.loops.size(); ++i) {
        const auto& loop = block.loops[i];
        if (i && loop.head <= block.loops[i - 1].head) {
            problem = "loop annotations are not in ascending order";
            return ranges;
        }
        if (loop.unroll > asm_unroll_limit || (!loop.unroll && !loop.contract)) {
            problem = "a loop's unroll bound is out of range";
            return ranges;
        }
        auto found = std::find_if(ranges.begin(), ranges.end(),
                                  [&](const AsmLoopRange& r) { return r.head == loop.head; });
        if (found == ranges.end()) {
            problem = "a loop annotation is on a step that nothing branches back to";
            return ranges;
        }
        found->unroll = loop.unroll;
        found->contract = loop.contract;
    }
    for (size_t a = 0; a < ranges.size(); ++a) {
        for (size_t b = a + 1; b < ranges.size(); ++b) {
            // Sorted by head: b starts at or after a. It is nested, or starts after a ends.
            if (ranges[b].head <= ranges[a].last && ranges[b].last > ranges[a].last) {
                irreducible = true;
            }
        }
        for (const auto& edge : edges) {
            bool outside = edge.from < ranges[a].head || edge.from > ranges[a].last;
            if (outside && edge.to > ranges[a].head && edge.to <= ranges[a].last) {
                irreducible = true;
            }
        }
    }
    return ranges;
}
} // namespace yugo::cfg
