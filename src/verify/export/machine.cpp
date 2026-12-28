#include "../portable/library.h"
#include "program.h"
#include "yugo/cfg/arm64_asm.h"
#include "yugo/machine_code.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <iomanip>
#include <sstream>

namespace yugo::proof::exec {
namespace {
#ifdef YUGO_MACHINE_EXPORT
using std::to_string;
std::string join(const std::vector<std::string>& parts, const std::string& separator) {
    std::string text;
    for (const auto& part : parts) {
        if (!text.empty()) {
            text += separator;
        }
        text += part;
    }
    return text;
}
std::string list(const std::vector<std::string>& items, const std::string& type) {
    return "([" + join(items, "; ") + "] : (" + type + ") list)";
}
std::string hex_word(uint32_t word) {
    std::ostringstream out;
    out << "0x" << std::hex << std::setfill('0') << std::setw(8) << word << "w";
    return out.str();
}
std::string def(const std::string& name, const std::string& rhs) {
    return "Definition " + name + "_def:\n  " + name + " = " + rhs + "\nEnd\n\n";
}
std::string registers(uint32_t mask) {
    std::vector<std::string> writes;
    for (unsigned r = 0; r < 32; ++r) {
        if (mask & (1u << r)) {
            writes.push_back(to_string(r));
        }
    }
    return list(writes, "num");
}

struct Argument {
    std::string name;
    unsigned slot, bits;
    bool span, writable, indirect, signed_value, boolean;
};
std::vector<Argument> parameters(const mir::Module& module, const mir::Function& f) {
    std::vector<Argument> args;
    unsigned slot = 0;
    for (const auto& input : f.parameters) {
        bool span = module.types[input.type].kind == mir::TypeKind::Span;
        auto type = span ? module.types.span(input.type).element : input.type;
        bool boolean = type == mir::builtin(mir::Builtin::Bool);
        bool writable = span && module.types.span(input.type).writable;
        bool indirect = input.convention == cfg::Convention::Inout;
        if ((!module.types.integer(type) && !(boolean && !span)) ||
            (input.convention != cfg::Convention::Owned && (!indirect || span))) {
            throw Failure(f.span,
                          "unsupported ARM64 asm parameter " + input.name +
                              " (expected an integer, Bool, inout integer or integer span)");
        }
        auto scalar = module.types.numeric(type);
        args.push_back({input.name, slot, boolean ? 1u : scalar.bits, span, writable, indirect,
                        scalar.is_signed, boolean});
        slot += span ? 2 : 1;
    }
    return args;
}

struct ResultField {
    unsigned bits, reg, shift;
    uint64_t offset;
    bool boolean;
};
struct Result {
    std::vector<ResultField> fields;
    uint64_t size = 0, alignment = 0;
};

Result result_layout(const mir::Module& module, const mir::Function& f, const MachineABI& abi) {
    const auto id = f.result;
    const auto& types = module.types;
    if (types.integer(id) || id == mir::builtin(mir::Builtin::Bool) ||
        id == mir::builtin(mir::Builtin::Void)) {
        return {};
    }
    if (types[id].kind != mir::TypeKind::Record) {
        throw Failure(f.span, "unsupported ARM64 result (expected scalar or integer struct)");
    }
    const auto& record = types.record(id);
    auto layout = types.layout(id, module.target);
    if (!layout || record.fields.empty() || record.simd || record.union_layout ||
        record.c_layout.explicit_layout || record.c_layout.opaque || record.destructor) {
        throw Failure(f.span, "unsupported ARM64 struct result layout");
    }
    mir::LayoutTable layouts(types, module.target);
    const auto& positions = layouts.field_positions(id);
    const auto& offsets = layouts.field_offsets(id);
    Result result{{}, layout->size, layout->alignment};
    for (size_t i = 0; i < record.fields.size(); ++i) {
        const auto& field = record.fields[i];
        const auto boolean = field.type == mir::builtin(mir::Builtin::Bool);
        if (!types.integer(field.type) && !boolean) {
            throw Failure(field.span, "unsupported ARM64 result field " + field.name);
        }
        const unsigned bits = boolean ? 1 : types.numeric(field.type).bits;
        const auto offset = offsets.at(i);
        const unsigned shift = abi.packed_result ? (offset % 8) * 8 : 0;
        const unsigned reg = abi.indirect_result ? 8
                             : abi.packed_result ? unsigned(offset / 8)
                                                 : positions.at(i);
        if (bits + shift > 64 || (!abi.indirect_result && reg > 7)) {
            throw Failure(field.span, "unsupported ARM64 register result field " + field.name);
        }
        result.fields.push_back({bits, reg, shift, offset, boolean});
    }
    return result;
}

std::string input_slot(const MachineABI& abi, unsigned index) {
    if (index < 8) {
        return "s.REG " + to_string(index) + "w";
    }
    const auto& slot = abi.slots.at(index);
    return "ym_load s.MEM s.SP_EL0 " + to_string(slot.offset) + " " + to_string(slot.bytes);
}
void validate_block(const cfg::AsmBlock& block) {
    if (block.steps.empty() || block.line_spans.empty() || block.naked) {
        throw Failure(block.template_span,
                      "asm machine export needs structured ARM64 instructions");
    }
    for (const auto& step : block.steps) {
        for (unsigned i = 0; i < step.count; ++i) {
            const auto& arg = block.step_operands.at(step.first + i);
            for (auto reg : {arg.reg, arg.index}) {
                if (reg.pin.kind == AsmRegisterClass::Vector ||
                    reg.view >= unsigned(cfg::Arm64View::B)) {
                    throw Failure(
                        block.line_spans.at(step.line),
                        "unsupported ARM64 vector instruction " +
                            std::string(cfg::arm64_mnemonic(cfg::Arm64Opcode(step.opcode))));
                }
            }
        }
    }
    for (const auto& operand : block.operands) {
        if (operand.direction == cfg::AsmDirection::Sym ||
            operand.reg.kind == AsmRegisterClass::Vector ||
            operand.scratch == AsmRegisterClass::Vector || block.vector_clobbers) {
            throw Failure(block.template_span, "unsupported ARM64 asm symbol or vector register");
        }
    }
}

// Structured asm captures inputs on first use. Recover their public source
// names from Collect, without guessing argument order from the instructions.
std::vector<std::string> operand_names(const Compilation& c, const cfg::AsmBlock& block) {
    std::vector<std::string> names(block.operands.size());
    for (const auto& [id, sources] : c.semantics.asm_sources) {
        const auto& syntax = c.ast[NodeId{id}];
        if (syntax.span != block.template_span || sources.size() != names.size()) {
            continue;
        }
        auto outputs = c.ast.children(syntax.asm_results());
        for (size_t i = 0; i < names.size(); ++i) {
            const auto source = sources[i].value;
            if (source && c.ast[source].name) {
                names[i] = c.atoms.get(c.ast[source].name);
            } else if (i < outputs.size()) {
                names[i] = c.atoms.get(c.ast[outputs[i]].name);
            }
        }
        break;
    }
    return names;
}
std::string metadata(const Compilation& c, const mir::Function& f, const MachineCode& code,
                     const std::string& name, const std::vector<Argument>& args,
                     const Result& result) {
    std::string out;
    std::vector<std::string> words, returns, inputs, spans, failures;
    uint32_t writes = 0;
    bool flags = false;
    for (unsigned i = 0; i < code.instructions.size(); ++i) {
        const auto& op = code.instructions[i];
        if (op.failure) {
            failures.push_back(to_string(4 * i));
            continue;
        }
        if (code.block_only && !op.word) {
            continue;
        }
        words.push_back("(" + to_string(4 * i) + ", " + hex_word(op.word) + ")");
        writes |= op.definitions;
        flags |= op.flags;
    }
    for (auto offset : code.returns) {
        returns.push_back(to_string(offset));
    }
    out += def(name + "_code", list(words, "num # word32"));
    if (!failures.empty()) {
        // ym_steps requires membership in _code at every PC. Relocated
        // words have no executable entry and no assumed placeholder bytes.
        out += def(name + "_failure_offsets", list(failures, "num"));
        for (const auto& call : code.panics) {
            out += def(name + "_panic_" + to_string(call.offset) + "_" + identifier(call.symbol),
                       "(" + to_string(call.offset) + ":num)");
        }
    }
    if (!code.block_only) {
        out += def(name + "_entry", "(0:num)");
        out += def(name + "_returns", list(returns, "num"));
        out += def(name + "_frame_size", "(" + to_string(code.frame_size) + ":num)");
    }
    out += def(name + "_clobbers", registers(writes));
    out += def(name + "_nzcv", flags ? "T" : "F");
    for (size_t i = 0; i < args.size(); ++i) {
        const auto& arg = args[i];
        auto index = to_string(i);
        const auto slot = to_string(arg.slot);
        inputs.push_back("(" + index + ", " + slot + ", " + to_string(arg.bits) + ", " +
                         (arg.indirect ? "T" : "F") + ")");
        out += def(name + "_arg_" + index + "_" + identifier(arg.name), "(" + slot + ":num)");
        if (arg.span) {
            spans.push_back("(" + index + ", " + slot + ", " + to_string(arg.slot + 1) + ", " +
                            to_string(arg.bits / 8) + ", " + (arg.writable ? "T" : "F") + ")");
        }
    }
    out += def(name + "_inputs", list(inputs, "num # num # num # bool"));
    out += def(name + "_spans", list(spans, "num # num # num # num # bool"));
    std::vector<std::string> stack;
    for (size_t i = 8; i < code.abi.slots.size(); ++i) {
        const auto& slot = code.abi.slots[i];
        stack.push_back("(" + to_string(i) + ", " + to_string(slot.offset) + ", " +
                        to_string(slot.bytes) + ")");
    }
    if (!stack.empty()) {
        out += def(name + "_stack_args", list(stack, "num # num # num"));
    }
    if (c.module.types.integer(f.result) || f.result == mir::builtin(mir::Builtin::Bool)) {
        out += def(name + "_result_register", "(0:num)");
    } else if (!result.fields.empty()) {
        out += def(name + "_result_indirect", code.abi.indirect_result ? "T" : "F");
        out += def(name + "_result_size", "(" + to_string(result.size) + ":num)");
        for (size_t i = 0; i < result.fields.size(); ++i) {
            const auto& field = result.fields[i];
            const auto& key = c.module.types.record(f.result).fields.at(i).name;
            out += def(name + "_result_" + to_string(i) + "_" + identifier(key),
                       "((" + to_string(field.reg) + ", " + to_string(field.shift) + ", " +
                           to_string(field.bits) + ", " + to_string(field.offset) +
                           ") : num # num # num # num)");
        }
    }
    for (size_t b = 0; b < code.blocks.size(); ++b) {
        const auto prefix = name + "_block" + to_string(b);
        const auto& a = f.asm_blocks[b];
        const auto& m = code.blocks[b];
        std::vector<std::string> in, outs, scratch, labels;
        out += def(prefix + "_entry", "(" + to_string(m.entry) + ":num)");
        out += def(prefix + "_exit", "(" + to_string(m.end) + ":num)");
        const auto names = operand_names(c, a);
        for (size_t i = 0; i < a.operands.size(); ++i) {
            auto direction = a.operands[i].direction;
            const auto reg = to_string(m.registers.at(i));
            if (!names[i].empty()) {
                out += def(prefix + "_operand_" + to_string(i) + "_" + identifier(names[i]),
                           "(" + reg + ":num)");
            }
            if (cfg::asm_reads(direction)) {
                in.push_back(reg);
            }
            if (cfg::asm_writes(direction)) {
                outs.push_back(reg);
            }
            if (direction == cfg::AsmDirection::Scratch) {
                scratch.push_back(reg);
            }
        }
        out += def(prefix + "_inputs", list(in, "num"));
        out += def(prefix + "_outputs", list(outs, "num"));
        out += def(prefix + "_scratch", list(scratch, "num"));
        unsigned step = 0;
        uint32_t clobbers = a.general_clobbers;
        bool nzcv = false;
        for (size_t line = 0; line < a.line_spans.size(); ++line) {
            const auto offset = m.entry + step * 4;
            if (step < a.steps.size() && a.steps[step].line == line) {
                const auto& ins = code.instructions.at(offset / 4);
                clobbers |= ins.definitions;
                nzcv |= ins.flags;
                ++step;
                continue;
            }
            const auto text = c.sources.text(a.line_spans.at(line));
            auto label = text.substr(0, text.find_first_of(": \t\n"));
            const auto id = prefix + "_label_" + identifier(label) + "_" + to_string(line);
            out += def(id, "(" + to_string(offset) + ":num)");
            labels.push_back(id);
        }
        out += def(prefix + "_labels", list(labels, "num"));
        out += def(prefix + "_clobbers", registers(clobbers));
        out += def(prefix + "_nzcv", nzcv ? "T" : "F");
    }
    return out;
}
// Consume Collect's typed proof expressions. A missing translation cannot
// be treated as an additional assumption, even on a short-circuit path.
class Requirements {
  public:
    Requirements(const Compilation& c, const std::vector<Argument>& args) : c_(c), args_(args) {}
    std::string expression(ExprId id, unsigned depth = 0) {
        const auto& e = c_.proofs.expressions.at(id.value);
        if (++work_ > 16384 || depth > 96) {
            throw Failure(e.span, "ARM64 requires expression budget exhausted", "E0900");
        }
        auto child = [&](size_t i) { return expression(e.arguments.at(i), depth + 1); };
        const auto& type = c_.proofs.types.at(e.type.value);
        switch (e.kind) {
        case ExprKind::Boolean:
            return e.literal == "true" ? "T" : "F";
        case ExprKind::Integer:
            return "(" + e.literal + ":int)";
        case ExprKind::Forall: {
            const auto& var = c_.proofs.variables.at(e.variable.value);
            const auto& domain = c_.proofs.types.at(var.type.value);
            if (domain.kind != proof::TypeKind::Native ||
                domain.native != c_.semantics.types.named("Int")) {
                throw Failure(var.span, "ARM64 forall requires an Int binder");
            }
            // Quantify over the full signed Int domain, including negative indices.
            // Only the source guard restricts where the body must hold.
            bound_.push_back(e.variable);
            const auto binder = "q" + to_string(bound_.size());
            auto body = child(0);
            bound_.pop_back();
            return "(!" + binder + ":word64. " + body + ")";
        }
        case ExprKind::Variable:
            if (auto it = std::ranges::find(bound_, e.variable); it != bound_.end()) {
                return "(w2i q" + to_string(it - bound_.begin() + 1) + ")";
            }
            break;
        case ExprKind::Index: {
            const auto& base = c_.proofs.expressions.at(e.arguments.at(0).value);
            const auto& index = c_.proofs.expressions.at(e.arguments.at(1).value);
            if (base.kind != ExprKind::Local || !args_.at(base.index - 1).span ||
                index.kind != ExprKind::Variable) {
                break;
            }
            const auto& span = args_.at(base.index - 1);
            if (!bounded(index.variable, 0) || !bounded(index.variable, base.index)) {
                const auto& name = c_.proofs.variables.at(index.variable.value).name;
                throw Failure(e.span, "ARM64 span index needs a guard proving 0 <= " + name +
                                          " and " + name + " < " + span.name + ".count");
            }
            auto element = "(EL (Num " + child(1) + ") a" + to_string(base.index) + ")";
            return span.signed_value ? "(w2i " + element + ")" : "(&(w2n " + element + "))";
        }
        case ExprKind::Local: {
            const auto& a = args_.at(e.index - 1);
            const auto arg = "a" + to_string(e.index);
            if (a.boolean) {
                return arg;
            }
            if (a.span) {
                break;
            }
            return a.signed_value ? "(w2i " + arg + ")" : "(&(w2n " + arg + "))";
        }
        case ExprKind::Count: {
            const auto& base = c_.proofs.expressions.at(e.arguments.at(0).value);
            if (base.kind == ExprKind::Local && args_.at(base.index - 1).span) {
                return "(&(LENGTH a" + to_string(base.index) + "))";
            }
            break;
        }
        case ExprKind::Unary:
            if (e.op == TokenKind::Bang) {
                return "(~" + child(0) + ")";
            }
            if (e.op == TokenKind::Minus &&
                (type.kind == proof::TypeKind::MathInt ||
                 c_.proofs.expressions.at(e.arguments.at(0).value).kind == ExprKind::Integer)) {
                return "(-" + child(0) + ")";
            }
            break;
        case ExprKind::Binary: {
            static const std::map<TokenKind, std::string> operators{
                {TokenKind::EqualEqual, "="}, {TokenKind::BangEqual, "<>"},
                {TokenKind::Less, "<"},       {TokenKind::LessEqual, "<="},
                {TokenKind::Greater, ">"},    {TokenKind::GreaterEqual, ">="},
                {TokenKind::AndAnd, "/\\"},   {TokenKind::OrOr, "\\/"},
                {TokenKind::Implies, "==>"}};
            if (auto found = operators.find(e.op); found != operators.end()) {
                auto lhs = child(0);
                auto saved = bounds_.size();
                if (!bound_.empty() && (e.op == TokenKind::AndAnd || e.op == TokenKind::OrOr ||
                                        e.op == TokenKind::Implies)) {
                    guard(e.arguments.at(0), e.op != TokenKind::OrOr);
                }
                auto rhs = child(1);
                bounds_.resize(saved);
                return "(" + lhs + " " + found->second + " " + rhs + ")";
            }
            if (type.kind == proof::TypeKind::MathInt &&
                (e.op == TokenKind::Plus || e.op == TokenKind::Minus || e.op == TokenKind::Star)) {
                return "(" + child(0) + " " + std::string(spelling(e.op)) + " " + child(1) + ")";
            }
            break;
        }
        case ExprKind::Cast:
            if (type.kind == proof::TypeKind::MathInt) {
                return child(0);
            }
            break;
        default:
            break;
        }
        throw Failure(e.span, "unsupported ARM64 requires operation '" +
                                  std::string(c_.sources.text(e.span).substr(0, 100)) + "'");
    }

  private:
    // A zero slot means the lower bound. Parameter slots are one-based.
    // Facts are scoped to a short-circuit RHS and keyed by binder identity.
    bool bounded(VariableId variable, uint32_t slot) const {
        return std::ranges::find(bounds_, std::pair{variable, slot}) != bounds_.end();
    }
    void guard(ExprId id, bool truth) {
        // This subtree has already passed the recursion limit in expression().
        const auto& e = c_.proofs.expressions.at(id.value);
        if (++work_ > 16384) {
            throw Failure(e.span, "ARM64 requires expression budget exhausted", "E0900");
        }
        if (e.kind == ExprKind::Unary && e.op == TokenKind::Bang) {
            guard(e.arguments.at(0), !truth);
            return;
        }
        if (e.kind != ExprKind::Binary) {
            return;
        }
        if ((truth && e.op == TokenKind::AndAnd) || (!truth && e.op == TokenKind::OrOr)) {
            guard(e.arguments.at(0), truth);
            guard(e.arguments.at(1), truth);
            return;
        }
        // Normalize comparisons (including negated and reversed forms) to < or <=.
        const bool less = e.op == TokenKind::Less || e.op == TokenKind::LessEqual;
        if (!less && e.op != TokenKind::Greater && e.op != TokenKind::GreaterEqual) {
            return;
        }
        const bool strict = (e.op == TokenKind::Less || e.op == TokenKind::Greater) == truth;
        const auto& lhs = c_.proofs.expressions.at(e.arguments.at(less == truth ? 0 : 1).value);
        const auto& rhs = c_.proofs.expressions.at(e.arguments.at(less == truth ? 1 : 0).value);
        if (lhs.kind == ExprKind::Integer && rhs.kind == ExprKind::Variable) {
            // Integer literals are nonnegative. A minus sign is a separate unary node.
            bounds_.emplace_back(rhs.variable, 0);
        }
        if (strict && lhs.kind == ExprKind::Variable && rhs.kind == ExprKind::Count) {
            const auto& base = c_.proofs.expressions.at(rhs.arguments.at(0).value);
            if (base.kind == ExprKind::Local && args_.at(base.index - 1).span) {
                bounds_.emplace_back(lhs.variable, base.index);
            }
        }
    }

    const Compilation& c_;
    const std::vector<Argument>& args_;
    std::vector<VariableId> bound_;
    std::vector<std::pair<VariableId, uint32_t>> bounds_;
    size_t work_ = 0;
};

std::string goal(const Compilation& c, const Kernel& kernel, const mir::Function& f,
                 const Function& reference, const std::vector<Argument>& args,
                 const std::string& name, const MachineCode& code, const Result& layout,
                 const Type& result_type) {
    struct Region {
        std::string pointer, size;
        bool writable;
    };
    const auto bytes = code.instructions.size() * 4;
    std::vector<Region> regions{{"s.PC", to_string(bytes), false}};
    std::vector<std::string> inputs, outputs, inouts, backings, frame;
    std::vector<std::string> pre{"ym_environment s", "EVERY (ym_word s.MEM s.PC) " + name + "_code",
                                 "w2n s.PC + " + to_string(bytes) + " <= 2 ** 64"};
    std::vector<std::string> post{"ym_steps " + name + "_code " + name + "_returns s.PC n s t",
                                  "t.PC = s.REG 30w", "ym_preserved s t"};
    if (code.frame_size || code.abi.stack_bytes) {
        pre.push_back("aligned 4 s.SP_EL0");
    }
    if (code.abi.stack_bytes) {
        auto size = to_string(code.abi.stack_bytes);
        pre.push_back("w2n s.SP_EL0 + " + size + " <= 2 ** 64");
        pre.push_back("ym_separate s.SP_EL0 " + size + " s.PC " + to_string(bytes));
        regions.push_back({"s.SP_EL0", size, false});
    }
    if (code.frame_size) {
        const auto size = name + "_frame_size";
        const auto base = "(s.SP_EL0 - n2w " + size + ")";
        pre.push_back(size + " <= w2n s.SP_EL0");
        pre.push_back("ym_separate " + base + " " + size + " s.PC " + to_string(bytes));
        regions.push_back({base, size, true});
        frame.push_back("~ym_region " + base + " " + size + " addr");
    }
    auto from_reg = [](std::string reg, unsigned width, bool boolean) {
        if (boolean) {
            return "(word_bit 0 (" + reg + "))";
        }
        if (width == 64) {
            return "(" + reg + ")";
        }
        return "(w2w (" + reg + ") : " + to_string(width) + " word)";
    };
    if (!layout.fields.empty()) {
        if (result_type.kind != TypeKind::Record ||
            result_type.fields.size() != layout.fields.size()) {
            throw Failure(f.span, "ARM64 result does not match its reference struct");
        }
        outputs.push_back("result");
        if (code.abi.indirect_result) {
            const std::string ptr = "(s.REG 8w)";
            const auto size = to_string(layout.size);
            pre.push_back("w2n " + ptr + " + " + size + " <= 2 ** 64");
            pre.push_back("w2n " + ptr + " MOD " + to_string(layout.alignment) + " = 0");
            for (const auto& region : regions) {
                pre.push_back("ym_separate " + ptr + " " + size + " " + region.pointer + " " +
                              region.size);
            }
            regions.push_back({ptr, size, true});
            frame.push_back("~ym_region " + ptr + " " + size + " addr");
        }
        for (size_t i = 0; i < layout.fields.size(); ++i) {
            const auto& field = layout.fields[i];
            const auto width = to_string((field.bits + 7) / 8);
            auto word = code.abi.indirect_result
                            ? "ym_load t.MEM (s.REG 8w) " + to_string(field.offset) + " " + width
                            : "t.REG " + to_string(field.reg) + "w";
            if (field.shift) {
                word += " >>> " + to_string(field.shift);
            }
            post.push_back(result_type.name + "_f" + to_string(i) +
                           " result = " + from_reg(word, field.bits, field.boolean));
        }
    } else if (f.result != mir::builtin(mir::Builtin::Void)) {
        outputs.push_back("result");
        post.push_back("result = " + from_reg("t.REG 0w", c.module.types.numeric(f.result).bits,
                                              f.result == mir::builtin(mir::Builtin::Bool)));
    }
    for (unsigned i = 0; i < args.size(); ++i) {
        const auto& a = args[i];
        const auto arg = "a" + to_string(i + 1), reg = input_slot(code.abi, a.slot);
        inputs.push_back(arg);
        if (!a.span && !a.indirect) {
            pre.push_back(arg + " = " + from_reg(reg, a.bits, a.boolean));
            continue;
        }
        if (a.boolean) {
            throw Failure(f.span, "ARM64 inout Bool has no memory model");
        }
        const auto pointer = "(" + reg + ")";
        const auto size = to_string(a.bits / 8);
        const auto elements = a.span ? arg : "[" + arg + "]";
        const auto length = a.span ? "(LENGTH " + arg + " * " + size + ")" : size;
        if (a.span) {
            pre.push_back("LENGTH " + arg + " < 2 ** 63");
            pre.push_back(input_slot(code.abi, a.slot + 1) + " = n2w (LENGTH " + arg + ")");
        }
        pre.push_back("w2n " + pointer + " + " + length + " <= 2 ** 64");
        pre.push_back("w2n " + pointer + " MOD " + size + " = 0");
        pre.push_back("ym_view s.MEM " + pointer + " (" + elements + " : " + to_string(a.bits) +
                      " word list)");
        const bool writes = a.writable || a.indirect;
        for (const auto& region : regions) {
            if (region.writable || writes) {
                pre.push_back("ym_separate " + pointer + " " + length + " " + region.pointer + " " +
                              region.size);
            }
        }
        regions.push_back({pointer, length, writes});
        if (writes) {
            const auto updated = arg + "_out";
            if (a.span) {
                backings.push_back(updated);
                post.push_back("LENGTH " + updated + " = LENGTH " + arg);
            } else {
                inouts.push_back(updated);
            }
            post.push_back("ym_view t.MEM " + pointer + " " +
                           (a.span ? updated : "[" + updated + "]"));
            frame.push_back("~ym_region " + pointer + " " + length + " addr");
        }
    }
    outputs.insert(outputs.end(), inouts.begin(), inouts.end());
    outputs.insert(outputs.end(), backings.begin(), backings.end());
    post.push_back(frame.empty()
                       ? "t.MEM = s.MEM"
                       : "(!addr. " + join(frame, " /\\ ") + " ==> t.MEM addr = s.MEM addr)");
    auto it = c.proofs.executables.find(kernel.declaration);
    if (it != c.proofs.executables.end()) {
        Requirements requirements(c, args);
        for (auto id : c.proofs.functions.at(it->second.value).preconditions) {
            pre.push_back(requirements.expression(id));
        }
    } else if (c.ast[c.semantics.functions.at(kernel.declaration).syntax].contracts.count) {
        throw Failure(f.span, "ARM64 kernel requires clauses are unavailable");
    }
    const auto result = outputs.empty() ? "()" : "(" + join(outputs, ", ") + ")";
    post.push_back(reference.interface_name + "_runs " + join(inputs, " ") + " " + result);
    return "Definition " + name + "_equiv_def:\n  " + name + "_equiv <=>\n    !s " +
           join(inputs, " ") + ".\n      " + join(pre, " /\\\n      ") + " ==>\n      ?n t " +
           join(outputs, " ") + ".\n        " + join(post, " /\\\n        ") + "\nEnd\n\n";
}
#endif
} // namespace
void emit_machine(const Compilation& c, const Program& p, const ProofExportOptions& options,
                  ProofExportReport& report) {
#ifndef YUGO_MACHINE_EXPORT
    (void)options;
    (void)report;
    throw Failure(c.semantics.functions.at(p.kernels.front().declaration).span,
                  "ARM64 asm proof export requires the LLVM backend");
#else
    size_t used = 0, count = 0;
    for (const auto& file : report.artifacts) {
        used += file.text.size();
    }
    std::string text =
        "open HolKernel Parse boolLib bossLib;\nopen arithmeticTheory listTheory wordsTheory "
        "integerTheory integer_wordTheory;\nopen YugoExportTheory YugoExecTheory arm8Theory "
        "arm8_stepTheory alignmentTheory;\nval _ = new_theory \"YugoArm8\";\n\n";
    for (const auto& file : portable::library_files(Backend::Hol4)) {
        if (file.path == "YugoMachine.sml") {
            text += file.content;
            text += '\n';
        }
    }
    std::set<uint32_t> encodings;
    for (const auto& kernel : p.kernels) {
        const auto& f = c.module.functions.at(kernel.machine.value);
        if (f.asm_blocks.empty()) {
            throw Failure(f.span, f.name + ": no emitted asm blocks");
        }
        for (const auto& block : f.asm_blocks) {
            validate_block(block);
        }
        const auto args = parameters(c.module, f);
        auto code = arm64_machine_code(c.module, kernel.machine, c.sources, kernel.blocks_only);
        if (!code.error.empty()) {
            throw Failure(code.location.file ? code.location : f.span, f.name + ": " + code.error);
        }
        count += code.instructions.size();
        if (count > options.instructions) {
            throw Failure(f.span, "machine instruction budget exhausted", "E0900");
        }
        for (const auto& op : code.instructions) {
            if (op.word && !op.failure) {
                encodings.insert(op.word);
            }
        }
        ProofExportSymbol symbol;
        symbol.name = identifier(f.name) + (kernel.blocks_only ? "_asm" : "_arm8");
        symbol.source_name = f.name + (kernel.blocks_only ? ":asm" : "");
        symbol.artifact = "YugoArm8Script.sml";
        symbol.span = f.span;
        symbol.interface_name = symbol.name + "_code";
        const auto slots = args.empty() ? 0 : args.back().slot + (args.back().span ? 2 : 1);
        if (code.abi.slots.size() != slots) {
            throw Failure(f.span, "unsupported ARM64 argument lowering");
        }
        auto layout = kernel.blocks_only ? Result{} : result_layout(c.module, f, code.abi);
        auto source = metadata(c, f, code, symbol.name, args, layout);
        if (kernel.reference) {
            const auto& ref = p.functions.at(kernel.reference.value);
            symbol.interface_name = symbol.name + "_equiv";
            symbol.dependencies.push_back(ref.name);
            source +=
                goal(c, kernel, f, ref, args, symbol.name, code, layout, p.type(ref.body.result));
        }
        symbol.digest = sha256_hex(source);
        report.symbols.push_back(std::move(symbol));
        text += source;
    }
    // Trindemossen 2 interchanged CLZ/CLS. Check the installed decoder
    // against fixed words, including when a proof does not import step lemmas.
    if (std::ranges::any_of(encodings,
                            [](uint32_t word) { return (word & 0x7ffff800u) == 0x5ac01000u; })) {
        const auto& library = portable::library_files(Backend::Hol4);
        auto guard = std::ranges::find_if(
            library, [](const auto& file) { return file.path == "YugoArm8Counts.sml"; });
        if (guard == library.end()) {
            throw Failure({}, "missing ARM64 CLZ/CLS model check");
        }
        text += guard->content;
    }
    text += "val _ = export_theory();\n";
    // Keep the expensive decoder out of article logging. This optional theory
    // is rebuilt in the clean replay directory whenever the proof uses it.
    std::string steps =
        "open HolKernel Parse boolLib bossLib arm8Theory arm8_stepTheory;\n"
        "val _ = new_theory \"YugoArm8Steps\";\n"
        "fun ym_step hex =\n"
        "  case arm8_stepLib.arm8_step_hex hex of\n"
        "    [] => raise Fail (\"no ARM64 step theorem for \" ^ hex)\n"
        "  | ths => save_thm (\"ym_step_\" ^ hex, LIST_CONJ (map DISCH_ALL ths));\n";
    for (auto word : encodings) {
        steps += "val _ = ym_step \"" + hex_word(word).substr(2, 8) + "\";\n";
    }
    steps += "val _ = export_theory();\n";
    if (used + text.size() + steps.size() > options.bytes) {
        throw Failure({}, "ARM64 machine export byte budget exhausted", "E0900");
    }
    report.artifacts.push_back({"YugoArm8Script.sml", std::move(text)});
    report.artifacts.push_back({"YugoArm8StepsScript.sml", std::move(steps)});
#endif
}
} // namespace yugo::proof::exec
