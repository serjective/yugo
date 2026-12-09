#ifndef YUGO_COLLECT_ASM_DIALECT_H
#define YUGO_COLLECT_ASM_DIALECT_H
#include "yugo/target.h"
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// Everything a structured asm block needs to know about one architecture. The block
// expander (assembly_block.cpp) owns registers, scopes, labels, regions and fragments and is
// the same for every target; a dialect answers what an instruction reads and writes, which
// words are register classes, operand words and conditions, and how a register view is
// spelled. Supporting an architecture means writing one dialect and its instruction table.
// LLVM's assembler remains the authority on operand forms and encodings.
namespace yugo::detail {
// What an instruction does to its top-level operands, in order.
enum class AsmEffect : uint8_t {
    Def,        // writes operand 0, reads the rest
    DefUse,     // reads and writes operand 0, reads the rest
    DefPair,    // writes operands 0 and 1, reads the rest
    Use,        // reads every operand
    Branch,     // reads every operand; the last one is a label
    Address,    // writes operand 0; operand 1 is a label
    Unsupported // known, but only the template form asm("...") may use it
};
enum class AsmMemory : uint8_t { None, Load, Store };
struct AsmInstruction {
    std::string_view mnemonic;
    uint16_t opcode = 0; // The opcode a cfg::AsmStep carries: the row's position in the table.
    AsmEffect effect = AsmEffect::DefUse;
    AsmMemory memory = AsmMemory::None;
    bool sets_flags = false;
    std::optional<CpuFeature> feature;
};
// The value a typed register holds, as far as choosing its natural view needs.
struct AsmValueShape {
    AsmRegisterClass kind = AsmRegisterClass::None;
    bool wide = false;           // a 64-bit integer or a pointer
    uint8_t float_precision = 0; // significand bits of a float (11, 24, 53), else 0
};
// One use of a register in an operand.
struct AsmRegisterUse {
    std::string_view name;
    AsmRegisterClass kind = AsmRegisterClass::None;
    // The dialect's own code for the view a bare use prints (from natural_view), or 0.
    char natural = 0;
    std::string_view view;      // written after the dot, or empty
    std::string_view lane;      // "[1]" when a lane index was written, or empty
    bool listed = false;        // inside a register list
    std::optional<uint8_t> pin; // the machine register number of a pinned register
};
// How that use prints: `before`, then the operand placeholder with `modifier` unless the
// register is pinned (its name is then part of `before`), then `after`.
struct AsmRegisterText {
    std::string before, after;
    bool placeholder = false;
    char modifier = 0;
    uint8_t view = 0; // The architecture's view code, for the typed step.
};
struct AsmProblem {
    std::string message, note;
};
class AsmDialect {
  public:
    virtual ~AsmDialect() = default;
    virtual Architecture architecture() const = 0;
    virtual const AsmInstruction* instruction(std::string_view mnemonic) const = 0;
    // Every mnemonic, for spelling suggestions.
    virtual std::vector<std::string_view> mnemonics() const = 0;
    // One sentence on what the table covers, for the unknown-instruction note.
    virtual std::string_view coverage() const = 0;
    // Empty when `mnemonic.suffix` is a valid spelling (a condition, as in `b.ne`).
    virtual std::string suffix_problem(std::string_view mnemonic,
                                       std::string_view suffix) const = 0;
    // The step's condition code for a suffix that suffix_problem accepts.
    virtual uint8_t condition_code(std::string_view suffix) const = 0;
    // A bare operand word that is printed as written and names no declared register:
    // conditions, shift and extension operators, fixed registers. Returns its word code.
    virtual std::optional<uint8_t> operand_word(std::string_view word) const = 0;
    // The class a declaration's word names (`x`, `v`), or None.
    virtual AsmRegisterClass register_class(std::string_view word) const = 0;
    virtual std::string_view class_word(AsmRegisterClass kind) const = 0;
    // The classes as a phrase: "`x` (general) or `v` (vector)".
    virtual std::string_view class_help() const = 0;
    virtual char natural_view(const AsmValueShape& shape) const = 0;
    virtual std::optional<AsmProblem> register_text(const AsmRegisterUse& use,
                                                    AsmRegisterText& text) const = 0;
    // A list of several registers names consecutive machine registers, counted modulo this
    // many; 0 when lists carry no such rule.
    virtual unsigned consecutive_list_modulus() const = 0;
    virtual std::string immediate(std::string_view digits) const = 0;
};
// Null for an architecture without asm blocks.
const AsmDialect* asm_dialect(Architecture architecture);
// The architectures that have a dialect, for diagnostics: "arm64".
std::string asm_dialect_architectures();
}
#endif
