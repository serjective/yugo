#include "asm_dialect.h"
#include "yugo/cfg/arm64_asm.h"
#include <algorithm>
#include <iterator>

// The arm64 dialect of structured asm blocks: include/yugo/arm64_instructions.def, the
// register classes `x` and `v`, and the views of each.
namespace yugo::detail {
namespace {
constexpr std::optional<CpuFeature> Base{};
constexpr CpuFeature Crc = CpuFeature::Crc, Aes = CpuFeature::Aes, Sha2 = CpuFeature::Sha2,
                     Dotprod = CpuFeature::Dotprod, I8mm = CpuFeature::I8mm, Rdm = CpuFeature::Rdm;
constexpr AsmInstruction table[] = {
#define YUGO_ARM64_INSTRUCTION(mnemonic, effect, memory, flags, requirement)                       \
    {#mnemonic,                                                                                    \
     static_cast<uint16_t>(cfg::Arm64Opcode::mnemonic##_),                                         \
     AsmEffect::effect,                                                                            \
     AsmMemory::memory,                                                                            \
     flags,                                                                                        \
     requirement},
#include "yugo/arm64_instructions.def"
#undef YUGO_ARM64_INSTRUCTION
};
constexpr bool sorted() {
    for (size_t i = 1; i < std::size(table); ++i) {
        if (!(table[i - 1].mnemonic < table[i].mnemonic)) {
            return false;
        }
    }
    return true;
}
static_assert(sorted(), "keep arm64_instructions.def sorted by mnemonic, without repeats");
using cfg::Arm64Condition;
using cfg::Arm64View;
using cfg::Arm64Word;
struct Named {
    std::string_view name;
    uint8_t code;
};
template <size_t N> std::optional<uint8_t> code_of(const Named (&names)[N], std::string_view name) {
    for (const auto& entry : names) {
        if (entry.name == name) {
            return entry.code;
        }
    }
    return std::nullopt;
}
constexpr uint8_t code(Arm64Condition c) {
    return static_cast<uint8_t>(c);
}
constexpr uint8_t code(Arm64Word w) {
    return static_cast<uint8_t>(w);
}
constexpr uint8_t code(Arm64View v) {
    return static_cast<uint8_t>(v);
}
// `cs`/`hs` and `cc`/`lo` are two spellings of one condition.
constexpr Named conditions[] = {{"eq", code(Arm64Condition::EQ)}, {"ne", code(Arm64Condition::NE)},
                                {"cs", code(Arm64Condition::HS)}, {"hs", code(Arm64Condition::HS)},
                                {"cc", code(Arm64Condition::LO)}, {"lo", code(Arm64Condition::LO)},
                                {"mi", code(Arm64Condition::MI)}, {"pl", code(Arm64Condition::PL)},
                                {"vs", code(Arm64Condition::VS)}, {"vc", code(Arm64Condition::VC)},
                                {"hi", code(Arm64Condition::HI)}, {"ls", code(Arm64Condition::LS)},
                                {"ge", code(Arm64Condition::GE)}, {"lt", code(Arm64Condition::LT)},
                                {"gt", code(Arm64Condition::GT)}, {"le", code(Arm64Condition::LE)},
                                {"al", code(Arm64Condition::AL)}, {"nv", code(Arm64Condition::NV)}};
constexpr Named words[] = {{"lsl", code(Arm64Word::LSL)},   {"lsr", code(Arm64Word::LSR)},
                           {"asr", code(Arm64Word::ASR)},   {"ror", code(Arm64Word::ROR)},
                           {"msl", code(Arm64Word::MSL)},   {"uxtb", code(Arm64Word::UXTB)},
                           {"uxth", code(Arm64Word::UXTH)}, {"uxtw", code(Arm64Word::UXTW)},
                           {"uxtx", code(Arm64Word::UXTX)}, {"sxtb", code(Arm64Word::SXTB)},
                           {"sxth", code(Arm64Word::SXTH)}, {"sxtw", code(Arm64Word::SXTW)},
                           {"sxtx", code(Arm64Word::SXTX)}, {"sp", code(Arm64Word::SP)},
                           {"wsp", code(Arm64Word::WSP)},   {"xzr", code(Arm64Word::XZR)},
                           {"wzr", code(Arm64Word::WZR)}};
constexpr Named arrangements[] = {
    {"8b", code(Arm64View::V8B)}, {"16b", code(Arm64View::V16B)}, {"4h", code(Arm64View::V4H)},
    {"8h", code(Arm64View::V8H)}, {"2s", code(Arm64View::V2S)},   {"4s", code(Arm64View::V4S)},
    {"1d", code(Arm64View::V1D)}, {"2d", code(Arm64View::V2D)},   {"1q", code(Arm64View::V1Q)}};
constexpr Named scalars[] = {{"b", code(Arm64View::B)},
                             {"h", code(Arm64View::H)},
                             {"s", code(Arm64View::S)},
                             {"d", code(Arm64View::D)},
                             {"q", code(Arm64View::Q)}};
constexpr Named elements[] = {{"b", code(Arm64View::EB)},
                              {"h", code(Arm64View::EH)},
                              {"s", code(Arm64View::ES)},
                              {"d", code(Arm64View::ED)}};
class Arm64Dialect final : public AsmDialect {
  public:
    Architecture architecture() const override {
        return Architecture::Arm64;
    }
    const AsmInstruction* instruction(std::string_view mnemonic) const override {
        auto found = std::lower_bound(
            std::begin(table), std::end(table), mnemonic,
            [](const AsmInstruction& row, std::string_view name) { return row.mnemonic < name; });
        return found != std::end(table) && found->mnemonic == mnemonic ? found : nullptr;
    }
    std::vector<std::string_view> mnemonics() const override {
        std::vector<std::string_view> names;
        names.reserve(std::size(table));
        for (const auto& row : table) {
            names.push_back(row.mnemonic);
        }
        return names;
    }
    std::string_view coverage() const override {
        return "arm64 asm blocks cover the user-space integer, floating-point and NEON "
               "instructions";
    }
    std::string suffix_problem(std::string_view mnemonic, std::string_view suffix) const override {
        if (mnemonic != "b") {
            return "only `b` takes a condition after a dot, as in `b.ne`";
        }
        return code_of(conditions, suffix)
                   ? ""
                   : "'" + std::string(suffix) + "' is not a branch condition";
    }
    uint8_t condition_code(std::string_view suffix) const override {
        return code_of(conditions, suffix).value_or(cfg::asm_no_condition);
    }
    std::optional<uint8_t> operand_word(std::string_view word) const override {
        if (auto found = code_of(words, word)) {
            return found;
        }
        if (auto found = code_of(conditions, word)) {
            return static_cast<uint8_t>(code(Arm64Word::Condition) + *found);
        }
        return std::nullopt;
    }
    AsmRegisterClass register_class(std::string_view word) const override {
        return word == "x"   ? AsmRegisterClass::General
               : word == "v" ? AsmRegisterClass::Vector
                             : AsmRegisterClass::None;
    }
    std::string_view class_word(AsmRegisterClass kind) const override {
        return kind == AsmRegisterClass::General ? "x" : "v";
    }
    std::string_view class_help() const override {
        return "`x` (general) or `v` (vector)";
    }
    // 'x' or 'w' for a general register; 'h', 's' or 'd' for a float; 0 for a vector, whose
    // uses must write their view.
    char natural_view(const AsmValueShape& shape) const override {
        if (shape.kind == AsmRegisterClass::General) {
            return shape.wide ? 'x' : 'w';
        }
        return shape.float_precision == 11   ? 'h'
               : shape.float_precision == 24 ? 's'
               : shape.float_precision       ? 'd'
                                             : 0;
    }
    std::optional<AsmProblem> register_text(const AsmRegisterUse& use,
                                            AsmRegisterText& text) const override {
        auto number = use.pin ? std::to_string(*use.pin) : std::string();
        auto name = std::string(use.name);
        if (use.kind == AsmRegisterClass::General) {
            char chosen = use.view.empty() ? use.natural : use.view.size() == 1 ? use.view[0] : 0;
            if ((chosen != 'x' && chosen != 'w') || !use.lane.empty()) {
                return AsmProblem{"general register '" + name + "' has the views `.x` and `.w`",
                                  {}};
            }
            text.view = code(chosen == 'x' ? Arm64View::X : Arm64View::W);
            if (use.pin) {
                text.before = std::string(1, chosen) + number;
            } else {
                text.placeholder = true;
                text.modifier = chosen;
            }
            return std::nullopt;
        }
        auto view =
            use.view.empty() && use.natural ? std::string(1, use.natural) : std::string(use.view);
        auto scalar = code_of(scalars, view);
        auto arrangement = code_of(arrangements, view);
        if (!scalar && !arrangement) {
            return AsmProblem{
                view.empty()
                    ? "vector register '" + name + "' needs a view such as `.16b`, `.4s` or `.d`"
                    : "'." + view + "' is not a view of a vector register",
                "scalar views are .b .h .s .d .q; vector arrangements are .8b .16b .4h .8h .2s "
                ".4s .1d .2d .1q"};
        }
        // `r.d` alone is the scalar register dN; with a lane, or in a list, it is vN.d.
        if (scalar && use.lane.empty() && !use.listed) {
            text.view = *scalar;
            if (use.pin) {
                text.before = view + number;
            } else {
                text.placeholder = true;
                text.modifier = view[0];
            }
            return std::nullopt;
        }
        if (use.pin) {
            text.before = "v" + number;
        } else {
            text.placeholder = true;
            text.modifier = 'v';
        }
        // `v.q` has no element form: the assembler will say so.
        text.view =
            arrangement ? *arrangement : code_of(elements, view).value_or(code(Arm64View::Q));
        text.after = "." + view + std::string(use.lane);
        return std::nullopt;
    }
    unsigned consecutive_list_modulus() const override {
        return 32;
    }
    std::string immediate(std::string_view digits) const override {
        return "#" + std::string(digits);
    }
};
} // namespace
const AsmDialect* x86_dialect(Architecture);
const AsmDialect* asm_dialect(Architecture architecture) {
    static const Arm64Dialect arm64;
    switch (architecture) {
    case Architecture::Arm64:
        return &arm64;
    case Architecture::X86:
    case Architecture::X86_64:
        return x86_dialect(architecture);
    case Architecture::Wasm32:
    case Architecture::RiscV64:
        return nullptr;
    }
    return nullptr;
}
std::string asm_dialect_architectures() {
    std::string names;
    for (auto architecture :
         {Architecture::Arm64, Architecture::X86_64, Architecture::X86, Architecture::RiscV64}) {
        if (asm_dialect(architecture)) {
            names +=
                (names.empty() ? "" : ", ") + std::string(architecture_info(architecture).name);
        }
    }
    return names;
}
} // namespace yugo::detail
