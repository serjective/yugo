#include "asm_dialect.h"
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
    {mnemonic, AsmEffect::effect, AsmMemory::memory, flags, requirement},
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
bool listed(std::string_view word, std::initializer_list<std::string_view> words) {
    return std::find(words.begin(), words.end(), word) != words.end();
}
bool condition(std::string_view word) {
    return listed(word, {"eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc", "hi", "ls",
                         "ge", "lt", "gt", "le", "al", "nv"});
}
bool arrangement(std::string_view view) {
    return listed(view, {"8b", "16b", "4h", "8h", "2s", "4s", "1d", "2d", "1q"});
}
bool scalar_view(std::string_view view) {
    return view.size() == 1 && std::string_view("bhsdq").find(view[0]) != std::string_view::npos;
}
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
        return condition(suffix) ? "" : "'" + std::string(suffix) + "' is not a branch condition";
    }
    bool operand_word(std::string_view word) const override {
        return condition(word) ||
               listed(word, {"lsl", "lsr", "asr", "ror", "msl", "uxtb", "uxth", "uxtw", "uxtx",
                             "sxtb", "sxth", "sxtw", "sxtx", "sp", "wsp", "xzr", "wzr"});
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
        bool scalar = scalar_view(view);
        if (!scalar && !arrangement(view)) {
            return AsmProblem{
                view.empty()
                    ? "vector register '" + name + "' needs a view such as `.16b`, `.4s` or `.d`"
                    : "'." + view + "' is not a view of a vector register",
                "scalar views are .b .h .s .d .q; vector arrangements are .8b .16b .4h .8h .2s "
                ".4s .1d .2d .1q"};
        }
        // `r.d` alone is the scalar register dN; with a lane, or in a list, it is vN.d.
        if (scalar && use.lane.empty() && !use.listed) {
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
}
const AsmDialect* asm_dialect(Architecture architecture) {
    static const Arm64Dialect arm64;
    switch (architecture) {
    case Architecture::Arm64:
        return &arm64;
    case Architecture::X86_64:
    case Architecture::RiscV64:
        return nullptr;
    }
    return nullptr;
}
std::string asm_dialect_architectures() {
    std::string names;
    for (auto architecture : {Architecture::Arm64, Architecture::X86_64, Architecture::RiscV64}) {
        if (asm_dialect(architecture)) {
            names +=
                (names.empty() ? "" : ", ") + std::string(architecture_info(architecture).name);
        }
    }
    return names;
}
}
