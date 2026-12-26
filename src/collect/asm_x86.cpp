#include "asm_dialect.h"
#include "yugo/cfg/x86_asm.h"
#include <unordered_map>

namespace yugo::detail {
namespace {
class X86Dialect final : public AsmDialect {
    Architecture arch_;
    using Table = std::unordered_map<std::string_view, AsmInstruction>;
    static Table instructions() {
        Table table;
        table.reserve(std::size(cfg::x86_instructions));
        uint16_t opcode = 0;
        for (auto& op : cfg::x86_instructions) {
            AsmEffect effect = op.form == cfg::X86Form::Jump ? AsmEffect::Branch
                               : !op.writes_destination()    ? AsmEffect::Use
                               : op.reads_destination()      ? AsmEffect::DefUse
                                                             : AsmEffect::Def;
            table.emplace(op.name, AsmInstruction{op.name, opcode++, effect, AsmMemory::None,
                                                  op.flags(), op.feature});
        }
        return table;
    }

  public:
    explicit X86Dialect(Architecture arch) : arch_(arch) {}
    Architecture architecture() const override {
        return arch_;
    }
    const AsmInstruction* instruction(std::string_view name) const override {
        static const Table table = instructions();
        auto it = table.find(name);
        return it == table.end() ? nullptr : &it->second;
    }
    std::vector<std::string_view> mnemonics() const override {
        std::vector<std::string_view> names;
        for (auto& op : cfg::x86_instructions) {
            names.push_back(op.name);
        }
        return names;
    }
    std::string_view coverage() const override {
        return "x86 blocks cover integer, packed integer and packed single-precision instructions";
    }
    std::string suffix_problem(std::string_view, std::string_view) const override {
        return "x86 instructions take no suffix";
    }
    uint8_t condition_code(std::string_view) const override {
        return cfg::asm_no_condition;
    }
    std::optional<uint8_t> operand_word(std::string_view) const override {
        return {};
    }
    AsmRegisterClass register_class(std::string_view name) const override {
        return name == "r" ? AsmRegisterClass::General
               : name == "xmm" || (name == "ymm" && arch_ == Architecture::X86_64)
                   ? AsmRegisterClass::Vector
                   : AsmRegisterClass::None;
    }
    std::string_view class_word(AsmRegisterClass kind) const override {
        return kind == AsmRegisterClass::General ? "r" : "xmm";
    }
    std::string_view class_help() const override {
        return arch_ == Architecture::X86 ? "`r` or `xmm`" : "`r`, `xmm` or `ymm`";
    }
    char natural_view(const AsmValueShape& shape) const override {
        return shape.kind == AsmRegisterClass::Vector        ? 'x'
               : shape.wide && arch_ == Architecture::X86_64 ? 'q'
                                                             : 'd';
    }
    std::optional<AsmProblem> register_text(const AsmRegisterUse& use,
                                            AsmRegisterText& out) const override {
        char view = use.view.empty() ? use.natural : use.view.front();
        bool vec = use.kind == AsmRegisterClass::Vector;
        if (use.listed || !use.lane.empty() || use.view.size() > 1 || !cfg::x86_width(view) ||
            (vec ? view != use.natural && !(use.natural == 'y' && view == 'x')
                 : cfg::x86_vector(view)) ||
            (arch_ == Architecture::X86 && view == 'q')) {
            return AsmProblem{"invalid x86 register view",
                              vec ? "use the declared SIMD width or .x for the low half of a YMM"
                                  : "use .b, .w, .d or, on x86-64, .q"};
        }
        out.view = view;
        if (!use.pin) {
            out.placeholder = true;
            out.modifier = view;
        } else if (vec) {
            out.before = (view == 'y' ? "ymm" : "xmm") + std::to_string(*use.pin);
        } else {
            auto i = *use.pin;
            auto base = asm_register_name({AsmRegisterClass::General, i}, Architecture::X86_64);
            if (i >= 8) {
                out.before = base + (view == 'q' ? "" : std::string(1, view));
            } else if (view == 'b') {
                static constexpr std::string_view bytes[] = {"al",  "cl",  "dl",  "bl",
                                                             "spl", "bpl", "sil", "dil"};
                if (arch_ == Architecture::X86 && i >= 4) {
                    return AsmProblem{"this IA-32 register has no byte view", {}};
                }
                out.before = bytes[i];
            } else {
                out.before = view == 'q' ? base : (view == 'd' ? "e" : "") + base.substr(1);
            }
        }
        return {};
    }
    unsigned consecutive_list_modulus() const override {
        return 0;
    }
    std::string immediate(std::string_view digits) const override {
        return std::string(digits);
    }
};
} // namespace
const AsmDialect* x86_dialect(Architecture arch) {
    static const X86Dialect ia32{Architecture::X86}, x64{Architecture::X86_64};
    return arch == Architecture::X86 ? &ia32 : &x64;
}
} // namespace yugo::detail
