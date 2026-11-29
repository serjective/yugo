#include "statement.h"
#include <map>
#include <optional>
#include <set>

namespace yugo::proof::lean {
namespace {
class StatementPrinter {
  public:
    explicit StatementPrinter(const Compilation& c) : c_(c), p_(c.proofs) {}

    std::string lemma(FunctionId id, std::string_view goal) {
        const auto& f = p_.functions.at(id.value);
        for (auto parameter : f.parameters) {
            taken_.insert(p_.variables[parameter.value].name);
        }
        std::vector<std::string> hypotheses, conclusions;
        for (auto e : f.preconditions) {
            hypotheses.push_back(expression(e));
        }
        for (auto e : f.postconditions) {
            conclusions.push_back(expression(e));
        }
        std::vector<std::string> equations;
        for (size_t i = 0; i < specs_.size(); ++i) {
            equations.push_back(equation(specs_[i]));
        }
        std::string out = "def " + std::string(goal) + " : Prop :=";
        if (!specs_.empty()) {
            out += "\n  ∀";
            for (auto spec : specs_) {
                out += " (" + spec_names_.at(spec) + " : " + signature(spec) + ")";
            }
            out += ",";
            for (const auto& eq : equations) {
                out += "\n  " + eq + " →";
            }
        }
        if (!f.parameters.empty()) {
            out += "\n  ∀";
            for (auto parameter : f.parameters) {
                const auto& v = p_.variables[parameter.value];
                out += " (" + identifier(v.name) + " : " + type(v.type) + ")";
            }
            out += ",";
            for (auto parameter : f.parameters) {
                const auto& v = p_.variables[parameter.value];
                if (auto valid = validity(identifier(v.name), v.type); !valid.empty()) {
                    out += "\n  " + valid + " →";
                }
            }
        }
        for (const auto& hypothesis : hypotheses) {
            out += "\n  " + hypothesis + " →";
        }
        if (conclusions.empty()) {
            return out + "\n  True\n";
        }
        out += "\n  ";
        for (size_t i = 0; i < conclusions.size(); ++i) {
            out += (i ? " ∧\n  " : "") + conclusions[i];
        }
        return out + "\n";
    }

  private:
    const Compilation& c_;
    const Program& p_;
    std::vector<uint32_t> specs_;
    std::map<uint32_t, std::string> spec_names_;
    std::set<std::string> taken_;
    unsigned depth_ = 0;

    struct Depth {
        unsigned& value;
        explicit Depth(unsigned& depth) : value(depth) {
            if (++value > 256) {
                throw std::length_error("Lean statement nesting exceeds 256");
            }
        }
        ~Depth() {
            --value;
        }
    };

    struct Machine {
        unsigned bits = 0;
        bool is_signed = false;
    };
    std::optional<Machine> machine(TypeId t) const {
        const auto& type = p_.types.at(t.value);
        if (type.kind != TypeKind::Native || !type.native ||
            !c_.semantics.types.integer(type.native)) {
            return std::nullopt;
        }
        auto scalar = c_.semantics.types.numeric(type.native);
        if (scalar.bits == 0 || scalar.bits > 64) {
            throw Unsupported("this integer width has no Lean rendering");
        }
        return Machine{scalar.bits, scalar.is_signed};
    }

    std::string type(TypeId t) const {
        const auto& logical = p_.types.at(t.value);
        if (logical.kind == TypeKind::MathInt) {
            return "Int";
        }
        if (auto m = machine(t)) {
            return "(BitVec " + std::to_string(m->bits) + ")";
        }
        if (logical.kind == TypeKind::Bool) {
            return "Prop";
        }
        throw Unsupported("this logical type has no Lean rendering yet (MathInt, Bool and "
                          "machine integers are supported)");
    }

    // Machine integers are BitVec values, always in range: no hypothesis is needed.
    std::string validity(const std::string&, TypeId) const {
        return {};
    }

    static std::string value(const std::string& text, Machine m) {
        return m.is_signed ? "(" + text + ").toInt" : "((" + text + ").toNat : Int)";
    }

    std::string spec_name(uint32_t f) {
        if (auto found = spec_names_.find(f); found != spec_names_.end()) {
            return found->second;
        }
        const auto& name = p_.functions[f].name;
        auto dot = name.rfind('.');
        auto base = name.substr(dot == std::string::npos ? 0 : dot + 1);
        auto chosen = base;
        for (unsigned i = 2; taken_.contains(chosen); ++i) {
            chosen = base + "_" + std::to_string(i);
        }
        taken_.insert(chosen);
        spec_names_[f] = identifier(chosen);
        specs_.push_back(f);
        return spec_names_[f];
    }

    std::string signature(uint32_t f) const {
        const auto& spec = p_.functions[f];
        std::string out = "(";
        for (auto parameter : spec.parameters) {
            out += type(p_.variables[parameter.value].type) + " → ";
        }
        return out + type(spec.result) + ")";
    }

    std::string equation(uint32_t f) {
        const auto& spec = p_.functions[f];
        std::string binders, valid, call = spec_names_.at(f);
        for (auto parameter : spec.parameters) {
            const auto& v = p_.variables[parameter.value];
            binders += " (" + identifier(v.name) + " : " + type(v.type) + ")";
            call += " " + identifier(v.name);
            if (auto range = validity(identifier(v.name), v.type); !range.empty()) {
                valid += range + " → ";
            }
        }
        auto value = block({spec.body}, 0);
        return "(∀" + binders + ", " + valid + call + " = " + value + ")";
    }

    std::string block(std::vector<StmtId> list, size_t i) {
        Depth depth(depth_);
        if (i >= list.size()) {
            throw Unsupported("a specification path ends without returning");
        }
        const auto& s = p_.statements.at(list[i].value);
        std::vector<StmtId> rest(list.begin() + static_cast<std::ptrdiff_t>(i) + 1, list.end());
        switch (s.kind) {
        case StmtKind::Block: {
            std::vector<StmtId> flat = s.children;
            flat.insert(flat.end(), rest.begin(), rest.end());
            return block(flat, 0);
        }
        case StmtKind::Let:
            return "(let " + identifier(p_.variables[s.variable.value].name) +
                   " := " + expression(s.expression) + "; " + block(list, i + 1) + ")";
        case StmtKind::Return:
            if (!s.expression) {
                throw Unsupported("a specification must return a value");
            }
            return expression(s.expression);
        case StmtKind::Assert:
            return block(list, i + 1);
        case StmtKind::If: {
            std::vector<StmtId> then_list{s.children.at(0)};
            then_list.insert(then_list.end(), rest.begin(), rest.end());
            std::vector<StmtId> else_list;
            if (s.children.size() > 1) {
                else_list.push_back(s.children[1]);
            }
            else_list.insert(else_list.end(), rest.begin(), rest.end());
            return "(if " + expression(s.expression) + " then " + block(then_list, 0) + " else " +
                   block(else_list, 0) + ")";
        }
        default:
            throw Unsupported("this specification statement has no Lean rendering yet");
        }
    }

    std::string expression(ExprId id) {
        Depth depth(depth_);
        const auto& e = p_.expressions.at(id.value);
        auto arg = [&](size_t i) { return expression(e.arguments.at(i)); };
        switch (e.kind) {
        case ExprKind::Integer:
            if (auto m = machine(e.type)) {
                return "(BitVec.ofInt " + std::to_string(m->bits) + " " + e.literal + ")";
            }
            return "(" + e.literal + " : Int)";
        case ExprKind::Boolean:
            return e.literal == "true" ? "True" : "False";
        case ExprKind::Variable:
            return identifier(p_.variables.at(e.variable.value).name);
        case ExprKind::Conditional:
            // A Prop condition may have no decidability instance: decide it classically.
            return "(@ite _ " + arg(0) + " (Classical.propDecidable _) " + arg(1) + " " + arg(2) +
                   ")";
        case ExprKind::Unary:
            if (e.op == TokenKind::Bang) {
                return "(¬ " + arg(0) + ")";
            }
            if (e.op == TokenKind::Minus) {
                return "(-" + arg(0) + ")";
            }
            if (e.op == TokenKind::Tilde && machine(e.type)) {
                return "(~~~" + arg(0) + ")";
            }
            if (e.op == TokenKind::Plus) {
                return arg(0);
            }
            break;
        case ExprKind::Cast: {
            // Integer conversions keep the value; their range is a solver obligation.
            const auto source = p_.expressions.at(e.arguments[0].value).type;
            auto from = machine(source), to = machine(e.type);
            const bool from_math = p_.types.at(source.value).kind == TypeKind::MathInt;
            const bool to_math = p_.types.at(e.type.value).kind == TypeKind::MathInt;
            if ((from || from_math) && (to || to_math)) {
                auto text = from ? value(arg(0), *from) : arg(0);
                return to ? "(BitVec.ofInt " + std::to_string(to->bits) + " " + text + ")" : text;
            }
            break;
        }
        case ExprKind::Binary: {
            const auto operand = p_.expressions.at(e.arguments[0].value).type;
            const bool boolean = p_.types.at(operand.value).kind == TypeKind::Bool;
            // Machine operations are BitVec operations. Checked arithmetic agrees with them
            // because its definedness (no overflow, nonzero divisor) is a solver obligation.
            const auto m = machine(operand);
            auto infix = [&](std::string_view symbol) {
                return "(" + arg(0) + " " + std::string(symbol) + " " + arg(1) + ")";
            };
            if (m) {
                const auto count = machine(p_.expressions.at(e.arguments[1].value).type);
                auto amount = [&] {
                    return count && count->is_signed ? "(" + arg(1) + ").toInt.toNat"
                                                     : "(" + arg(1) + ").toNat";
                };
                switch (e.op) {
                case TokenKind::Slash:
                    return m->is_signed ? "(BitVec.sdiv " + arg(0) + " " + arg(1) + ")"
                                        : infix("/");
                case TokenKind::Percent:
                    return m->is_signed ? "(BitVec.srem " + arg(0) + " " + arg(1) + ")"
                                        : infix("%");
                case TokenKind::Less:
                case TokenKind::LessEqual:
                case TokenKind::Greater:
                case TokenKind::GreaterEqual: {
                    static const std::map<TokenKind, std::string> order{
                        {TokenKind::Less, "<"},
                        {TokenKind::LessEqual, "≤"},
                        {TokenKind::Greater, ">"},
                        {TokenKind::GreaterEqual, "≥"}};
                    return "(" + value(arg(0), *m) + " " + order.at(e.op) + " " +
                           value(arg(1), *m) + ")";
                }
                case TokenKind::Amp:
                    return infix("&&&");
                case TokenKind::Pipe:
                    return infix("|||");
                case TokenKind::Caret:
                    return infix("^^^");
                case TokenKind::ShiftLeft:
                    return "(" + arg(0) + " <<< " + amount() + ")";
                case TokenKind::ShiftRight:
                    return m->is_signed ? "(BitVec.sshiftRight " + arg(0) + " " + amount() + ")"
                                        : "(" + arg(0) + " >>> " + amount() + ")";
                default:
                    break;
                }
            }
            switch (e.op) {
            case TokenKind::Plus:
                return infix("+");
            case TokenKind::Minus:
                return infix("-");
            case TokenKind::Star:
                return infix("*");
            case TokenKind::Slash:
                return "(Int.tdiv " + arg(0) + " " + arg(1) + ")";
            case TokenKind::Percent:
                return "(Int.tmod " + arg(0) + " " + arg(1) + ")";
            case TokenKind::Less:
                return infix("<");
            case TokenKind::LessEqual:
                return infix("≤");
            case TokenKind::Greater:
                return infix(">");
            case TokenKind::GreaterEqual:
                return infix("≥");
            case TokenKind::EqualEqual:
                return infix(boolean ? "↔" : "=");
            case TokenKind::BangEqual:
                return boolean ? "(¬ " + infix("↔") + ")" : infix("≠");
            case TokenKind::AndAnd:
                return infix("∧");
            case TokenKind::OrOr:
                return infix("∨");
            case TokenKind::Implies:
                return infix("→");
            default:
                throw Unsupported("bitwise and shift operators apply to machine integers");
            }
        }
        case ExprKind::Call: {
            const auto& callee = p_.functions.at(e.function.value);
            if (callee.mode != Mode::Specification) {
                break;
            }
            if (!e.type_arguments.empty()) {
                throw Unsupported("Lean-proved lemmas cannot use generic specifications yet");
            }
            std::string out = "(" + spec_name(e.function.value);
            for (size_t i = 0; i < e.arguments.size(); ++i) {
                out += " " + arg(i);
            }
            return out + ")";
        }
        case ExprKind::Forall:
        case ExprKind::Exists: {
            const auto& v = p_.variables.at(e.variable.value);
            auto name = identifier(v.name);
            auto valid = validity(name, v.type);
            auto body = arg(0);
            if (e.kind == ExprKind::Forall) {
                return "(∀ (" + name + " : " + type(v.type) + "), " +
                       (valid.empty() ? "" : valid + " → ") + body + ")";
            }
            return "(∃ (" + name + " : " + type(v.type) + "), " +
                   (valid.empty() ? "" : valid + " ∧ ") + body + ")";
        }
        default:
            break;
        }
        throw Unsupported("this logical expression has no Lean rendering yet");
    }
};
}

std::string lemma_goal(const Compilation& compilation, FunctionId lemma, std::string_view goal) {
    return StatementPrinter(compilation).lemma(lemma, goal);
}
}
