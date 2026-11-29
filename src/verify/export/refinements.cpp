#include "refinements.h"
#include "program.h"
#include "yugo/models.h"
#include "yugo/sha256.h"
#include "yugo/support.h"
#include <cctype>
#include <functional>
#include <regex>
#include <set>

// Model-expression translation is trusted; generated proof goals must be independently
// replayed and pinned against the exported evaluator.
namespace yugo::proof {
namespace {
class NoTranslation : public std::runtime_error {
  public:
    using std::runtime_error::runtime_error;
};
struct Context {
    std::map<uint32_t, std::string> locals, before;
    std::string result;
};
struct Interface {
    std::string name;
    std::vector<std::string> callees;
};
using Interfaces = std::map<std::string, Interface>;
class Generator {
  public:
    Generator(Compilation& c, unsigned budget) : claim_ms(budget), c_(c) {}
    struct Claim {
        RefinementReport report;
        std::string theorem, goal;
    };
    std::vector<Claim> claims;
    std::set<std::string> roots;
    std::string models, proofs;
    unsigned claim_ms;

    void refinement(const std::string& name, const Interfaces& interfaces) {
        if (!c_.models || !c_.models->refinement_names.contains(name)) {
            throw NoTranslation("unknown DSL refinement '" + name + "'");
        }
        const auto& refinement =
            c_.models->refinements.at(c_.models->refinement_names.at(name).value);
        for (const auto& binding : refinement.bindings) {
            this->binding(name, refinement, binding, interfaces);
        }
    }
    void collect_roots(const std::string& name) {
        if (!c_.models || !c_.models->refinement_names.contains(name)) {
            throw NoTranslation("unknown DSL refinement '" + name + "'");
        }
        const auto& refinement =
            c_.models->refinements.at(c_.models->refinement_names.at(name).value);
        for (const auto& binding : refinement.bindings) {
            const auto& executable = c_.proofs.functions.at(binding.executable.value);
            roots.insert(c_.semantics.functions.at(executable.executable.value).qualified_name);
        }
    }

  private:
    Compilation& c_;
    std::map<uint32_t, std::string> records_, functions_;
    std::set<uint32_t> active_;
    std::set<std::string> names_;
    size_t terms_ = 0;

    std::string model_name(const std::string& source) {
        auto encoded = exec::identifier(source).substr(2);
        auto name =
            encoded.size() > 120 ? "ym_" + sha256_hex(source).substr(0, 24) : "ym_" + encoded;
        auto unique = name;
        for (unsigned i = 1; !names_.insert(unique).second; ++i) {
            unique = name + "_" + std::to_string(i);
        }
        return unique;
    }

    std::string identity(sem::TypeId id) const {
        const auto& t = c_.semantics.types[id];
        switch (t.kind) {
        case sem::TypeKind::Void:
            return "Void";
        case sem::TypeKind::Bool:
            return "Bool";
        case sem::TypeKind::Integer: {
            auto n = c_.semantics.types.numeric(id);
            return std::string(n.is_signed ? "i" : "u") + std::to_string(n.bits);
        }
        case sem::TypeKind::Tuple: {
            std::string text = "tuple(";
            for (const auto& field : c_.semantics.types.record(id).fields) {
                text += identity(field.type) + ";";
            }
            return text + ")";
        }
        default:
            return t.name;
        }
    }
    std::string native_name(sem::TypeId id) const {
        const auto text = identity(id);
        auto name = exec::identifier(text);
        return name.size() > 120 ? "y_type_" + sha256_hex(text).substr(0, 24) : name;
    }
    bool record_like(sem::TypeId id) const {
        const auto kind = c_.semantics.types[id].kind;
        return kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple;
    }
    std::string native(sem::TypeId id) const {
        switch (c_.semantics.types[id].kind) {
        case sem::TypeKind::Bool:
            return "bool";
        case sem::TypeKind::Integer:
            return "(" + std::to_string(c_.semantics.types.numeric(id).bits) + " word)";
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple:
        case sem::TypeKind::Enum:
            return native_name(id);
        default:
            throw NoTranslation("model refinements support Bool, machine integers, records and "
                                "enums of executable state");
        }
    }
    bool native_integer(TypeId id) const {
        const auto& t = c_.proofs.types.at(id.value);
        return t.kind == TypeKind::Native &&
               c_.semantics.types[t.native].kind == sem::TypeKind::Integer;
    }
    bool native_signed(TypeId id) const {
        return native_integer(id) &&
               c_.semantics.types.numeric(c_.proofs.types.at(id.value).native).is_signed;
    }
    std::string type(TypeId id) {
        const auto& t = c_.proofs.types.at(id.value);
        switch (t.kind) {
        case TypeKind::Void:
            return "unit";
        case TypeKind::Bool:
            return "bool";
        case TypeKind::MathInt:
            return "int";
        case TypeKind::Native:
            return native(t.native);
        case TypeKind::Record:
            return record(t.aggregate);
        default:
            throw NoTranslation("logical sequences and abstract types have no HOL4 refinement "
                                "translation yet");
        }
    }
    std::string record(uint32_t aggregate) {
        if (auto found = records_.find(aggregate); found != records_.end()) {
            return found->second;
        }
        const auto& r = c_.proofs.records.at(aggregate);
        auto name = model_name(r.name);
        std::string fields, pattern = name + "_mk";
        for (size_t i = 0; i < r.fields.size(); ++i) {
            fields += " " + type(r.fields[i].type);
            pattern += " x" + std::to_string(i);
        }
        models += "val _ = Datatype `" + name + " = " + name + "_mk" + fields + "`;\n";
        for (size_t i = 0; i < r.fields.size(); ++i) {
            const auto field = field_name(aggregate, i, name);
            models += "val " + field + "_def = Define `" + field + " (" + pattern + ") = x" +
                      std::to_string(i) + "`;\n";
        }
        records_[aggregate] = name;
        return name;
    }
    std::string field_name(uint32_t aggregate, size_t index, const std::string& record) const {
        return record + "_field_" +
               exec::identifier(c_.proofs.records.at(aggregate).fields.at(index).name).substr(2);
    }
    std::string math(const std::string& value, TypeId id) const {
        const auto& t = c_.proofs.types.at(id.value);
        if (t.kind == TypeKind::MathInt) {
            return value;
        }
        if (native_integer(id)) {
            return native_signed(id) ? "(w2i " + value + ")" : "(&w2n " + value + " : int)";
        }
        throw NoTranslation("noninteger logical conversion");
    }
    std::string number(const std::string& value, TypeId id) const {
        const auto& t = c_.proofs.types.at(id.value);
        if (t.kind == TypeKind::MathInt) {
            return "(" + value + " : int)";
        }
        if (native_integer(id)) {
            return "(n2w " + value + " : " + native(t.native) + ")";
        }
        throw NoTranslation("noninteger logical literal");
    }
    std::string expression(ExprId id, const Context& context, unsigned depth = 0) {
        if (++terms_ > 200000 || depth > 256) {
            throw std::length_error("model HOL4 translation exceeds expression budget");
        }
        const auto& e = c_.proofs.expressions.at(id.value);
        auto argument = [&](size_t i) { return expression(e.arguments.at(i), context, depth + 1); };
        auto argument_type = [&](size_t i) {
            return c_.proofs.expressions.at(e.arguments.at(i).value).type;
        };
        switch (e.kind) {
        case ExprKind::Integer:
            return number(e.literal, e.type);
        case ExprKind::Boolean:
            return e.literal == "true" ? "T" : "F";
        case ExprKind::Variable:
            return "v" + std::to_string(e.variable.value);
        case ExprKind::Local:
            return context.locals.at(e.index);
        case ExprKind::Result:
            if (context.result.empty()) {
                throw NoTranslation("result outside a model result projection");
            }
            return context.result;
        case ExprKind::Old: {
            auto entry = context;
            entry.locals = context.before;
            return expression(e.arguments.at(0), entry, depth + 1);
        }
        case ExprKind::Field: {
            const auto& base = c_.proofs.types.at(argument_type(0).value);
            if (base.kind == TypeKind::Record) {
                return "(" + field_name(base.aggregate, e.index, record(base.aggregate)) + " " +
                       argument(0) + ")";
            }
            if (base.kind == TypeKind::Native && record_like(base.native)) {
                const auto& field = c_.semantics.types.record(base.native).fields.at(e.index);
                return "(" + native_name(base.native) + "_field_" +
                       exec::identifier(field.name).substr(2) + " " + argument(0) + ")";
            }
            throw NoTranslation("model field of a non-record value");
        }
        case ExprKind::Construct: {
            const auto& t = c_.proofs.types.at(e.type.value);
            std::string text =
                "(" + (t.kind == TypeKind::Record ? record(t.aggregate) : native_name(t.native)) +
                "_mk";
            for (size_t i = 0; i < e.arguments.size(); ++i) {
                text += " " + argument(i);
            }
            return text + ")";
        }
        case ExprKind::Variant: {
            const auto& t = c_.proofs.types.at(e.type.value);
            std::string text = "(" + native_name(t.native) + "_c" + std::to_string(e.index);
            for (size_t i = 0; i < e.arguments.size(); ++i) {
                text += " " + argument(i);
            }
            return text + ")";
        }
        case ExprKind::IsVariant:
        case ExprKind::Payload: {
            const auto& base = c_.proofs.types.at(argument_type(0).value);
            const auto& enumeration = c_.semantics.types.enumeration(base.native);
            const auto payload_type = enumeration.variants.at(e.index).payload;
            const auto& payload = c_.semantics.types.record(payload_type).fields;
            std::string pattern = native_name(base.native) + "_c" + std::to_string(e.index);
            std::string value = "(" + native_name(payload_type) + "_mk";
            for (size_t i = 0; i < payload.size(); ++i) {
                pattern += " x" + std::to_string(i);
                value += " x" + std::to_string(i);
            }
            value += ")";
            const bool others = enumeration.variants.size() > 1;
            if (e.kind == ExprKind::IsVariant) {
                return "(case " + argument(0) + " of " + pattern + " => T" +
                       (others ? " | _ => F)" : ")");
            }
            return "(case " + argument(0) + " of " + pattern + " => " + value +
                   (others ? " | _ => ARB)" : ")");
        }
        case ExprKind::Cast: {
            const auto source = argument_type(0);
            if (native_integer(source) && native_integer(e.type) && !native_signed(source)) {
                return "(w2w " + argument(0) + " : " +
                       native(c_.proofs.types.at(e.type.value).native) + ")";
            }
            auto value = math(argument(0), source);
            if (c_.proofs.types.at(e.type.value).kind == TypeKind::MathInt) {
                return value;
            }
            return "(i2w " + value + " : " + native(c_.proofs.types.at(e.type.value).native) + ")";
        }
        case ExprKind::Conditional:
            return "(if " + argument(0) + " then " + argument(1) + " else " + argument(2) + ")";
        case ExprKind::Unary:
            if (e.op == TokenKind::Bang || e.op == TokenKind::Tilde) {
                return "(~" + argument(0) + ")";
            }
            if (e.op == TokenKind::Minus) {
                return "(-" + argument(0) + ")";
            }
            return argument(0);
        case ExprKind::Binary: {
            auto a = argument(0), b = argument(1);
            const auto value_type = argument_type(0);
            const bool mathematical =
                c_.proofs.types.at(value_type.value).kind == TypeKind::MathInt;
            using enum TokenKind;
            switch (e.op) {
            case EqualEqual:
                return "(" + a + " = " + b + ")";
            case BangEqual:
                return "(" + a + " <> " + b + ")";
            case AndAnd:
                return "(" + a + " /\\ " + b + ")";
            case OrOr:
                return "(" + a + " \\/ " + b + ")";
            case Implies:
                return "(" + a + " ==> " + b + ")";
            case Less:
            case LessEqual:
            case Greater:
            case GreaterEqual: {
                const char* relation = e.op == Less        ? " < "
                                       : e.op == LessEqual ? " <= "
                                       : e.op == Greater   ? " > "
                                                           : " >= ";
                return "(" + math(a, value_type) + relation + math(b, value_type) + ")";
            }
            case Plus:
            case WrapAdd:
                return "(" + a + " + " + b + ")";
            case Minus:
            case WrapSub:
                return "(" + a + " - " + b + ")";
            case Star:
            case WrapMul:
                return "(" + a + " * " + b + ")";
            case Slash:
            case Percent:
                if (mathematical || native_signed(value_type)) {
                    auto value = "(" + math(a, value_type) + (e.op == Slash ? " quot " : " rem ") +
                                 math(b, value_type) + ")";
                    return mathematical
                               ? value
                               : "(i2w " + value + " : " +
                                     native(c_.proofs.types.at(value_type.value).native) + ")";
                }
                return "(" + std::string(e.op == Slash ? "word_div " : "word_mod ") + a + " " + b +
                       ")";
            case Amp:
                return "(word_and " + a + " " + b + ")";
            case Pipe:
                return "(word_or " + a + " " + b + ")";
            case Caret:
                return "(word_xor " + a + " " + b + ")";
            case ShiftLeft:
                return "(" + a + " << w2n " + b + ")";
            case ShiftRight:
                return "(" + a + (native_signed(value_type) ? " >> " : " >>> ") + "w2n " + b + ")";
            default:
                throw NoTranslation("model binary operation has no HOL4 translation");
            }
        }
        case ExprKind::Call: {
            std::string text = "(" + function(e.function);
            for (size_t i = 0; i < e.arguments.size(); ++i) {
                text += " " + argument(i);
            }
            return text + ")";
        }
        default:
            throw NoTranslation("model expression has no HOL4 refinement translation yet");
        }
    }
    std::string statement(StmtId id, const Context& context, std::string rest, unsigned depth = 0) {
        if (depth > 256) {
            throw std::length_error("logical statement translation exceeds 256 levels");
        }
        const auto& s = c_.proofs.statements.at(id.value);
        switch (s.kind) {
        case StmtKind::Return:
            return expression(s.expression, context);
        case StmtKind::Block:
            for (auto i = s.children.rbegin(); i != s.children.rend(); ++i) {
                rest = statement(*i, context, std::move(rest), depth + 1);
            }
            return rest;
        case StmtKind::If: {
            auto yes = statement(s.children.at(0), context, rest, depth + 1);
            auto no =
                s.children.size() > 1 ? statement(s.children[1], context, rest, depth + 1) : rest;
            return "(if " + expression(s.expression, context) + " then " + yes + " else " + no +
                   ")";
        }
        case StmtKind::Let:
            return "(let v" + std::to_string(s.variable.value) + " = " +
                   expression(s.expression, context) + " in " + rest + ")";
        default:
            throw NoTranslation("logical loops or proof statements have no HOL4 refinement "
                                "translation yet");
        }
    }
    std::string function(FunctionId id) {
        if (auto found = functions_.find(id.value); found != functions_.end()) {
            return found->second;
        }
        const auto& f = c_.proofs.functions.at(id.value);
        if (f.mode != Mode::Specification || !f.generics.empty() ||
            !active_.insert(id.value).second) {
            throw NoTranslation("generic, recursive or proof functions have no HOL4 model "
                                "translation yet");
        }
        auto name = model_name(f.name);
        std::string signature;
        for (auto variable : f.parameters) {
            signature += " (v" + std::to_string(variable.value) + " : " +
                         type(c_.proofs.variables.at(variable.value).type) + ")";
        }
        auto result = type(f.result);
        auto body = statement(f.body, Context{}, "ARB");
        models += "val " + name + "_def = Define `" + name + signature + " : " + result + " =\n  " +
                  body + "`;\n";
        functions_[id.value] = name;
        active_.erase(id.value);
        return name;
    }
    void binding(const std::string& name, const Refinement& refinement, const ModelBinding& binding,
                 const Interfaces& interfaces) {
        const auto& executable = c_.proofs.functions.at(binding.executable.value);
        const auto& native = c_.semantics.functions.at(executable.executable.value);
        const auto& op = c_.models->operations.at(binding.operation.value);
        const auto& model = c_.models->models.at(op.model.value);
        const auto& exported = interfaces.at(native.qualified_name);
        const auto& interface = exported.name;
        std::string callees;
        for (const auto& callee : exported.callees) {
            callees += (callees.empty() ? "" : ", ") + callee + "_runs_eq";
        }
        // The exported completion predicate returns the result, then each inout value.
        size_t outputs = native.result != sem::builtin(mir::Builtin::Void) ? 1 : 0;
        for (const auto& parameter : native.parameters) {
            outputs += parameter.convention == mir::Convention::Inout;
        }
        auto output = [&](size_t index) {
            std::string value = "final";
            for (size_t i = 0; i < index; ++i) {
                value = "(SND " + value + ")";
            }
            return index + 1 < outputs ? "(FST " + value + ")" : value;
        };
        Context context;
        size_t written = 0;
        if (native.result != sem::builtin(mir::Builtin::Void)) {
            context.result = output(written++);
        }
        std::string binders, arguments;
        for (uint32_t i = 0; i < native.parameters.size(); ++i) {
            const auto& parameter = native.parameters[i];
            auto local = "p" + std::to_string(i);
            binders += " (" + local + " : " + this->native(parameter.type) + ")";
            arguments += " " + local;
            context.before[i + 1] = local;
            context.locals[i + 1] =
                parameter.convention == mir::Convention::Inout ? output(written++) : local;
        }
        auto entry = context;
        entry.locals = context.before;
        std::string pre = interface + "_valid" + arguments;
        for (auto clause : executable.preconditions) {
            pre += " /\\ " + expression(clause, entry);
        }
        auto state = [&](const Context& environment) {
            std::string value = "(" + type(model.state) + "_mk";
            for (auto field : binding.after) {
                value += " " + expression(field, environment);
            }
            return value + ")";
        };
        std::string post = "(" + function(op.relation) + " " + state(entry) + " " + state(context);
        for (auto input : binding.arguments) {
            post += " " + expression(input, entry);
        }
        if (binding.result) {
            post += " " + expression(binding.result, context);
        }
        post += ")";
        for (auto clause : binding.handwritten_postconditions) {
            post += " /\\ " + expression(clause, context);
        }
        if (model.invariant_syntax) {
            post += " /\\ " + function(model.invariant) + " " + state(context);
        }
        const auto base = model_name(name + "." + std::string(c_.atoms.get(native.name)));
        const auto goal = base + "_goal", theorem = base + "_refines";
        // Total correctness: only a completed evaluation can satisfy the goal.
        models += "val " + goal + "_def = Define `" + goal + " <=> !" + binders + ". " + pre +
                  " ==> ?final. " + interface + "_runs" + arguments + " final /\\ " + post + "`;\n";
        proofs += "val _ = yugo_claim " + std::to_string(claim_ms) + " \"" + theorem + "\" ``" +
                  goal + "``\n" + "  (rw [" + goal + "_def] >> yugo_refinement_tac [" + interface +
                  "_runs_eq] [" + callees + "] [" + definitions() + "]);\n";
        Claim claim;
        claim.report.name = name;
        claim.report.executable = executable.name;
        claim.report.model = model.name;
        claim.report.operation = op.name;
        claim.report.goal = "Models." + goal;
        claim.report.certificate.kind = "direct-refinement";
        claim.report.certificate.backend = "hol4";
        claim.theorem = "Refinements:" + theorem;
        claim.goal = "Models:" + goal;
        claims.push_back(claim);
        if (refinement.trace == binding.executable) {
            trace(claim, base, interface, state, op, native);
        }
    }
    std::string definitions() const {
        std::string out;
        for (const auto& [id, name] : functions_) {
            out += (out.empty() ? "" : ", ") + name + "_def";
        }
        for (const auto& [id, name] : records_) {
            const auto& r = c_.proofs.records.at(id);
            for (size_t i = 0; i < r.fields.size(); ++i) {
                out += (out.empty() ? "" : ", ") + field_name(id, i, name) + "_def";
            }
        }
        return out;
    }
    template <typename State>
    void trace(const Claim& single, const std::string& base, const std::string& interface,
               State state, const ModelOperation& op, const sem::Function& native) {
        if (native.parameters.size() != 2 ||
            native.parameters[0].convention != mir::Convention::Inout ||
            native.parameters[1].convention == mir::Convention::Inout ||
            native.result != sem::builtin(mir::Builtin::Void)) {
            throw NoTranslation("finite traces need one inout state and one event input");
        }
        const auto runs = base + "_trace_runs", steps = base + "_trace_steps",
                   project = base + "_trace_project", goal = base + "_trace_goal",
                   theorem = base + "_trace_refines";
        const auto state_type = native_name(native.parameters[0].type);
        const auto event_type = this->native(native.parameters[1].type);
        Context projection;
        projection.locals[1] = "p0";
        models += "val " + project + "_def = Define `" + project + " (p0 : " + state_type +
                  ") = " + state(projection) + "`;\n";
        models += "val " + runs + "_def = Define `(" + runs + " (c : " + state_type +
                  ") ([] : " + event_type + " list) final <=> final = c) /\\ (" + runs +
                  " c (i :: rest) final <=> ?next. " + interface + "_runs c i next /\\ " + runs +
                  " next rest final)`;\n";
        models += "val " + steps + "_def = Define `(" + steps + " before ([] : " + event_type +
                  " list) after <=> before = after) /\\ (" + steps +
                  " before (i :: rest) after <=> ?next. " + function(op.relation) +
                  " before next i /\\ " + steps + " next rest after)`;\n";
        models += "val " + goal + "_def = Define `" + goal + " <=> !(c : " + state_type +
                  ") program. ?final. " + runs + " c program final /\\ " + steps + " (" + project +
                  " c) program (" + project + " final)`;\n";
        const auto step = single.theorem.substr(single.theorem.find(':') + 1);
        // The single-step theorem is fetched when the trace is proved: if it was not proved,
        // the trace fails too.
        proofs += "val _ = yugo_claim " + std::to_string(claim_ms) + " \"" + theorem + "\" ``" +
                  goal + "``\n  (fn g => yugo_trace_tac " + goal + "_def " + runs + "_def " +
                  steps + "_def " + project + "_def " +
                  single.goal.substr(single.goal.find(':') + 1) +
                  "_def (DB.fetch \"Refinements\" \"" + step + "\") g);\n";
        Claim claim = single;
        claim.report.goal = "Models." + goal;
        claim.report.certificate.kind = "finite-trace";
        claim.theorem = "Refinements:" + theorem;
        claim.goal = "Models:" + goal;
        claims.push_back(claim);
    }
};
constexpr size_t theorem_file_bytes = 4 * 1024 * 1024, theorem_file_count = 64;
struct TheoremFile {
    std::filesystem::path path;
    std::string theory, text, error;
    std::vector<std::string> theorems;
};
// The text outside comments; string literals are kept, so `"(*"` does not open a comment.
std::string sml_code(const std::string& text) {
    std::string out;
    size_t depth = 0;
    for (size_t i = 0; i < text.size(); ++i) {
        if (depth == 0 && text[i] == '"') {
            size_t j = i + 1;
            while (j < text.size() && text[j] != '"') {
                j += text[j] == '\\' ? 2 : 1;
            }
            out.append(text, i, std::min(j + 1, text.size()) - i);
            i = j;
        } else if (text.compare(i, 2, "(*") == 0) {
            ++depth;
            ++i;
        } else if (depth && text.compare(i, 2, "*)") == 0) {
            --depth;
            ++i;
        } else if (depth == 0) {
            out += text[i];
        }
    }
    return out;
}
bool sml_identifier(const std::string& name) {
    return !name.empty() && std::isalpha(static_cast<unsigned char>(name[0])) &&
           name.find_first_not_of(
               "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'") ==
               std::string::npos;
}
std::vector<std::string> declared_theorems(const std::string& code) {
    static const std::regex stored(R"((?:store_thm|save_thm)\s*\(\s*"([A-Za-z][A-Za-z0-9_']*)\")"),
        syntax(R"((?:^|\n)[ \t]*Theorem[ \t]+([A-Za-z][A-Za-z0-9_']*))");
    std::vector<std::string> names;
    for (const auto* pattern : {&stored, &syntax}) {
        for (std::sregex_iterator i(code.begin(), code.end(), *pattern), e; i != e; ++i) {
            auto name = (*i)[1].str();
            if (std::find(names.begin(), names.end(), name) == names.end()) {
                names.push_back(name);
            }
        }
    }
    return names;
}
std::set<std::string> referenced_theories(const std::string& code) {
    static const std::regex reference(R"(\b([A-Za-z][A-Za-z0-9_']*)Theory\b)");
    std::set<std::string> theories;
    for (std::sregex_iterator i(code.begin(), code.end(), reference), e; i != e; ++i) {
        theories.insert((*i)[1].str());
    }
    return theories;
}
bool reserved_theory(const std::string& theory) {
    return theory == "Models" || theory == "Refinements" || theory == "Translation" ||
           theory.starts_with("Yugo");
}
std::string stage_theorem_file(const std::filesystem::path& path, std::vector<TheoremFile>& staged,
                               size_t& index) {
    auto load = [&](const std::filesystem::path& file) -> std::string {
        auto filename = file.filename().string();
        if (!filename.ends_with("Script.sml")) {
            return "HOL4 theorem files must be named THEORYScript.sml: " + file.string();
        }
        auto theory = filename.substr(0, filename.size() - 10);
        if (!sml_identifier(theory) || reserved_theory(theory)) {
            return "HOL4 theorem file has an invalid or reserved theory name: " + file.string();
        }
        for (size_t i = 0; i < staged.size(); ++i) {
            if (staged[i].theory == theory) {
                std::error_code error;
                if (!std::filesystem::equivalent(staged[i].path, file, error)) {
                    return "two HOL4 theorem files define theory " + theory;
                }
                index = i;
                return {};
            }
        }
        if (staged.size() >= theorem_file_count) {
            return "HOL4 theorem files and their siblings exceed 64 files";
        }
        std::string error;
        auto text = read_file(file, error, theorem_file_bytes);
        if (!text) {
            return "cannot read the HOL4 theorem file: " + error;
        }
        index = staged.size();
        staged.push_back({file, theory, *text, {}, declared_theorems(sml_code(*text))});
        return {};
    };
    const auto first = staged.size();
    if (auto error = load(path); !error.empty()) {
        return error;
    }
    const auto selected = index;
    for (size_t i = first; i < staged.size(); ++i) {
        for (const auto& theory : referenced_theories(sml_code(staged[i].text))) {
            auto sibling = path.parent_path() / (theory + "Script.sml");
            if (!reserved_theory(theory) && std::filesystem::is_regular_file(sibling)) {
                if (auto error = load(sibling); !error.empty()) {
                    return error;
                }
            }
        }
    }
    index = selected;
    return {};
}
}

void hol4_translate_and_check(Compilation& c, VerificationReport& report,
                              const VerificationOptions& options) {
    const auto& lean = options.lean;
    if (lean.translate.empty() && lean.refine.empty()) {
        if (!lean.theorems.empty() || !lean.agreements.empty()) {
            report.translation_error = "theorem files need --verify-translate or --verify-refine";
        }
        return;
    }
    std::map<std::string, std::string> agreements;
    for (const auto& entry : lean.agreements) {
        auto separator = entry.find('=');
        if (separator == std::string::npos || separator == 0 || separator + 1 == entry.size() ||
            entry.find(':', separator) == std::string::npos ||
            !agreements.emplace(entry.substr(0, separator), entry.substr(separator + 1)).second) {
            report.translation_error =
                "model agreements require distinct THEOREM=MODULE:GOAL entries";
            return;
        }
    }
    if (!agreements.empty() && lean.theorems.empty()) {
        report.translation_error = "model agreements require theorem files";
        return;
    }
    const unsigned claim_ms =
        options.limits.proof_theorem_ms ? options.limits.proof_theorem_ms : 60000;
    Generator generator(c, claim_ms);
    try {
        for (const auto& name : lean.refine) {
            generator.collect_roots(name);
        }
    } catch (const NoTranslation& error) {
        report.translation_error = error.what();
        return;
    }
    ProofExportOptions settings;
    settings.backend = Backend::Hol4;
    std::set<std::string> roots = generator.roots;
    roots.insert(lean.translate.begin(), lean.translate.end());
    settings.roots.assign(roots.begin(), roots.end());
    auto exported = export_proof(c, settings);
    if (!exported.ok()) {
        report.translation_error = exported.error;
        return;
    }
    std::map<std::string, const ProofExportSymbol*> by_name;
    for (const auto& symbol : exported.symbols) {
        by_name.emplace(symbol.name, &symbol);
    }
    Interfaces interfaces;
    for (const auto& symbol : exported.symbols) {
        Interface entry{symbol.interface_name, {}};
        std::set<std::string> seen{symbol.name};
        std::vector<const ProofExportSymbol*> pending{&symbol};
        while (!pending.empty()) {
            const auto* next = pending.back();
            pending.pop_back();
            for (const auto& dependency : next->dependencies) {
                auto found = by_name.find(dependency);
                if (found != by_name.end() && seen.insert(dependency).second) {
                    entry.callees.push_back(found->second->interface_name);
                    pending.push_back(found->second);
                }
            }
        }
        interfaces.emplace(symbol.source_name, std::move(entry));
        if (!lean.translate.empty()) {
            report.translated.push_back(symbol.source_name);
        }
    }
    try {
        for (const auto& name : lean.refine) {
            generator.refinement(name, interfaces);
        }
    } catch (const NoTranslation& error) {
        report.translation_error = error.what();
        return;
    } catch (const std::length_error& error) {
        report.translation_error = error.what();
        return;
    }
    std::vector<TheoremFile> staged;
    std::vector<LeanTheoremReport> theorems;
    std::vector<ProofClaim> theorem_claims;
    std::set<std::string> claimed_agreements, claimed_theories;
    for (const auto& file : lean.theorems) {
        LeanTheoremReport entry;
        entry.file = file.string();
        entry.certificate.kind = "hol4-theorem";
        entry.certificate.backend = "hol4";
        const auto first = staged.size();
        size_t index = 0;
        auto error = stage_theorem_file(file, staged, index);
        if (error.empty() && staged[index].theorems.empty()) {
            error = "the file declares no theorem";
        }
        if (!error.empty()) {
            entry.certificate.status = CertificateStatus::Failed;
            entry.certificate.reason = error;
            theorems.push_back(entry);
            staged.resize(first);
            continue;
        }
        const auto& theory = staged[index];
        if (!claimed_theories.insert(theory.theory).second) {
            continue;
        }
        for (const auto& name : theory.theorems) {
            auto theorem = entry;
            theorem.name = theory.theory + "." + name;
            if (auto agreement = agreements.find(theorem.name); agreement != agreements.end()) {
                theorem.goal = agreement->second;
                theorem.certificate.kind = "model-agreement";
                claimed_agreements.insert(theorem.name);
            }
            theorems.push_back(theorem);
            theorem_claims.push_back({theory.theory + ":" + name, theorem.goal, {}});
        }
    }
    for (const auto& [name, goal] : agreements) {
        if (!claimed_agreements.contains(name)) {
            LeanTheoremReport missing;
            missing.name = name;
            missing.goal = goal;
            missing.certificate.kind = "model-agreement";
            missing.certificate.backend = "hol4";
            missing.certificate.status = CertificateStatus::Failed;
            missing.certificate.reason =
                "requested agreement theorem was not declared in the selected files";
            theorems.push_back(missing);
        }
    }
    TempDirectory root;
    const auto project = root.path() / "refinements";
    const auto output = root.path() / "build";
    std::filesystem::create_directories(project);
    auto write = [&](const std::filesystem::path& path, const std::string& text) {
        std::string error;
        if (!write_file(path, text, error)) {
            throw std::runtime_error(error);
        }
    };
    std::map<std::string, std::string> files{
        {"Holmakefile", "INCLUDES = ../build/hol4/generated\n"}};
    if (!lean.refine.empty()) {
        files["ModelsScript.sml"] =
            "open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory wordsTheory "
            "integer_wordTheory YugoExecTheory YugoTypesTheory YugoExportTheory;\nval _ = "
            "new_theory \"Models\";\n" +
            generator.models + "val _ = export_theory();\n";
        files["RefinementsScript.sml"] =
            "open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory wordsTheory "
            "integer_wordTheory YugoExecTheory YugoExecLibTheory YugoTypesTheory "
            "YugoExportTheory ModelsTheory YugoExecTactics;\nval _ = new_theory "
            "\"Refinements\";\n" +
            generator.proofs + "val _ = export_theory();\n";
    }
    // Without other claims, a trivial theorem over the export still builds and replays it.
    const bool translation_only = generator.claims.empty() && theorem_claims.empty();
    if (translation_only) {
        files["TranslationScript.sml"] =
            "open HolKernel Parse boolLib bossLib YugoExportTheory;\nval _ = new_theory "
            "\"Translation\";\nval yugo_translated = store_thm (\"yugo_translated\", ``T``, "
            "simp []);\nval _ = export_theory();\n";
    }
    for (const auto& theory : staged) {
        files[theory.theory + "Script.sml"] = theory.text;
    }
    for (const auto& [name, text] : files) {
        write(project / name, text);
    }
    if (!lean.emit_directory.empty()) {
        const auto emitted = lean.emit_directory;
        std::filesystem::create_directories(emitted / "refinements");
        for (const auto& artifact : exported.artifacts) {
            std::filesystem::create_directories(
                (emitted / "build/hol4/generated" / artifact.path).parent_path());
            write(emitted / "build/hol4/generated" / artifact.path, artifact.text);
        }
        write(emitted / "build/hol4/generated/Holmakefile", "\n");
        for (const auto& [name, text] : files) {
            write(emitted / "refinements" / name, text);
        }
    }
    ProofProjectOptions check;
    check.root = root.path();
    check.output_directory = output;
    check.roots = settings.roots;
    check.tools = options;
    const uint64_t build_ms =
        uint64_t(options.limits.lean_module_ms) + uint64_t(claim_ms) * generator.claims.size();
    check.tools.limits.lean_module_ms = static_cast<unsigned>(
        std::min<uint64_t>(std::max<uint64_t>(options.limits.lean_module_ms, build_ms),
                           options.limits.lean_invocation_ms));
    ProofProject hol4;
    hol4.backend = Backend::Hol4;
    hol4.directory = project;
    for (const auto& claim : generator.claims) {
        hol4.claims.push_back({claim.theorem, claim.goal, {}});
    }
    hol4.claims.insert(hol4.claims.end(), theorem_claims.begin(), theorem_claims.end());
    if (translation_only) {
        hol4.claims.push_back({"Translation:yugo_translated", "", {}});
    }
    check.projects.push_back(std::move(hol4));
    auto checked = check_proof_projects(c, check);
    const ProofProjectResult* result = checked.projects.empty() ? nullptr : &checked.projects[0];
    auto outcome = [&](size_t i, Certificate& certificate, std::string& digest) {
        if (result && i < result->claims.size()) {
            certificate.status = result->claims[i].certificate.status;
            certificate.reason = result->claims[i].certificate.reason;
            certificate.axioms = result->claims[i].certificate.axioms;
            digest = result->claims[i].digest;
        } else {
            certificate.status = CertificateStatus::ToolError;
            certificate.reason =
                result && !result->error.empty() ? result->error : "HOL4 project check failed";
        }
    };
    size_t index = 0;
    for (const auto& generated : generator.claims) {
        auto claim = generated.report;
        outcome(index++, claim.certificate, claim.digest);
        report.refinements.push_back(std::move(claim));
    }
    for (auto& theorem : theorems) {
        if (theorem.certificate.status == CertificateStatus::NotRequested) {
            outcome(index++, theorem.certificate, theorem.digest);
        }
        report.theorems.push_back(std::move(theorem));
    }
    if (translation_only) {
        Certificate certificate;
        std::string digest;
        outcome(index, certificate, digest);
        if (certificate.status != CertificateStatus::Checked) {
            report.translation_error =
                "HOL4 rejected the exported definitions: " + certificate.reason;
        }
    }
}
}
