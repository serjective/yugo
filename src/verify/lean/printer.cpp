#include "printer.h"
#include <algorithm>
#include <set>

namespace yugo::proof::lean {
namespace {
using logic::SortId;
using logic::TermId;

bool keyword(std::string_view name) {
    static const std::set<std::string_view> words{
        "abbrev",   "at",       "axiom",     "by",        "calc",    "class",     "def",
        "deriving", "do",       "else",      "end",       "example", "export",    "for",
        "from",     "fun",      "have",      "if",        "import",  "in",        "inductive",
        "instance", "let",      "macro",     "match",     "mutual",  "namespace", "noncomputable",
        "open",     "partial",  "private",   "protected", "Prop",    "return",    "section",
        "show",     "Sort",     "structure", "suffices",  "syntax",  "then",      "theorem",
        "Type",     "universe", "unsafe",    "variable",  "where",   "with",      "True",
        "False",    "Int",      "Nat",       "BitVec"};
    return words.contains(name);
}

class Renderer {
  public:
    explicit Renderer(const logic::Context& context) : c_(context) {
        for (uint32_t d = 0; d < c_.datatypes.size(); ++d) {
            datatype_of_[c_.datatypes[d].sort.value] = d;
            for (uint32_t k = 0; k < c_.datatypes[d].constructors.size(); ++k) {
                const auto& ctor = c_.datatypes[d].constructors[k];
                constructors_[ctor.name] = {d, k};
                testers_["(_ is " + ctor.name + ")"] = {d, k};
                for (uint32_t f = 0; f < ctor.fields.size(); ++f) {
                    selectors_[ctor.fields[f].first] = {d, k, f};
                }
            }
        }
        for (auto sort : c_.opaque) {
            opaque_.insert(sort.value);
        }
        for (const auto& function : c_.functions) {
            functions_.insert(function.name);
        }
    }

    std::vector<SortId> parameters(SortId sort) {
        std::set<uint32_t> found, seen;
        collect_parameters(sort, found, seen, 0);
        std::vector<SortId> result;
        for (auto opaque : c_.opaque) {
            if (found.contains(opaque.value)) {
                result.push_back(opaque);
            }
        }
        return result;
    }

    std::string sort_text(SortId sort) {
        if (sort == logic::Context::boolean) {
            return "Prop";
        }
        if (sort == logic::Context::integer) {
            return "Int";
        }
        const auto& name = c_.sorts.at(sort.value);
        if (auto element = array_element(sort)) {
            return "(Int → " + sort_text(element) + ")";
        }
        if (name.starts_with("(_ BitVec ") && name.ends_with(")")) {
            return "(BitVec " + name.substr(10, name.size() - 11) + ")";
        }
        if (opaque_.contains(sort.value)) {
            return identifier(name);
        }
        if (datatype_of_.contains(sort.value)) {
            auto params = parameters(sort);
            if (params.empty()) {
                return identifier(name);
            }
            std::string result = "(" + identifier(name);
            for (auto p : params) {
                result += " " + identifier(c_.sorts[p.value]);
            }
            return result + ")";
        }
        throw Unsupported("sort '" + name + "' has no Lean rendering");
    }

    SortId array_element(SortId sort) const {
        const auto& name = c_.sorts.at(sort.value);
        if (!name.starts_with("(Array Int ") || !name.ends_with(")")) {
            return {};
        }
        auto element = c_.find_sort(name.substr(11, name.size() - 12));
        if (!element) {
            throw Unsupported("array element sort of '" + name + "' is unknown");
        }
        return element;
    }

    std::string declarations() {
        std::string out;
        for (const auto& datatype : c_.datatypes) {
            auto name = identifier(c_.sorts[datatype.sort.value]);
            auto params = parameters(datatype.sort);
            std::string binders, implicit, applied = name;
            for (auto p : params) {
                auto pname = identifier(c_.sorts[p.value]);
                binders += " (" + pname + " : Type)";
                implicit += " {" + pname + " : Type}";
                applied += " " + pname;
            }
            if (!params.empty()) {
                applied = "(" + applied + ")";
            }
            out += "inductive " + name + binders + " where\n";
            for (const auto& ctor : datatype.constructors) {
                out += "  | " + identifier(ctor.name);
                for (const auto& [field, sort] : ctor.fields) {
                    out += " (" + identifier(field) + " : " + sort_text(sort) + ")";
                }
                out += "\n";
            }
            out += "  deriving Nonempty\n";
            const bool single = datatype.constructors.size() == 1;
            for (const auto& ctor : datatype.constructors) {
                for (uint32_t f = 0; f < ctor.fields.size(); ++f) {
                    const auto& [field, sort] = ctor.fields[f];
                    std::string pattern = "." + identifier(ctor.name);
                    for (uint32_t g = 0; g < ctor.fields.size(); ++g) {
                        pattern += g == f ? " ν" : " _";
                    }
                    out += "@[simp, grind =] def " + identifier(field) + implicit;
                    if (!single) {
                        out += " (φ : " + applied + " → " + sort_text(sort) + ")";
                    }
                    out += " (x : " + applied + ") : " + sort_text(sort) + " :=\n  match x with\n";
                    out += "  | " + pattern + " => ν\n";
                    if (!single) {
                        out += "  | _ => φ x\n";
                    }
                }
                out += "@[simp, grind =] def is_" + identifier(ctor.name) + implicit +
                       " (x : " + applied + ") : Prop :=\n";
                if (single) {
                    out += "  True\n";
                } else {
                    out += "  match x with\n  | ." + identifier(ctor.name) + " .. => True\n";
                    out += "  | _ => False\n";
                }
            }
        }
        return out;
    }

    void scan(TermId root) {
        std::vector<TermId> stack{root};
        std::set<uint32_t> visited;
        while (!stack.empty()) {
            auto id = stack.back();
            stack.pop_back();
            if (!visited.insert(id.value).second) {
                continue;
            }
            const auto& term = c_.terms.at(id.value);
            note_sort(term.sort);
            if (term.atom) {
                if (term.free_variables.empty() && term.operation != "true" &&
                    term.operation != "false" &&
                    term.operation.find_first_not_of("0123456789") != std::string::npos) {
                    constants_.insert(id.value);
                }
                continue;
            }
            if (term.free_variables.empty() && !term.arguments.empty()) {
                lets_.insert(id.value);
            }
            note_operation(term);
            for (auto argument : term.arguments) {
                stack.push_back(argument);
            }
        }
    }

    std::vector<Binder> binders() {
        std::vector<Binder> result;
        for (auto opaque : c_.opaque) {
            if (sorts_used_.contains(opaque.value)) {
                result.push_back({identifier(c_.sorts[opaque.value]), "Type", Binder::Kind::Sort});
            }
        }
        for (auto constant : c_.constants) {
            if (constants_.contains(constant.value)) {
                const auto& term = c_.terms[constant.value];
                result.push_back(
                    {identifier(term.operation), sort_text(term.sort), Binder::Kind::Constant});
            }
        }
        for (const auto& function : c_.functions) {
            if (applied_.contains(function.name)) {
                std::string type;
                for (auto argument : function.signature.arguments) {
                    type += sort_text(argument) + " → ";
                }
                result.push_back({identifier(function.name),
                                  "(" + type + sort_text(function.signature.result) + ")",
                                  Binder::Kind::Function, function.signature.arguments.size()});
            }
        }
        for (const auto& selector : fallbacks_) {
            auto [d, k, f] = selectors_.at(selector);
            const auto& datatype = c_.datatypes[d];
            result.push_back({"φ" + selector,
                              "(" + sort_text(datatype.sort) + " → " +
                                  sort_text(datatype.constructors[k].fields[f].second) + ")",
                              Binder::Kind::Fallback, 1});
        }
        if (division_) {
            result.push_back({"δdiv", "(Int → Int)", Binder::Kind::Division, 1});
            result.push_back({"δmod", "(Int → Int)", Binder::Kind::Division, 1});
        }
        return result;
    }

    std::string statement(TermId formula, bool consistency, size_t budget) {
        budget_ = budget;
        scan(formula);
        auto unknowns = binders();
        std::string out;
        if (!unknowns.empty()) {
            out += consistency ? "∃" : "∀";
            for (const auto& binder : unknowns) {
                out += " (" + binder.name + " : " + binder.sort + ")";
                if (binder.kind == Binder::Kind::Sort) {
                    out += consistency ? " (_ : Nonempty " + binder.name + ")"
                                       : " [Nonempty " + binder.name + "]";
                }
            }
            out += ",";
        }
        // Bind shared unsat-goal terms as opaque variables with equations. Unfolding
        // nested lets can expand the DAG exponentially; witness goals instead need lets.
        for (auto id : lets_) {
            const auto& term = c_.terms[id];
            if (consistency) {
                out += "\n  let " + let_name(id) + " : " + sort_text(term.sort) +
                       " := " + render(TermId{id}, true) + ";";
            } else {
                // `=` also for propositions, so `subst_vars` can inline any definition.
                out += "\n  ∀ (" + let_name(id) + " : " + sort_text(term.sort) + "), (" +
                       let_name(id) + " = " + render(TermId{id}, true) + ") →";
            }
        }
        if (consistency) {
            return out + "\n  " + reference(formula);
        }
        // ¬(H₁ ∧ … ∧ ¬G) is printed as H₁ → … → G (classically equivalent for any choice
        // of negated conjunct): a goal G = ∀ x, … is then introduced instead of a buried
        // negated universal that automation would have to skolemize.
        std::vector<TermId> conjuncts;
        flatten(formula, conjuncts);
        auto negated = std::find_if(conjuncts.rbegin(), conjuncts.rend(), [&](TermId id) {
            const auto& term = c_.terms[id.value];
            return !term.atom && term.operation == "not";
        });
        if (negated == conjuncts.rend()) {
            return out + "\n  ¬ " + reference(formula);
        }
        auto goal = c_.terms[negated->value].arguments[0];
        out += "\n  ";
        for (auto conjunct : conjuncts) {
            if (conjunct != *negated) {
                out += reference(conjunct) + " →\n  ";
            }
        }
        const auto& term = c_.terms[goal.value];
        return out + (term.atom || term.arguments.empty() ? reference(goal) : render(goal, true));
    }

    void flatten(TermId id, std::vector<TermId>& out) {
        std::vector<TermId> stack{id};
        while (!stack.empty()) {
            auto next = stack.back();
            stack.pop_back();
            const auto& term = c_.terms.at(next.value);
            if (!term.atom && term.operation == "and") {
                stack.push_back(term.arguments[1]);
                stack.push_back(term.arguments[0]);
            } else {
                out.push_back(next);
            }
        }
    }

  private:
    struct Place {
        uint32_t datatype = 0, constructor = 0, field = 0;
    };
    const logic::Context& c_;
    std::map<uint32_t, uint32_t> datatype_of_;
    std::map<std::string, std::pair<uint32_t, uint32_t>> constructors_, testers_;
    std::map<std::string, Place> selectors_;
    std::set<uint32_t> opaque_;
    std::set<std::string> functions_;
    std::set<uint32_t> lets_, constants_, sorts_used_;
    std::set<std::string> applied_, fallbacks_;
    bool division_ = false;
    size_t budget_ = 0;
    unsigned stores_ = 0;

    void collect_parameters(SortId sort, std::set<uint32_t>& found, std::set<uint32_t>& seen,
                            unsigned depth) {
        if (depth > 256) {
            throw std::length_error("Lean sort nesting exceeds 256");
        }
        if (opaque_.contains(sort.value)) {
            found.insert(sort.value);
            return;
        }
        if (auto element = array_element(sort)) {
            collect_parameters(element, found, seen, depth + 1);
            return;
        }
        if (auto d = datatype_of_.find(sort.value);
            d != datatype_of_.end() && seen.insert(sort.value).second) {
            for (const auto& ctor : c_.datatypes[d->second].constructors) {
                for (const auto& field : ctor.fields) {
                    collect_parameters(field.second, found, seen, depth + 1);
                }
            }
        }
    }

    void note_sort(SortId sort) {
        std::set<uint32_t> found, seen;
        collect_parameters(sort, found, seen, 0);
        sorts_used_.insert(found.begin(), found.end());
    }

    void note_operation(const logic::Term& term) {
        const auto& op = term.operation;
        if (functions_.contains(op)) {
            applied_.insert(op);
        } else if (auto s = selectors_.find(op); s != selectors_.end()) {
            if (c_.datatypes[s->second.datatype].constructors.size() > 1) {
                fallbacks_.insert(op);
            }
        } else if ((op == "div" || op == "mod") && !positive_numeral(term.arguments.at(1))) {
            division_ = true;
        }
        if (term.operation == "forall" || term.operation == "exists") {
            for (uint32_t i = 0; i < std::max<uint32_t>(term.binders, 1); ++i) {
                note_sort(c_.terms[term.arguments[i].value].sort);
            }
        }
    }

    bool positive_numeral(TermId id) const {
        const auto& term = c_.terms.at(id.value);
        return term.atom && !term.operation.empty() &&
               term.operation.find_first_not_of("0123456789") == std::string::npos &&
               term.operation.find_first_not_of('0') != std::string::npos;
    }

    static std::string let_name(uint32_t id) {
        return "ℓ" + std::to_string(id);
    }

    std::string reference(TermId id) {
        const auto& term = c_.terms.at(id.value);
        if (!term.atom && term.free_variables.empty() && !term.arguments.empty()) {
            return let_name(id.value);
        }
        return render(id, false);
    }

    std::string render(TermId id, bool definition, unsigned depth = 0) {
        if (depth > 512) {
            throw std::length_error("Lean term nesting exceeds 512");
        }
        if (budget_ == 0) {
            throw std::length_error("Lean statement budget exceeded");
        }
        --budget_;
        const auto& term = c_.terms.at(id.value);
        if (!definition && !term.atom && term.free_variables.empty() && !term.arguments.empty()) {
            return let_name(id.value);
        }
        const auto& op = term.operation;
        if (term.atom || term.arguments.empty()) {
            if (op == "true") {
                return "True";
            }
            if (op == "false") {
                return "False";
            }
            if (!op.empty() && op.find_first_not_of("0123456789") == std::string::npos) {
                return "(" + op + " : Int)";
            }
            if (op.starts_with("(_ bv")) {
                // Bit-vector statements are certified by HOL4 only; never a free name here.
                throw Unsupported("bit-vector literal '" + op + "' has no Lean rendering");
            }
            if (auto ctor = constructors_.find(op); ctor != constructors_.end()) {
                const auto& datatype = c_.datatypes[ctor->second.first];
                return "(" + identifier(c_.sorts[datatype.sort.value]) + "." + identifier(op) +
                       " : " + sort_text(datatype.sort) + ")";
            }
            return identifier(op);
        }
        auto arg = [&](size_t i) { return render(term.arguments.at(i), false, depth + 1); };
        auto binary = [&](std::string_view symbol) {
            return "(" + arg(0) + " " + std::string(symbol) + " " + arg(1) + ")";
        };
        if (op == "and") {
            return binary("∧");
        }
        if (op == "or") {
            return binary("∨");
        }
        if (op == "=>") {
            return binary("→");
        }
        if (op == "not") {
            return "(¬ " + arg(0) + ")";
        }
        if (op == "=") {
            return binary(c_.terms[term.arguments[0].value].sort == logic::Context::boolean ? "↔"
                                                                                            : "=");
        }
        if (op == "ite") {
            return "(if " + arg(0) + " then " + arg(1) + " else " + arg(2) + ")";
        }
        if (op == "+" || op == "*" || op == "<" || op == "<=" || op == ">" || op == ">=") {
            static const std::map<std::string, std::string> symbols{
                {"+", "+"}, {"*", "*"}, {"<", "<"}, {"<=", "≤"}, {">", ">"}, {">=", "≥"}};
            return binary(symbols.at(op));
        }
        if (op == "-") {
            return term.arguments.size() == 1 ? "(-" + arg(0) + ")" : binary("-");
        }
        if (op == "div" || op == "mod") {
            // SMT-LIB and Lean's Int `/`/`%` agree (Euclidean) for every nonzero divisor.
            auto symbol = op == "div" ? "/" : "%";
            if (positive_numeral(term.arguments[1])) {
                return binary(symbol);
            }
            auto a = arg(0), b = arg(1);
            return "(if " + b + " = 0 then " + (op == "div" ? "δdiv " : "δmod ") + a + " else " +
                   a + " " + symbol + " " + b + ")";
        }
        if (op == "select") {
            return "(" + arg(0) + " " + arg(1) + ")";
        }
        if (op == "store") {
            auto k = "κ" + std::to_string(++stores_);
            return "(fun " + k + " => if " + k + " = " + arg(1) + " then " + arg(2) + " else " +
                   arg(0) + " " + k + ")";
        }
        if (op.starts_with("(as const ")) {
            return "(fun _ => " + arg(0) + ")";
        }
        if (op.starts_with("(_ map ")) {
            auto field = op.substr(7, op.size() - 8);
            auto k = "κ" + std::to_string(++stores_);
            if (auto selector = selectors_.find(field);
                selector != selectors_.end() &&
                c_.datatypes[selector->second.datatype].constructors.size() == 1) {
                return "(fun " + k + " : Int => " + identifier(field) + " (" + arg(0) + " " + k +
                       "))";
            }
            throw Unsupported("array map requires a single-constructor field");
        }
        if (op.starts_with("(_ int2bv ") && op.ends_with(")")) {
            return "(BitVec.ofInt " + op.substr(10, op.size() - 11) + " " + arg(0) + ")";
        }
        if (op == "bv2int") {
            return "(Int.ofNat " + arg(0) + ".toNat)";
        }
        static const std::map<std::string, std::string> bitwise{{"bvand", "&&&"},
                                                                {"bvor", "|||"},
                                                                {"bvxor", "^^^"},
                                                                {"bvshl", "<<<"},
                                                                {"bvlshr", ">>>"}};
        if (auto found = bitwise.find(op); found != bitwise.end()) {
            return binary(found->second);
        }
        if (op == "bvashr") {
            return "(BitVec.sshiftRight' " + arg(0) + " " + arg(1) + ")";
        }
        if (op == "forall" || op == "exists") {
            // Instantiation patterns guide the solver only; Lean sees the binders and body.
            const uint32_t binders = std::max<uint32_t>(term.binders, 1);
            std::string result = std::string("(") + (op == "forall" ? "∀" : "∃");
            for (uint32_t i = 0; i < binders; ++i) {
                const auto& variable = c_.terms[term.arguments[i].value];
                result +=
                    " (" + identifier(variable.operation) + " : " + sort_text(variable.sort) + ")";
            }
            return result + ", " + arg(binders) + ")";
        }
        if (auto ctor = constructors_.find(op); ctor != constructors_.end()) {
            const auto& datatype = c_.datatypes[ctor->second.first];
            std::string result =
                "(" + identifier(c_.sorts[datatype.sort.value]) + "." + identifier(op);
            for (size_t i = 0; i < term.arguments.size(); ++i) {
                result += " " + arg(i);
            }
            return result + " : " + sort_text(datatype.sort) + ")";
        }
        if (auto selector = selectors_.find(op); selector != selectors_.end()) {
            bool single = c_.datatypes[selector->second.datatype].constructors.size() == 1;
            return "(" + identifier(op) + (single ? "" : " φ" + op) + " " + arg(0) + ")";
        }
        if (auto tester = testers_.find(op); tester != testers_.end()) {
            const auto& ctor =
                c_.datatypes[tester->second.first].constructors[tester->second.second];
            return "(is_" + identifier(ctor.name) + " " + arg(0) + ")";
        }
        if (functions_.contains(op)) {
            std::string result = "(" + identifier(op);
            for (size_t i = 0; i < term.arguments.size(); ++i) {
                result += " " + arg(i);
            }
            return result + ")";
        }
        throw Unsupported("operation '" + op + "' has no Lean rendering");
    }
};
}

std::string identifier(std::string_view name) {
    bool plain = !name.empty() && !(name[0] >= '0' && name[0] <= '9') && !keyword(name);
    for (unsigned char ch : name) {
        plain &= (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') ||
                 ch == '_' || ch >= 0x80;
        if (ch == '<' || ch == '>' || ch == '\n') {
            throw Unsupported("name '" + std::string(name) + "' cannot be a Lean identifier");
        }
    }
    return plain ? std::string(name) : "«" + std::string(name) + "»";
}
std::string sort(const logic::Context& context, logic::SortId sort) {
    return Renderer(context).sort_text(sort);
}
std::string declarations(const logic::Context& context) {
    return Renderer(context).declarations();
}
std::string goal(const logic::Context& context, std::string_view name, logic::TermId formula,
                 bool consistency, size_t budget) {
    const auto& term = context.terms.at(formula.value);
    if (term.sort != logic::Context::boolean || !term.free_variables.empty()) {
        throw std::logic_error("Lean goal must be a closed Boolean term");
    }
    Renderer renderer(context);
    return "def " + std::string(name) + " : Prop :=\n  " +
           renderer.statement(formula, consistency, budget) + "\n";
}
Vocabulary vocabulary(const logic::Context& context) {
    Renderer renderer(context);
    Vocabulary result;
    for (const auto& datatype : context.datatypes) {
        auto& params = result.datatypes[context.sorts[datatype.sort.value]];
        for (auto p : renderer.parameters(datatype.sort)) {
            params.push_back(context.sorts[p.value]);
        }
        for (const auto& ctor : datatype.constructors) {
            result.constructors[ctor.name] = context.sorts[datatype.sort.value];
            for (const auto& [field, _] : ctor.fields) {
                result.selectors[field] = datatype.constructors.size() == 1;
            }
        }
    }
    for (auto sort : context.opaque) {
        result.opaque.insert(context.sorts[sort.value]);
    }
    return result;
}
std::vector<Binder> binders(const logic::Context& context, logic::TermId formula) {
    Renderer renderer(context);
    renderer.scan(formula);
    return renderer.binders();
}
}
