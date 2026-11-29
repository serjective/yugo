#include "printer.h"
#include <algorithm>
#include <charconv>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>

namespace yugo::proof::portable {
std::string identifier(std::string_view name) {
    constexpr char hex[] = "0123456789abcdef";
    std::string result = "y_";
    for (unsigned char ch : name) {
        if ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9')) {
            result += static_cast<char>(ch);
        } else {
            result += '_';
            result += hex[ch >> 4];
            result += hex[ch & 15];
        }
    }
    return result;
}
std::string source_name(std::string_view name) {
    if (!name.starts_with("y_")) {
        throw Unsupported("invalid encoded proof identifier");
    }
    auto digit = [](char ch) -> unsigned {
        if (ch >= '0' && ch <= '9') {
            return ch - '0';
        }
        if (ch >= 'a' && ch <= 'f') {
            return ch - 'a' + 10;
        }
        throw Unsupported("invalid encoded proof identifier");
    };
    std::string result;
    for (size_t i = 2; i < name.size(); ++i) {
        if (name[i] != '_') {
            result += name[i];
        } else {
            if (i + 2 >= name.size()) {
                throw Unsupported("truncated encoded proof identifier");
            }
            result += static_cast<char>(digit(name[i + 1]) * 16 + digit(name[i + 2]));
            i += 2;
        }
    }
    return result;
}
std::string Syntax::truth(bool value) const {
    return value ? "T" : "F";
}
std::string Syntax::negate(std::string value) const {
    return "(~ " + value + ")";
}
std::string Syntax::number(std::string value) const {
    return "(" + value + " : " + integer() + ")";
}
std::string Syntax::quantifier(bool universal, std::string name, std::string type,
                               std::string body) const {
    return "(" + std::string(universal ? "!" : "?") + name + " : " + type + ". " + body + ")";
}
std::string Syntax::lambda(std::string name, std::string type, std::string body) const {
    return "(\\(" + name + " : " + type + "). " + body + ")";
}
std::string Syntax::choose(std::string condition, std::string yes, std::string no) const {
    return "(if " + condition + " then " + yes + " else " + no + ")";
}
std::string Syntax::definition(std::string name, std::string body) const {
    return "val " + name + " = ``" + body + "``;\n";
}
std::string optional_definition(std::string_view definition) {
    const auto open = definition.find(" = ``");
    if (!definition.starts_with("val ") || open == std::string_view::npos ||
        !definition.ends_with("``;\n")) {
        throw std::logic_error("malformed generated HOL4 goal definition");
    }
    const auto body = definition.substr(open + 5, definition.size() - open - 9);
    return std::string(definition.substr(0, open)) + " = SOME ``" + std::string(body) +
           "`` handle _ => NONE;\n";
}

namespace {
using logic::SortId;
using logic::TermId;
class Renderer {
  public:
    Renderer(Backend backend, const logic::Context& context) : s_{backend}, c_(context) {
        for (uint32_t d = 0; d < c_.datatypes.size(); ++d) {
            datatype_of_[c_.datatypes[d].sort.value] = d;
            for (uint32_t k = 0; k < c_.datatypes[d].constructors.size(); ++k) {
                const auto& ctor = c_.datatypes[d].constructors[k];
                constructors_[ctor.name] = {d, k, 0};
                testers_["(_ is " + ctor.name + ")"] = {d, k, 0};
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
    SortId array_element(SortId sort) const {
        const auto& name = c_.sorts.at(sort.value);
        if (!name.starts_with("(Array Int ") || !name.ends_with(")")) {
            return {};
        }
        auto element = c_.find_sort(name.substr(11, name.size() - 12));
        if (!element) {
            throw Unsupported("unknown array element sort");
        }
        return element;
    }
    std::vector<SortId> parameters(SortId sort) const {
        std::set<uint32_t> found, seen;
        collect_parameters(sort, found, seen, 0);
        std::vector<SortId> result;
        for (auto opaque : c_.opaque) {
            if (found.contains(opaque.value)) {
                result.push_back(opaque);
            }
        }
        // HOL4's Datatype orders a type's parameters by their names ('y_Allocator before
        // 'y_P58, 'y_P10 before 'y_P9), whatever order the constructors mention them in.
        std::sort(result.begin(), result.end(), [&](SortId a, SortId b) {
            return identifier(c_.sorts[a.value]) < identifier(c_.sorts[b.value]);
        });
        return result;
    }
    std::string sort_text(SortId sort, unsigned depth = 0) const {
        if (depth > 256) {
            throw std::length_error("proof sort nesting exceeds 256");
        }
        if (sort == logic::Context::boolean) {
            return s_.boolean();
        }
        if (sort == logic::Context::integer) {
            return s_.integer();
        }
        const auto& name = c_.sorts.at(sort.value);
        if (auto element = array_element(sort)) {
            return "(" + s_.integer() + s_.arrow() + sort_text(element, depth + 1) + ")";
        }
        if (name.starts_with("(_ BitVec ") && name.ends_with(")")) {
            auto width = name.substr(10, name.size() - 11);
            return "(" + width + " word)";
        }
        if (opaque_.contains(sort.value)) {
            return "'" + identifier(name);
        }
        if (datatype_of_.contains(sort.value)) {
            auto params = parameters(sort);
            std::string type = identifier(name);
            if (params.empty()) {
                return type;
            }
            std::string prefix;
            for (auto p : params) {
                prefix += (prefix.empty() ? "" : ", ") + sort_text(p);
            }
            type = "(" + prefix + ") " + type;
            return "(" + type + ")";
        }
        throw Unsupported("sort '" + name + "' has no portable proof rendering");
    }
    std::string declarations() const {
        std::string out;
        for (const auto& datatype : c_.datatypes) {
            auto name = identifier(c_.sorts[datatype.sort.value]);
            out += "val _ = Datatype `" + name + " = ";
            for (size_t k = 0; k < datatype.constructors.size(); ++k) {
                const auto& ctor = datatype.constructors[k];
                out += (k ? " | " : "") + identifier(ctor.name);
                for (const auto& [field, sort] : ctor.fields) {
                    out += " " + sort_text(sort);
                }
            }
            out += "`;\n";
            for (const auto& ctor : datatype.constructors) {
                const bool single = datatype.constructors.size() == 1;
                for (size_t f = 0; f <= ctor.fields.size(); ++f) {
                    const bool tester = f == ctor.fields.size();
                    std::string fname =
                        tester ? "is_" + identifier(ctor.name) : identifier(ctor.fields[f].first);
                    auto type = sort_text(datatype.sort);
                    std::string pattern = identifier(ctor.name);
                    for (size_t j = 0; j < ctor.fields.size(); ++j) {
                        pattern += j == f ? " yg_value" : " _";
                    }
                    std::string body = "case yg_x of\n";
                    body += pattern + " => " + (tester ? s_.truth(true) : "yg_value");
                    if (!single) {
                        body += "\n| _ => " + (tester ? s_.truth(false) : "yg_fallback yg_x");
                    }
                    out += "val " + fname + "_def = Define `" + fname +
                           ((!tester && !single) ? " yg_fallback" : "") + " (yg_x : " + type +
                           ") = (" + body + ")`;\n";
                    out += "val _ = export_rewrites [\"" + fname + "_def\"];\n";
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
                shared_.insert(id.value);
                continue;
            }
            const auto& term = c_.terms.at(id.value);
            for (auto p : parameters(term.sort)) {
                sorts_used_.insert(p.value);
            }
            if (term.atom) {
                if (term.free_variables.empty()) {
                    constants_.insert(id.value);
                }
            } else {
                if (term.free_variables.empty() && !term.arguments.empty()) {
                    lets_.insert(id.value);
                }
                const auto& op = term.operation;
                if (functions_.contains(op)) {
                    applied_.insert(op);
                } else if (auto found = selectors_.find(op); found != selectors_.end()) {
                    if (c_.datatypes[found->second.datatype].constructors.size() > 1) {
                        fallbacks_.insert(op);
                    }
                } else if ((op == "div" || op == "mod") &&
                           !positive_numeral(term.arguments.at(1))) {
                    division_ = true;
                }
                stack.insert(stack.end(), term.arguments.begin(), term.arguments.end());
            }
        }
    }
    std::vector<Binder> binders() const {
        std::vector<Binder> out;
        for (auto opaque : c_.opaque) {
            if (sorts_used_.contains(opaque.value)) {
                out.push_back({identifier(c_.sorts[opaque.value]), "Type", Binder::Kind::Sort});
            }
        }
        for (auto constant : c_.constants) {
            if (constants_.contains(constant.value)) {
                const auto& term = c_.terms[constant.value];
                out.push_back(
                    {identifier(term.operation), sort_text(term.sort), Binder::Kind::Constant});
            }
        }
        for (const auto& function : c_.functions) {
            if (applied_.contains(function.name)) {
                std::string type;
                for (auto argument : function.signature.arguments) {
                    type += sort_text(argument) + s_.arrow();
                }
                out.push_back({identifier(function.name),
                               "(" + type + sort_text(function.signature.result) + ")",
                               Binder::Kind::Function, function.signature.arguments.size()});
            }
        }
        for (const auto& selector : fallbacks_) {
            const auto [d, k, f] = selectors_.at(selector);
            const auto& datatype = c_.datatypes[d];
            out.push_back({"yg_f_" + identifier(selector),
                           "(" + sort_text(datatype.sort) + s_.arrow() +
                               sort_text(datatype.constructors[k].fields[f].second) + ")",
                           Binder::Kind::Fallback, 1});
        }
        if (division_) {
            for (const auto* name : {"yg_div0", "yg_mod0"}) {
                out.push_back({name, "(" + s_.integer() + s_.arrow() + s_.integer() + ")",
                               Binder::Kind::Division, 1});
            }
        }
        return out;
    }
    std::string statement(TermId root, bool consistency, size_t budget,
                          const std::vector<TermId>& premises = {}) {
        budget_ = budget;
        scan(root);
        if (!consistency) {
            // Expose the path's Boolean structure to the tactics. Defining an
            // alias for each one-use fact makes HOL4 repeatedly rewrite the
            // whole path before it can split the conjunction.
            std::map<uint32_t, unsigned> depth;
            std::erase_if(lets_, [&](uint32_t id) {
                const auto& term = c_.terms[id];
                if (term.sort != logic::Context::boolean || shared_.contains(id) ||
                    term.operation == "forall" || term.operation == "exists") {
                    return false;
                }
                unsigned nested = 1;
                for (auto child : term.arguments) {
                    if (auto found = depth.find(child.value); found != depth.end()) {
                        nested = std::max(nested, 1 + found->second);
                    }
                }
                if (nested > 16) {
                    return false;
                }
                depth.emplace(id, nested);
                return true;
            });
        }
        auto unknowns = binders();
        std::string body;
        if (!premises.empty()) {
            for (size_t i = 0; i + 1 < premises.size(); ++i) {
                body += "(" + reference(premises[i]) + ")" + s_.implies() + "\n  ";
            }
            const auto& last = c_.terms[premises.back().value];
            body += !last.atom && last.operation == "not" ? reference(last.arguments[0])
                                                          : s_.negate(reference(premises.back()));
        } else if (!consistency) {
            body = reference(root);
            body = s_.negate(body);
        } else {
            body = reference(root);
        }
        std::vector<std::string> prefix;
        for (const auto& binder : unknowns) {
            if (binder.kind != Binder::Kind::Sort) {
                prefix.push_back(std::string(consistency ? "?" : "!") + binder.name + " : " +
                                 binder.sort + ". ");
            }
        }
        for (auto id : lets_) {
            const auto& term = c_.terms[id];
            auto name = let_name(id);
            auto rhs = render(TermId{id}, true);
            if (consistency) {
                prefix.push_back("let " + name + " = " + rhs + " in ");
            } else {
                const auto* equality = " = ";
                prefix.push_back(("!" + name + " : " + sort_text(term.sort) + ". ") + "(" + name +
                                 equality + rhs + ")" + s_.implies());
            }
        }
        std::string out;
        for (const auto& part : prefix) {
            out += part + "\n  ";
        }
        return out + body;
    }

  private:
    struct Place {
        uint32_t datatype, constructor, field;
    };
    Syntax s_;
    const logic::Context& c_;
    std::map<uint32_t, uint32_t> datatype_of_;
    std::map<std::string, Place> constructors_, testers_, selectors_;
    std::set<uint32_t> opaque_, constants_, lets_, shared_, sorts_used_;
    std::set<std::string> functions_, applied_, fallbacks_;
    bool division_ = false;
    size_t budget_ = 0;
    void collect_parameters(SortId sort, std::set<uint32_t>& found, std::set<uint32_t>& seen,
                            unsigned depth) const {
        if (depth > 256) {
            throw std::length_error("proof sort nesting exceeds 256");
        }
        if (opaque_.contains(sort.value)) {
            found.insert(sort.value);
        } else if (auto element = array_element(sort)) {
            collect_parameters(element, found, seen, depth + 1);
        } else if (auto d = datatype_of_.find(sort.value);
                   d != datatype_of_.end() && seen.insert(sort.value).second) {
            for (const auto& ctor : c_.datatypes[d->second].constructors) {
                for (const auto& field : ctor.fields) {
                    collect_parameters(field.second, found, seen, depth + 1);
                }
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
        return "yg_l" + std::to_string(id);
    }
    std::string reference(TermId id) {
        return render(id, false);
    }
    std::string render(TermId id, bool definition, unsigned depth = 0) {
        if (depth > 512 || !budget_) {
            throw std::length_error("proof statement traversal budget exceeded");
        }
        --budget_;
        const auto& term = c_.terms.at(id.value);
        if (!definition && lets_.contains(id.value)) {
            return let_name(id.value);
        }
        const auto& op = term.operation;
        if (term.atom || term.arguments.empty()) {
            if (op == "true" || op == "false") {
                return s_.truth(op == "true");
            }
            if (!op.empty() && op.find_first_not_of("0123456789") == std::string::npos) {
                return s_.number(op);
            }
            if (op.starts_with("(_ bv")) {
                auto value = op.substr(5, op.find(' ', 5) - 5);
                if (value.empty() || value.find_first_not_of("0123456789") != std::string::npos) {
                    throw Unsupported("malformed bit-vector literal '" + op + "'");
                }
                return "(n2w " + value + " : " + sort_text(term.sort) + ")";
            }
            return "(" + identifier(op) + " : " + sort_text(term.sort) + ")";
        }
        auto arg = [&](size_t i) { return render(term.arguments.at(i), false, depth + 1); };
        auto binary = [&](const std::string& symbol) {
            return "(" + arg(0) + symbol + arg(1) + ")";
        };
        if (op == "and") {
            return binary(s_.conjunction());
        }
        if (op == "or") {
            return binary(" \\/ ");
        }
        if (op == "=>") {
            return binary(s_.implies());
        }
        if (op == "not") {
            return s_.negate(arg(0));
        }
        if (op == "=") {
            return binary(" = ");
        }
        if (op == "ite") {
            return s_.choose(arg(0), arg(1), arg(2));
        }
        if (op == "+" || op == "*" || op == "<" || op == "<=" || op == ">" || op == ">=") {
            return binary(" " + op + " ");
        }
        if (op == "-") {
            return term.arguments.size() == 1 ? "(-" + arg(0) + ")" : binary(" - ");
        }
        if (op == "div" || op == "mod") {
            // SMT-LIB and HOL4 agree for a positive divisor: floored quotient, residue in
            // [0, divisor). Only other divisors need the explicit wrapper and unknowns.
            if (positive_numeral(term.arguments.at(1))) {
                return binary(op == "div" ? " / " : " % ");
            }
            return "(yugo_" + op + " yg_" + op + "0 " + arg(0) + " " + arg(1) + ")";
        }
        if (op == "select") {
            return "(" + arg(0) + " " + arg(1) + ")";
        }
        if (op == "store") {
            // The bound name is outside the encoded-source/term namespaces.
            auto name = "yg_index" + std::to_string(id.value);
            return s_.lambda(name, s_.integer(),
                             s_.choose("(" + name + " = " + arg(1) + ")", arg(2),
                                       "(" + arg(0) + " " + name + ")"));
        }
        if (op.starts_with("(as const ")) {
            return s_.lambda("yg_unused", s_.integer(), arg(0));
        }
        if (op.starts_with("(_ map ")) {
            auto field = op.substr(7, op.size() - 8);
            auto name = "yg_index" + std::to_string(id.value);
            if (auto selector = selectors_.find(field);
                selector != selectors_.end() &&
                c_.datatypes[selector->second.datatype].constructors.size() == 1) {
                return s_.lambda(name, s_.integer(),
                                 "(" + identifier(field) + " (" + arg(0) + " " + name + "))");
            }
            throw Unsupported("array map requires a single-constructor field");
        }
        if (op.starts_with("(_ int2bv ") && op.ends_with(")")) {
            auto width = op.substr(10, op.size() - 11);
            return "(i2w " + arg(0) + " : " + width + " word)";
        }
        if (op == "bv2int") {
            return "(&(w2n " + arg(0) + ") : int)";
        }
        static const std::map<std::string, std::string> bitwise{
            {"bvand", "and"}, {"bvor", "or"},     {"bvxor", "xor"},
            {"bvshl", "shl"}, {"bvlshr", "lshr"}, {"bvashr", "ashr"}};
        if (auto found = bitwise.find(op); found != bitwise.end()) {
            return "(yugo_" + found->second + " " + arg(0) + " " + arg(1) + ")";
        }
        static const std::map<std::string, std::string> words{
            {"bvadd", "word_add"},       {"bvsub", "word_sub"},       {"bvmul", "word_mul"},
            {"bvneg", "word_2comp"},     {"bvnot", "word_1comp"},     {"bvult", "word_lo"},
            {"bvule", "word_ls"},        {"bvugt", "word_hi"},        {"bvuge", "word_hs"},
            {"bvslt", "word_lt"},        {"bvsle", "word_le"},        {"bvsgt", "word_gt"},
            {"bvsge", "word_ge"},        {"bvudiv", "yugo_bvudiv"},   {"bvurem", "yugo_bvurem"},
            {"bvsdiv", "yugo_bvsdiv"},   {"bvsrem", "yugo_bvsrem"},   {"bvuaddo", "yugo_bvuaddo"},
            {"bvsaddo", "yugo_bvsaddo"}, {"bvusubo", "yugo_bvusubo"}, {"bvssubo", "yugo_bvssubo"},
            {"bvumulo", "yugo_bvumulo"}, {"bvsmulo", "yugo_bvsmulo"}, {"bvsdivo", "yugo_bvsdivo"},
            {"bvnego", "yugo_bvnego"}};
        if (auto found = words.find(op); found != words.end()) {
            std::string result = "(" + found->second;
            for (size_t i = 0; i < term.arguments.size(); ++i) {
                result += " " + arg(i);
            }
            return result + ")";
        }
        if (op.starts_with("(_ zero_extend ") || op.starts_with("(_ sign_extend ")) {
            return "(" + std::string(op[3] == 'z' ? "w2w " : "sw2sw ") + arg(0) + " : " +
                   sort_text(term.sort) + ")";
        }
        if (op.starts_with("(_ extract ") && op.ends_with(")")) {
            auto bounds = op.substr(11, op.size() - 12);
            auto space = bounds.find(' ');
            if (space == std::string::npos) {
                throw Unsupported("malformed bit-vector extraction '" + op + "'");
            }
            return "((" + bounds.substr(0, space) + " >< " + bounds.substr(space + 1) + ") " +
                   arg(0) + " : " + sort_text(term.sort) + ")";
        }
        if (op == "ubv_to_int") {
            return "(&(w2n " + arg(0) + ") : int)";
        }
        if (op == "sbv_to_int") {
            return "(w2i " + arg(0) + ")";
        }
        if (op == "forall" || op == "exists") {
            const auto count = std::max<uint32_t>(term.binders, 1);
            std::string body = arg(count);
            for (uint32_t i = count; i > 0; --i) {
                const auto& variable = c_.terms[term.arguments[i - 1].value];
                body = s_.quantifier(op == "forall", identifier(variable.operation),
                                     sort_text(variable.sort), body);
            }
            return body;
        }
        if (constructors_.contains(op) || functions_.contains(op)) {
            std::string result = "(" + identifier(op);
            for (size_t i = 0; i < term.arguments.size(); ++i) {
                result += " " + arg(i);
            }
            return result + " : " + sort_text(term.sort) + ")";
        }
        if (auto found = selectors_.find(op); found != selectors_.end()) {
            const bool single = c_.datatypes[found->second.datatype].constructors.size() == 1;
            return "(" + identifier(op) + (single ? "" : " yg_f_" + identifier(op)) + " " + arg(0) +
                   ")";
        }
        if (auto found = testers_.find(op); found != testers_.end()) {
            const auto& ctor =
                c_.datatypes[found->second.datatype].constructors[found->second.constructor];
            return "(is_" + identifier(ctor.name) + " " + arg(0) + ")";
        }
        throw Unsupported("operation '" + op + "' has no portable proof rendering");
    }
};
}
std::string declarations(Backend backend, const logic::Context& context) {
    return Renderer(backend, context).declarations();
}
std::string goal(Backend backend, const logic::Context& context, std::string_view name,
                 logic::TermId formula, bool consistency, size_t budget) {
    const auto& term = context.terms.at(formula.value);
    if (term.sort != logic::Context::boolean || !term.free_variables.empty()) {
        throw std::logic_error("proof goal must be a closed Boolean term");
    }
    return Syntax{backend}.definition(
        std::string(name), Renderer(backend, context).statement(formula, consistency, budget));
}
namespace {
std::optional<int64_t> int_literal(const logic::Context& context, TermId id) {
    const auto& term = context.terms[id.value];
    if (!term.atom || term.sort != logic::Context::integer) {
        return std::nullopt;
    }
    int64_t value;
    const auto* end = term.operation.data() + term.operation.size();
    auto result = std::from_chars(term.operation.data(), end, value);
    return result.ec == std::errc{} && result.ptr == end ? std::optional{value} : std::nullopt;
}

std::vector<TermId> conjunctions(const logic::Context& context, TermId root) {
    std::vector<TermId> leaves;
    std::vector<TermId> pending{root};
    while (!pending.empty()) {
        const auto id = pending.back();
        pending.pop_back();
        if (pending.size() + leaves.size() >= 512) {
            throw std::length_error("HOL4 allocation case exceeds the premise budget");
        }
        const auto& term = context.terms[id.value];
        if (!term.atom && term.operation == "and") {
            pending.push_back(term.arguments[1]);
            pending.push_back(term.arguments[0]);
        } else {
            leaves.push_back(id);
        }
    }
    return leaves;
}

std::array<TermId, 2> literal_alternatives(const logic::Context& context,
                                           const std::vector<TermId>& premises) {
    auto subject = [&](TermId equal) {
        const auto& term = context.terms[equal.value];
        if (term.atom || term.operation != "=") {
            return TermId{};
        }
        auto first = term.arguments[0], second = term.arguments[1];
        if (!int_literal(context, second)) {
            std::swap(first, second);
        }
        return int_literal(context, second) && !int_literal(context, first) ? first : TermId{};
    };
    for (auto id : premises) {
        const auto& term = context.terms[id.value];
        if (term.atom || term.operation != "or") {
            continue;
        }
        const auto first = subject(term.arguments[0]);
        if (first && first == subject(term.arguments[1])) {
            return {term.arguments[0], term.arguments[1]};
        }
    }
    return {};
}

class AllocationCase {
  public:
    explicit AllocationCase(logic::Context& context) : context_(context) {}

    void assume(TermId id, bool value) {
        rewritten_.clear();
        learn(id, value, 0);
    }

    void learn(TermId id, bool value, unsigned depth) {
        if (!facts_.emplace(id, context_.truth(value)).second) {
            return;
        }
        const auto& term = context_.terms[id.value];
        if (depth >= 32 || term.atom) {
            return;
        }
        if (term.operation == "not") {
            learn(term.arguments[0], !value, depth + 1);
        } else if ((value && term.operation == "and") || (!value && term.operation == "or")) {
            for (auto argument : term.arguments) {
                learn(argument, value, depth + 1);
            }
        } else if (value && term.operation == "=" &&
                   context_.terms[term.arguments[0].value].sort == logic::Context::integer) {
            auto a = term.arguments[0], b = term.arguments[1];
            if (int_literal(context_, a)) {
                std::swap(a, b);
            }
            if (int_literal(context_, b) && !int_literal(context_, a)) {
                facts_.emplace(a, b);
            }
        }
    }

    TermId rewrite(TermId id, unsigned depth = 0) {
        if (auto found = facts_.find(id); found != facts_.end()) {
            return found->second;
        }
        if (auto found = rewritten_.find(id); found != rewritten_.end()) {
            return found->second;
        }
        if (depth >= 256 || remaining_ == 0) {
            throw std::length_error("HOL4 allocation case exceeds the traversal budget");
        }
        --remaining_;
        const auto term = context_.terms[id.value];
        if (term.atom || term.operation == "forall" || term.operation == "exists") {
            return id;
        }
        std::vector<TermId> arguments;
        for (auto argument : term.arguments) {
            arguments.push_back(rewrite(argument, depth + 1));
        }
        auto result = reduce(term, arguments);
        if (!result) {
            result = arguments == term.arguments
                         ? id
                         : context_.app(term.operation, term.sort, std::move(arguments));
        }
        rewritten_.emplace(id, result);
        return result;
    }

  private:
    TermId reduce(const logic::Term& term, const std::vector<TermId>& args) {
        const auto& op = term.operation;
        if (op == "and") {
            return context_.both(args[0], args[1]);
        }
        if (op == "or") {
            return context_.either(args[0], args[1]);
        }
        if (op == "ite") {
            return context_.choose(args[0], args[1], args[2]);
        }
        if (op == "not") {
            return context_.negate(args[0]);
        }
        if (args.size() != 2) {
            return {};
        }
        if (args[0] == args[1]) {
            if (op == "=" || op == "<=" || op == ">=" || op == "=>") {
                return context_.truth(true);
            }
            if (op == "<" || op == ">") {
                return context_.truth(false);
            }
        }
        if (op == "=>") {
            return context_.implies(args[0], args[1]);
        }
        if (op == "=" && context_.terms[args[0].value].sort == logic::Context::boolean) {
            const auto yes = context_.truth(true), no = context_.truth(false);
            if (args[0] == yes || args[1] == yes) {
                return args[0] == yes ? args[1] : args[0];
            }
            if (args[0] == no || args[1] == no) {
                return context_.negate(args[0] == no ? args[1] : args[0]);
            }
        }
        auto left = int_literal(context_, args[0]), right = int_literal(context_, args[1]);
        if (!left || !right) {
            return {};
        }
        if (op == "<") {
            return context_.truth(*left < *right);
        }
        if (op == "<=") {
            return context_.truth(*left <= *right);
        }
        if (op == "=") {
            return context_.truth(*left == *right);
        }
        __int128 a = *left, b = *right;
        if (op == "+" || op == "-" || op == "*") {
            auto value = op == "+" ? a + b : op == "-" ? a - b : a * b;
            if (value >= 0 && value <= std::numeric_limits<int64_t>::max()) {
                return context_.number(std::to_string(static_cast<int64_t>(value)));
            }
        }
        return {};
    }

    logic::Context& context_;
    std::map<TermId, TermId> facts_, rewritten_;
    unsigned remaining_ = 32768;
};

// Hints only. Every selected conjunction must still be refuted by HOL4.
std::vector<TermId> select_premises(const logic::Context& context, TermId branch,
                                    const std::vector<TermId>& premises, const std::string* solver,
                                    std::chrono::steady_clock::time_point deadline) {
    using Clock = std::chrono::steady_clock;
    if (!solver || premises.size() < 8 || Clock::now() >= deadline) {
        return premises;
    }
    auto script = context.script(branch);
    auto assertion = script.rfind("\n(assert ");
    if (assertion == std::string::npos || script.size() > 256 * 1024) {
        return premises;
    }
    script.resize(assertion + 1);
    script.insert(0, "(set-option :produce-unsat-cores true)\n(set-option :timeout 40)\n"
                     "(set-option :smt.core.minimize true)\n");
    for (size_t index = 0; index < premises.size(); ++index) {
        script += "(assert (! " + context.reference(premises[index]) + " :named yugo_case_fact_" +
                  std::to_string(index) + "))\n";
    }
    script += "(check-sat)\n(get-unsat-core)\n";
    const auto remaining =
        std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now()).count();
    if (remaining <= 0) {
        return premises;
    }
    ProcessOptions limits;
    limits.input = script;
    limits.timeout_milliseconds = static_cast<unsigned>(std::min<int64_t>(150, remaining));
    limits.output_limit = 8192;
    const auto result = run_process({*solver, "-in", "-smt2"}, limits);
    if (!result.ok() || !result.out.starts_with("unsat\n(") || !result.out.ends_with(")\n")) {
        return premises;
    }
    std::istringstream tokens(result.out.substr(7, result.out.size() - 9));
    std::set<size_t> indices;
    std::string label;
    constexpr std::string_view prefix = "yugo_case_fact_";
    while (tokens >> label) {
        size_t index;
        if (!label.starts_with(prefix)) {
            return premises;
        }
        auto parsed =
            std::from_chars(label.data() + prefix.size(), label.data() + label.size(), index);
        if (parsed.ec != std::errc{} || parsed.ptr != label.data() + label.size() ||
            index >= premises.size()) {
            return premises;
        }
        indices.insert(index);
    }
    if (indices.empty()) {
        return premises;
    }
    std::vector<TermId> selected;
    for (auto index : indices) {
        selected.push_back(premises[index]);
    }
    return selected;
}
}

std::optional<std::string> allocation_goal(logic::Context& context, std::string_view name,
                                           TermId formula,
                                           const std::vector<std::array<TermId, 4>>& allocations,
                                           size_t budget, const std::string* hint_solver,
                                           std::chrono::steady_clock::time_point hint_deadline) {
    if (allocations.empty()) {
        return std::nullopt;
    }
    std::set<TermId> reached;
    std::vector<TermId> pending{formula};
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        if (!reached.insert(id).second) {
            continue;
        }
        if (reached.size() > 8192) {
            return std::nullopt;
        }
        const auto& term = context.terms[id.value];
        if (term.operation != "forall" && term.operation != "exists") {
            pending.insert(pending.end(), term.arguments.begin(), term.arguments.end());
        }
    }
    const auto no = context.truth(false), yes = context.truth(true);
    std::vector<TermId> decisions;
    for (auto call = allocations.rbegin(); call != allocations.rend(); ++call) {
        for (auto guard : *call) {
            if (guard != no && guard != yes && reached.contains(guard) &&
                context.terms[guard.value].free_variables.empty()) {
                decisions.push_back(guard);
            }
        }
        if (!decisions.empty()) {
            break;
        }
    }
    if (decisions.empty()) {
        return std::nullopt;
    }
    // The ordered cases are exhaustive even when an occurrence of the call
    // belongs to only one CFG path. Retain each branch's premise after rewriting.
    const auto premises = conjunctions(context, formula);
    const auto domain = literal_alternatives(context, premises);
    const Syntax syntax{Backend::Hol4};
    std::string body;
    std::set<std::vector<TermId>> rendered;
    const auto arms = decisions.size() + 1;
    for (size_t alternative = 0; alternative < (domain[0] ? 2 : 1) * arms; ++alternative) {
        const auto arm = alternative % arms;
        AllocationCase specialization(context);
        auto path = domain[0] ? domain[alternative / arms] : yes;
        if (path != yes) {
            specialization.assume(path, true);
        }
        for (size_t i = 0; i < decisions.size() && i <= arm; ++i) {
            auto guard = decisions[i];
            auto taken = i == arm;
            const auto rewritten = specialization.rewrite(guard);
            path = context.both(path, taken ? rewritten : context.negate(rewritten));
            if (path == no) {
                break;
            }
            specialization.assume(guard, taken);
            if (rewritten != guard && rewritten != yes && rewritten != no) {
                specialization.assume(rewritten, taken);
            }
        }
        auto branch = path;
        for (auto premise : premises) {
            if (branch == no) {
                break;
            }
            const auto rewritten = specialization.rewrite(premise);
            branch = context.both(branch, rewritten);
            if (rewritten != yes && rewritten != no) {
                specialization.assume(rewritten, true);
            }
        }
        if (branch == no) {
            continue;
        }
        const auto selected = select_premises(context, branch, conjunctions(context, branch),
                                              hint_solver, hint_deadline);
        if (!rendered.insert(selected).second) {
            continue;
        }
        branch = yes;
        for (auto premise : selected) {
            branch = context.both(branch, premise);
        }
        if (!body.empty()) {
            body += syntax.conjunction() + "\n";
        }
        body +=
            "(" + Renderer(Backend::Hol4, context).statement(branch, false, budget, selected) + ")";
        if (body.size() > budget) {
            return std::nullopt;
        }
    }
    return syntax.definition(std::string(name), body.empty() ? syntax.truth(true) : body);
}
std::vector<Binder> binders(Backend backend, const logic::Context& context, logic::TermId formula) {
    Renderer renderer(backend, context);
    renderer.scan(formula);
    return renderer.binders();
}
}
