#include "witness.h"
#include "../sexpr.h"
#include <algorithm>

namespace yugo::proof::portable {
namespace {
using sexpr::Node;
bool numeral(std::string_view text) {
    return !text.empty() && text.find_first_not_of("0123456789") == std::string_view::npos;
}
std::pair<std::string, unsigned> bit_literal(std::string_view text) {
    const unsigned radix = text.starts_with("#x") ? 16 : 2;
    text.remove_prefix(2);
    if (text.empty() || text.size() > 1024) {
        throw Unsupported("model bit literal exceeds 1024 digits");
    }
    std::string decimal = "0";
    for (char ch : text) {
        const auto at = std::string_view("0123456789abcdef").find(ch);
        if (at == std::string_view::npos || at >= radix) {
            throw Unsupported("invalid model bit literal");
        }
        unsigned carry = static_cast<unsigned>(at);
        for (auto digit = decimal.rbegin(); digit != decimal.rend(); ++digit) {
            auto next = static_cast<unsigned>(*digit - '0') * radix + carry;
            *digit = static_cast<char>('0' + next % 10);
            carry = next / 10;
        }
        while (carry) {
            decimal.insert(decimal.begin(), static_cast<char>('0' + carry % 10));
            carry /= 10;
        }
    }
    return {decimal, static_cast<unsigned>(text.size()) * (radix == 16 ? 4 : 1)};
}
class Translator {
  public:
    Translator(Backend backend, const Vocabulary& vocabulary, const std::vector<Node>& model)
        : s_{backend}, v_(vocabulary) {
        for (const auto& entry : model) {
            if (!entry.list || entry.items.empty()) {
                continue;
            }
            const auto& head = entry.items[0].atom;
            if (head == "define-fun" && entry.items.size() == 5) {
                definitions_[entry.items[1].atom] = &entry;
            } else if (head == "declare-fun" && entry.items.size() == 4 && !entry.items[3].list) {
                universe_[entry.items[3].atom].push_back(entry.items[1].atom);
            }
        }
    }
    size_t cardinal(const std::string& name) const {
        auto found = universe_.find(name);
        auto count = found == universe_.end() ? 1 : std::max<size_t>(1, found->second.size());
        if (count > 256) {
            throw std::length_error("proof model domain exceeds 256 elements");
        }
        return count;
    }
    std::string opaque(const std::string& name) const {
        auto n = cardinal(name);
        std::string result = "unit";
        for (size_t i = 1; i < n; ++i) {
            result = "(unit + " + result + ")";
        }
        return result;
    }
    std::string element(const std::string& name, size_t index) const {
        std::string value = index + 1 < cardinal(name) ? "(INL ())" : "()";
        for (size_t i = 0; i < index; ++i) {
            value = "(INR " + value + ")";
        }
        return "(" + value + " : " + opaque(name) + ")";
    }
    std::string sort(const Node& node) const {
        if (!node.list) {
            const auto& name = node.atom;
            if (name == "Int") {
                return s_.integer();
            }
            if (name == "Bool") {
                return s_.boolean();
            }
            if (v_.opaque.contains(name)) {
                return opaque(name);
            }
            if (auto found = v_.datatypes.find(name); found != v_.datatypes.end()) {
                std::string type = identifier(name), prefix;
                for (const auto& param : found->second) {
                    prefix += (prefix.empty() ? "" : ", ") + opaque(param);
                }
                return "(" + (prefix.empty() ? "" : "(" + prefix + ") ") + type + ")";
            }
            throw Unsupported("unknown model sort '" + name + "'");
        }
        if (node.items.size() == 3 && node.items[0].atom == "Array" &&
            node.items[1].atom == "Int") {
            return "(" + s_.integer() + s_.arrow() + sort(node.items[2]) + ")";
        }
        if (node.items.size() == 3 && node.items[0].atom == "_" && node.items[1].atom == "BitVec" &&
            numeral(node.items[2].atom)) {
            return "(" + node.items[2].atom + " word)";
        }
        throw Unsupported("model sort has no proof rendering");
    }
    std::string function(const Node& definition, unsigned depth) {
        std::map<std::string, std::string> scope;
        std::vector<std::pair<std::string, std::string>> parameters;
        for (const auto& parameter : definition.items[2].items) {
            if (!parameter.list || parameter.items.size() != 2) {
                throw Unsupported("malformed model parameter");
            }
            auto local = "yg_v" + std::to_string(++locals_);
            parameters.push_back({local, sort(parameter.items[1])});
            scope[parameter.items[0].atom] = local;
        }
        auto body = value(definition.items[4], scope, depth + 1);
        for (auto it = parameters.rbegin(); it != parameters.rend(); ++it) {
            body = s_.lambda(it->first, it->second, body);
        }
        return body;
    }
    std::string value(const Node& node, const std::map<std::string, std::string>& scope,
                      unsigned depth) {
        if (depth > 512 || ++work_ > 4000000) {
            throw std::length_error("model witness traversal budget exceeded");
        }
        if (!node.list) {
            const auto& atom = node.atom;
            if (numeral(atom)) {
                return s_.number(atom);
            }
            if (atom.starts_with("#x") || atom.starts_with("#b")) {
                auto [number, width] = bit_literal(atom);
                return "(n2w " + number + " : " + std::to_string(width) + " word)";
            }
            if (atom == "true" || atom == "false") {
                return s_.truth(atom == "true");
            }
            if (auto found = scope.find(atom); found != scope.end()) {
                return found->second;
            }
            if (auto bang = atom.find("!val!"); bang != std::string::npos) {
                auto name = atom.substr(0, bang);
                const auto& elements = universe_[name];
                auto at = std::find(elements.begin(), elements.end(), atom);
                if (at == elements.end()) {
                    throw Unsupported("missing model universe element");
                }
                return element(name, static_cast<size_t>(at - elements.begin()));
            }
            if (auto ctor = v_.constructors.find(atom); ctor != v_.constructors.end()) {
                return "(" + identifier(atom) + " : " + sort({ctor->second, {}, false}) + ")";
            }
            if (auto found = definitions_.find(atom);
                found != definitions_.end() && found->second->items[2].items.empty()) {
                return value(found->second->items[4], scope, depth + 1);
            }
            throw Unsupported("model symbol '" + atom + "' has no proof rendering");
        }
        if (node.items.empty()) {
            throw Unsupported("empty model expression");
        }
        const auto& head = node.items[0];
        auto arg = [&](size_t i) { return value(node.items.at(i), scope, depth + 1); };
        if (head.list) {
            if (head.items.size() == 3 && head.items[0].atom == "as" &&
                head.items[1].atom == "const" && node.items.size() == 2) {
                return s_.lambda("yg_unused", s_.integer(), arg(1));
            }
            if (head.items.size() == 3 && head.items[0].atom == "_" && head.items[1].atom == "is" &&
                v_.constructors.contains(head.items[2].atom) && node.items.size() == 2) {
                return "(is_" + identifier(head.items[2].atom) + " " + arg(1) + ")";
            }
            throw Unsupported("unknown indexed model expression");
        }
        const auto& op = head.atom;
        if (op == "as" && node.items.size() == 3 && v_.constructors.contains(node.items[1].atom)) {
            return value(node.items[1], scope, depth + 1);
        }
        if (op == "_" && node.items.size() == 3 && node.items[1].atom == "as-array") {
            auto found = definitions_.find(node.items[2].atom);
            if (found == definitions_.end()) {
                throw Unsupported("missing model function");
            }
            return function(*found->second, depth + 1);
        }
        if (op == "_" && node.items.size() == 3 && node.items[1].atom.starts_with("bv") &&
            numeral(node.items[1].atom.substr(2)) && numeral(node.items[2].atom)) {
            return "(n2w " + node.items[1].atom.substr(2) + " : " + node.items[2].atom + " word)";
        }
        if (op == "-" && node.items.size() == 2) {
            return "(-" + arg(1) + ")";
        }
        if (op == "not" && node.items.size() == 2) {
            return s_.negate(arg(1));
        }
        const std::map<std::string, std::string> infix{
            {"+", " + "},     {"-", " - "},    {"*", " * "},        {"<", " < "},
            {"<=", " <= "},   {">", " > "},    {">=", " >= "},      {"=", " = "},
            {"and", " /\\ "}, {"or", " \\/ "}, {"=>", s_.implies()}};
        if (auto found = infix.find(op); found != infix.end() && node.items.size() >= 3) {
            std::string text = "(";
            for (size_t i = 1; i < node.items.size(); ++i) {
                text += (i > 1 ? found->second : "") + arg(i);
            }
            return text + ")";
        }
        if ((op == "div" || op == "mod") && node.items.size() == 3 && !node.items[2].list &&
            numeral(node.items[2].atom) &&
            node.items[2].atom.find_first_not_of('0') != std::string::npos) {
            return "(" + arg(1) + (op == "div" ? " / " : " % ") + arg(2) + ")";
        }
        if (op == "ite" && node.items.size() == 4) {
            return s_.choose(arg(1), arg(2), arg(3));
        }
        if (op == "select" && node.items.size() == 3) {
            return "(" + arg(1) + " " + arg(2) + ")";
        }
        if (op == "store" && node.items.size() == 4) {
            auto name = "yg_v" + std::to_string(++locals_);
            return s_.lambda(name, s_.integer(),
                             s_.choose("(" + name + " = " + arg(2) + ")", arg(3),
                                       "(" + arg(1) + " " + name + ")"));
        }
        if (op == "let" && node.items.size() == 3 && node.items[1].list) {
            auto inner = scope;
            std::set<std::string> bound;
            std::string result = "(";
            for (const auto& binding : node.items[1].items) {
                if (!binding.list || binding.items.size() != 2 || binding.items[0].list ||
                    !bound.insert(binding.items[0].atom).second) {
                    throw Unsupported("malformed model let binding");
                }
                auto local = "yg_v" + std::to_string(++locals_);
                result +=
                    "let " + local + " = " + value(binding.items[1], scope, depth + 1) + " in ";
                inner[binding.items[0].atom] = local;
            }
            return result + value(node.items[2], inner, depth + 1) + ")";
        }
        if (op == "lambda" && node.items.size() == 3) {
            auto inner = scope;
            std::vector<std::pair<std::string, std::string>> parameters;
            for (const auto& parameter : node.items[1].items) {
                if (!parameter.list || parameter.items.size() != 2) {
                    throw Unsupported("malformed model lambda");
                }
                auto local = "yg_v" + std::to_string(++locals_);
                parameters.push_back({local, sort(parameter.items[1])});
                inner[parameter.items[0].atom] = local;
            }
            auto body = value(node.items[2], inner, depth + 1);
            for (auto it = parameters.rbegin(); it != parameters.rend(); ++it) {
                body = s_.lambda(it->first, it->second, body);
            }
            return body;
        }
        if (auto ctor = v_.constructors.find(op); ctor != v_.constructors.end()) {
            std::string result = "(" + identifier(op);
            for (size_t i = 1; i < node.items.size(); ++i) {
                result += " " + arg(i);
            }
            return result + " : " + sort({ctor->second, {}, false}) + ")";
        }
        if (auto selector = v_.selectors.find(op);
            selector != v_.selectors.end() && node.items.size() == 2) {
            auto fallback = selector->second ? "" : " (K ARB)";
            return "(" + identifier(op) + fallback + " " + arg(1) + ")";
        }
        if (auto found = definitions_.find(op); found != definitions_.end()) {
            std::string result = "(" + function(*found->second, depth + 1);
            for (size_t i = 1; i < node.items.size(); ++i) {
                result += " " + arg(i);
            }
            return result + ")";
        }
        throw Unsupported("model operation '" + op + "' has no proof rendering");
    }
    const Node* definition(const std::string& name) const {
        auto found = definitions_.find(name);
        return found == definitions_.end() ? nullptr : found->second;
    }

  private:
    Syntax s_;
    const Vocabulary& v_;
    std::map<std::string, const Node*> definitions_;
    std::map<std::string, std::vector<std::string>> universe_;
    unsigned locals_ = 0;
    size_t work_ = 0;
};
}
Witness witness_proof(Backend backend, const std::vector<Binder>& binders,
                      const Vocabulary& vocabulary, std::string_view model) {
    std::vector<Node> entries;
    try {
        entries = sexpr::read(model);
    } catch (const std::invalid_argument& error) {
        throw Unsupported(error.what());
    }
    std::vector<Node> definitions;
    for (auto& entry : entries) {
        if (entry.list && !entry.items.empty() && entry.items[0].list) {
            definitions.insert(definitions.end(), entry.items.begin(), entry.items.end());
        } else if (entry.list && !entry.items.empty() && entry.items[0].atom == "model") {
            definitions.insert(definitions.end(), entry.items.begin() + 1, entry.items.end());
        } else {
            definitions.push_back(entry);
        }
    }
    Translator translator(backend, vocabulary, definitions);
    Witness result;
    auto add = [&](const std::string& value) {
        result.proof += "  EXISTS_TAC ``" + value + "`` >>\n";
    };
    for (const auto& binder : binders) {
        if (binder.kind == Binder::Kind::Sort) {
            auto name = source_name(binder.name);
            result.types["'" + binder.name] = translator.opaque(name);
            continue;
        }
        if (binder.kind == Binder::Kind::Constant || binder.kind == Binder::Kind::Function) {
            if (const auto* definition = translator.definition(source_name(binder.name))) {
                add(translator.function(*definition, 0));
                continue;
            }
        }
        // Alone in a quotation ARB would get a fresh type variable, which EXISTS_TAC
        // cannot match against the binder.
        add("(ARB : " + binder.sort + ")");
    }
    result.proof += "  simp [yugo_div_def, yugo_mod_def, yugo_and_def, yugo_or_def, "
                    "yugo_xor_def, yugo_shl_def, yugo_lshr_def, yugo_ashr_def] >>\n"
                    "  TRY EVAL_TAC >> TRY (rw [EQ_IMP_THM] >> rw [] >> TRY EVAL_TAC) >>\n"
                    "  TRY Omega.OMEGA_TAC >> TRY (metis_tac []) >> TRY yugo_cert_tac";
    return result;
}
}
