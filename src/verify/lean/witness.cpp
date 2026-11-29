#include "witness.h"
#include "../sexpr.h"
#include <algorithm>
#include <map>

namespace yugo::proof::lean {
namespace {
using sexpr::Node;

bool numeral(std::string_view text) {
    return !text.empty() && text.find_first_not_of("0123456789") == std::string_view::npos;
}

class Translator {
  public:
    Translator(const Vocabulary& vocabulary, const std::vector<Node>& model) : v_(vocabulary) {
        for (const auto& entry : model) {
            if (!entry.list || entry.items.empty()) {
                continue;
            }
            const auto& head = entry.items[0].atom;
            if (head == "define-fun" && entry.items.size() == 5) {
                definitions_[entry.items[1].atom] = &entry;
            } else if (head == "declare-fun" && entry.items.size() == 4 && !entry.items[3].list) {
                auto& elements = universe_[entry.items[3].atom];
                elements.push_back(entry.items[1].atom);
            }
        }
    }

    std::string opaque(const std::string& sort) const {
        auto found = universe_.find(sort);
        return "(Fin " +
               std::to_string(
                   found == universe_.end() ? 1 : std::max<size_t>(1, found->second.size())) +
               ")";
    }

    std::string sort(const Node& node) const {
        if (!node.list) {
            const auto& name = node.atom;
            if (name == "Int") {
                return "Int";
            }
            if (name == "Bool") {
                return "Prop";
            }
            if (v_.opaque.contains(name)) {
                return opaque(name);
            }
            if (auto found = v_.datatypes.find(name); found != v_.datatypes.end()) {
                if (found->second.empty()) {
                    return identifier(name);
                }
                std::string result = "(" + identifier(name);
                for (const auto& param : found->second) {
                    result += " " + opaque(param);
                }
                return result + ")";
            }
            throw Unsupported("model sort '" + name + "' has no Lean rendering");
        }
        if (node.items.size() == 3 && node.items[0].atom == "Array" &&
            node.items[1].atom == "Int") {
            return "(Int → " + sort(node.items[2]) + ")";
        }
        if (node.items.size() == 3 && node.items[0].atom == "_" && node.items[1].atom == "BitVec" &&
            numeral(node.items[2].atom)) {
            return "(BitVec " + node.items[2].atom + ")";
        }
        throw Unsupported("model sort has no Lean rendering");
    }

    std::string sort_text(std::string_view text) const {
        std::vector<Node> nodes;
        try {
            nodes = sexpr::read(text);
        } catch (const std::invalid_argument& error) {
            throw Unsupported(error.what());
        }
        if (nodes.size() != 1) {
            throw Unsupported("malformed sort");
        }
        return sort(nodes[0]);
    }

    std::string function(const Node& definition, unsigned depth) {
        const auto& parameters = definition.items[2];
        std::map<std::string, std::string> scope;
        std::string result = "(fun";
        for (const auto& parameter : parameters.items) {
            if (!parameter.list || parameter.items.size() != 2) {
                throw Unsupported("malformed model function parameter");
            }
            auto local = "ξ" + std::to_string(++locals_);
            result += " (" + local + " : " + sort(parameter.items[1]) + ")";
            scope[parameter.items[0].atom] = local;
        }
        if (parameters.items.empty()) {
            return value(definition.items[4], scope, depth + 1);
        }
        return result + " => " + value(definition.items[4], scope, depth + 1) + ")";
    }

    std::string value(const Node& node, const std::map<std::string, std::string>& scope,
                      unsigned depth) {
        if (depth > 512) {
            throw std::length_error("solver model nesting exceeds 512");
        }
        if (!node.list) {
            const auto& atom = node.atom;
            if (numeral(atom)) {
                return "(" + atom + " : Int)";
            }
            if (atom == "true") {
                return "True";
            }
            if (atom == "false") {
                return "False";
            }
            if (auto found = scope.find(atom); found != scope.end()) {
                return found->second;
            }
            if (auto bang = atom.find("!val!"); bang != std::string::npos) {
                auto sort = atom.substr(0, bang);
                auto found = universe_.find(sort);
                size_t index = 0;
                if (found != universe_.end()) {
                    auto at = std::find(found->second.begin(), found->second.end(), atom);
                    index = at == found->second.end() ? 0 : at - found->second.begin();
                }
                return "(⟨" + std::to_string(index) + ", by decide⟩ : " + opaque(sort) + ")";
            }
            if (auto ctor = v_.constructors.find(atom); ctor != v_.constructors.end()) {
                Node sort_node{ctor->second, {}, false};
                return "(" + identifier(ctor->second) + "." + identifier(atom) + " : " +
                       sort(sort_node) + ")";
            }
            if (auto found = definitions_.find(atom);
                found != definitions_.end() && found->second->items[2].items.empty()) {
                return value(found->second->items[4], scope, depth + 1);
            }
            throw Unsupported("model symbol '" + atom + "' has no Lean rendering");
        }
        if (node.items.empty()) {
            throw Unsupported("empty model expression");
        }
        const auto& head = node.items[0];
        auto arg = [&](size_t i) { return value(node.items.at(i), scope, depth + 1); };
        auto args = [&](std::string_view separator) {
            std::string result = "(";
            for (size_t i = 1; i < node.items.size(); ++i) {
                result += (i > 1 ? " " + std::string(separator) + " " : std::string()) + arg(i);
            }
            return result + ")";
        };
        if (head.list) {
            if (head.items.size() == 3 && head.items[0].atom == "as" &&
                head.items[1].atom == "const" && node.items.size() == 2) {
                return "(fun _ => " + arg(1) + ")";
            }
            if (head.items.size() == 3 && head.items[0].atom == "_" && head.items[1].atom == "is" &&
                v_.constructors.contains(head.items[2].atom) && node.items.size() == 2) {
                return "(is_" + identifier(head.items[2].atom) + " " + arg(1) + ")";
            }
            throw Unsupported("indexed model expression has no Lean rendering");
        }
        const auto& op = head.atom;
        if (op == "_" && node.items.size() == 3 && node.items[1].atom == "as-array") {
            auto found = definitions_.find(node.items[2].atom);
            if (found == definitions_.end()) {
                throw Unsupported("missing model function " + node.items[2].atom);
            }
            return function(*found->second, depth + 1);
        }
        if (op == "-" && node.items.size() == 2) {
            return "(-" + arg(1) + ")";
        }
        static const std::map<std::string, std::string> infix{
            {"+", "+"},  {"-", "-"}, {"*", "*"},   {"<", "<"},  {"<=", "≤"}, {">", ">"},
            {">=", "≥"}, {"=", "="}, {"and", "∧"}, {"or", "∨"}, {"=>", "→"}};
        if (auto found = infix.find(op); found != infix.end() && node.items.size() >= 3) {
            return args(found->second);
        }
        if (op == "not" && node.items.size() == 2) {
            return "(¬ " + arg(1) + ")";
        }
        if ((op == "div" || op == "mod") && node.items.size() == 3 && !node.items[2].list &&
            numeral(node.items[2].atom) &&
            node.items[2].atom.find_first_not_of('0') != std::string::npos) {
            return "(" + arg(1) + (op == "div" ? " / " : " % ") + arg(2) + ")";
        }
        if (op == "ite" && node.items.size() == 4) {
            return "(if " + arg(1) + " then " + arg(2) + " else " + arg(3) + ")";
        }
        if (op == "store" && node.items.size() == 4) {
            auto k = "κ" + std::to_string(++stores_);
            return "(fun " + k + " => if " + k + " = " + arg(2) + " then " + arg(3) + " else " +
                   arg(1) + " " + k + ")";
        }
        if (op == "select" && node.items.size() == 3) {
            return "(" + arg(1) + " " + arg(2) + ")";
        }
        if (op == "let" && node.items.size() == 3 && node.items[1].list) {
            auto inner = scope;
            std::set<std::string> bound;
            std::string result = "(";
            for (const auto& binding : node.items[1].items) {
                if (!binding.list || binding.items.size() != 2 || binding.items[0].list ||
                    binding.items[0].atom.empty() || !bound.insert(binding.items[0].atom).second) {
                    throw Unsupported("malformed model let binding");
                }
                auto local = "ξ" + std::to_string(++locals_);
                // SMT lets are simultaneous: every RHS sees the outer environment.
                // Fresh Lean binders keep nested lets/lambdas capture-free.
                result +=
                    "let " + local + " := " + value(binding.items[1], scope, depth + 1) + "; ";
                inner[binding.items[0].atom] = local;
            }
            return result + value(node.items[2], inner, depth + 1) + ")";
        }
        if (op == "lambda" && node.items.size() == 3) {
            std::map<std::string, std::string> inner = scope;
            std::string result = "(fun";
            for (const auto& parameter : node.items[1].items) {
                if (!parameter.list || parameter.items.size() != 2) {
                    throw Unsupported("malformed model lambda");
                }
                auto local = "ξ" + std::to_string(++locals_);
                result += " (" + local + " : " + sort(parameter.items[1]) + ")";
                inner[parameter.items[0].atom] = local;
            }
            return result + " => " + value(node.items[2], inner, depth + 1) + ")";
        }
        if (auto ctor = v_.constructors.find(op); ctor != v_.constructors.end()) {
            Node sort_node{ctor->second, {}, false};
            std::string result = "(" + identifier(ctor->second) + "." + identifier(op);
            for (size_t i = 1; i < node.items.size(); ++i) {
                result += " " + arg(i);
            }
            return result + " : " + sort(sort_node) + ")";
        }
        if (auto selector = v_.selectors.find(op);
            selector != v_.selectors.end() && node.items.size() == 2) {
            // A selector the statement module defines; one of a multi-constructor datatype
            // takes the value for other constructors, which a model leaves unconstrained.
            return "(" + identifier(op) +
                   (selector->second ? "" : " (fun _ => Classical.ofNonempty)") + " " + arg(1) +
                   ")";
        }
        if (auto found = definitions_.find(op); found != definitions_.end()) {
            std::string result = "(" + function(*found->second, depth + 1);
            for (size_t i = 1; i < node.items.size(); ++i) {
                result += " " + arg(i);
            }
            return result + ")";
        }
        throw Unsupported("model operation '" + op + "' has no Lean rendering");
    }

    const Node* definition(const std::string& name) const {
        auto found = definitions_.find(name);
        return found == definitions_.end() ? nullptr : found->second;
    }

  private:
    const Vocabulary& v_;
    std::map<std::string, const Node*> definitions_;
    std::map<std::string, std::vector<std::string>> universe_;
    unsigned stores_ = 0, locals_ = 0;
};
}

std::string witness_proof(std::string_view goal, const std::vector<Binder>& binders,
                          const Vocabulary& vocabulary, std::string_view model) {
    std::vector<Node> entries;
    try {
        entries = sexpr::read(model);
    } catch (const std::invalid_argument& error) {
        throw Unsupported(error.what());
    }
    // Z3 prints `(model …)` in some modes and a bare list in others.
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
    Translator translator(vocabulary, definitions);
    std::string witnesses;
    auto add = [&](const std::string& text) {
        witnesses += (witnesses.empty() ? "" : ", ") + text;
    };
    for (const auto& binder : binders) {
        auto name = binder.name;
        if (name.starts_with("«") && name.ends_with("»")) {
            name = name.substr(2, name.size() - 4);
        }
        switch (binder.kind) {
        case Binder::Kind::Sort: {
            auto type = translator.opaque(name);
            add(type);
            add("(Nonempty.intro (⟨0, by decide⟩ : " + type + "))");
            break;
        }
        case Binder::Kind::Constant:
        case Binder::Kind::Function: {
            const auto* definition = translator.definition(name);
            if (!definition) {
                // Absent from the model, so unconstrained: any inhabitant works.
                if (binder.kind == Binder::Kind::Function) {
                    std::string lambda = "(fun";
                    for (size_t i = 0; i < binder.arity; ++i) {
                        lambda += " _";
                    }
                    add(lambda + " => Classical.ofNonempty)");
                } else {
                    add("Classical.ofNonempty");
                }
                break;
            }
            add(translator.function(*definition, 0));
            break;
        }
        case Binder::Kind::Fallback:
            add("(fun _ => Classical.ofNonempty)");
            break;
        case Binder::Kind::Division:
            add("(fun _ => (0 : Int))");
            break;
        }
    }
    std::string proof = "  unfold " + std::string(goal) + "\n";
    if (!binders.empty()) {
        proof += "  refine ⟨" + witnesses + ", ?_⟩\n";
    }
    // After inserting the model, simplify constructor fields and ground arithmetic
    // before the general tactic can introduce the goal's named let terms.
    return proof + "  first | (simp_all; done) | yugo_witness_or_admit\n";
}
}
