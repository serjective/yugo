#include "logic.h"
#include <algorithm>
#include <set>
#include <stdexcept>

namespace yugo::proof::logic {
SortId Context::sort(std::string name) {
    if (auto found = sorts_.find(name); found != sorts_.end()) {
        return found->second;
    }
    SortId id{static_cast<uint32_t>(sorts.size())};
    sorts_.emplace(name, id);
    sorts.push_back(std::move(name));
    return id;
}
TermId Context::add(Term term) {
    if (term.operation.size() > 4096) {
        throw std::length_error("logical atom exceeds 4096 bytes");
    }
    if (!term.sort || term.sort.value >= sorts.size()) {
        throw std::logic_error("invalid logical sort");
    }
    std::string key =
        std::to_string(term.sort.value) + ":" + term.operation + (term.atom ? ":a" : ":t");
    for (auto argument : term.arguments) {
        key += ":" + std::to_string(argument.value);
    }
    if (term.binders) {
        key += ":b" + std::to_string(term.binders);
        for (const auto& pattern : term.patterns) {
            key += ":p";
            for (auto element : pattern) {
                key += "," + std::to_string(element.value);
            }
        }
        key += ":q" + term.qid;
    }
    if (auto found = interned_.find(key); found != interned_.end()) {
        return found->second;
    }
    if (terms.size() >= limit_) {
        throw std::length_error("verification term budget exceeded");
    }
    bytes_ += 128 + key.size() + term.operation.size() +
              (term.arguments.size() + term.free_variables.size()) * sizeof(TermId);
    if (bytes_ > 256 * 1024 * 1024) {
        throw std::length_error("logical DAG storage budget exceeded");
    }
    TermId id{static_cast<uint32_t>(terms.size())};
    terms.push_back(std::move(term));
    interned_.emplace(std::move(key), id);
    return id;
}
TermId Context::symbol(std::string name, SortId sort, bool bound) {
    Term term{sort, name, {}, {}, true, 0, {}, {}};
    auto id = add(std::move(term));
    if (bound) {
        terms[id.value].free_variables = {id};
    } else {
        std::string declaration = "(declare-const " + name + " " + sorts[sort.value] + ")";
        if (std::find(declarations.begin(), declarations.end(), declaration) ==
            declarations.end()) {
            declarations.push_back(std::move(declaration));
            constants.push_back(id);
        }
    }
    return id;
}
TermId Context::number(std::string value) {
    if (value.empty() || value.find_first_not_of("0123456789") != std::string::npos) {
        throw std::logic_error("invalid integer atom");
    }
    return add({integer, std::move(value), {}, {}, true, 0, {}, {}});
}
TermId Context::bitvector(unsigned __int128 value, unsigned width, SortId sort) {
    if (width == 0 || width > 128 || (width < 128 && value >> width) ||
        sorts.at(sort.value) != "(_ BitVec " + std::to_string(width) + ")") {
        throw std::logic_error("invalid bit-vector atom");
    }
    std::string digits;
    do {
        digits.insert(digits.begin(), static_cast<char>('0' + static_cast<int>(value % 10)));
        value /= 10;
    } while (value);
    return add(
        {sort, "(_ bv" + digits + " " + std::to_string(width) + ")", {}, {}, true, 0, {}, {}});
}
TermId Context::truth(bool value) {
    return add({boolean, value ? "true" : "false", {}, {}, true, 0, {}, {}});
}
void Context::signature(std::string name, Signature signature) {
    signatures_[std::move(name)].push_back(std::move(signature));
}
TermId Context::app(std::string operation, SortId result, std::vector<TermId> arguments) {
    for (auto arg : arguments) {
        if (!arg || arg.value >= terms.size()) {
            throw std::logic_error("invalid term operand");
        }
    }
    auto same = [&](SortId sort) {
        return std::all_of(arguments.begin(), arguments.end(),
                           [&](auto arg) { return terms[arg.value].sort == sort; });
    };
    bool valid = false;
    if (operation == "and" || operation == "or" || operation == "=>") {
        valid = arguments.size() == 2 && result == boolean && same(boolean);
    } else if (operation == "not") {
        valid = arguments.size() == 1 && result == boolean && same(boolean);
    } else if (operation == "=") {
        valid = arguments.size() == 2 && result == boolean && same(terms[arguments[0].value].sort);
    } else if (operation == "ite") {
        valid = arguments.size() == 3 && terms[arguments[0].value].sort == boolean &&
                terms[arguments[1].value].sort == result &&
                terms[arguments[2].value].sort == result;
    } else if (operation == "+" || operation == "-" || operation == "*" || operation == "div" ||
               operation == "mod") {
        valid = (arguments.size() == 2 || (operation == "-" && arguments.size() == 1)) &&
                result == integer && same(integer);
    } else if (operation == "<" || operation == "<=" || operation == ">" || operation == ">=") {
        valid = arguments.size() == 2 && result == boolean && same(integer);
    } else if (operation == "select") {
        valid = arguments.size() == 2 && terms[arguments[1].value].sort == integer &&
                sorts[terms[arguments[0].value].sort.value] ==
                    "(Array Int " + sorts[result.value] + ")";
    } else if (operation == "(as const " + sorts.at(result.value) + ")") {
        valid = arguments.size() == 1 &&
                sorts[result.value] ==
                    "(Array Int " + sorts[terms[arguments[0].value].sort.value] + ")";
    } else if (operation == "store") {
        valid = arguments.size() == 3 && terms[arguments[0].value].sort == result &&
                terms[arguments[1].value].sort == integer &&
                sorts[result.value] ==
                    "(Array Int " + sorts[terms[arguments[2].value].sort.value] + ")";
    } else if (operation.starts_with("(_ map ") && operation.ends_with(")") &&
               arguments.size() == 1) {
        auto name = operation.substr(7, operation.size() - 8);
        if (auto found = signatures_.find(name); found != signatures_.end()) {
            for (const auto& signature : found->second) {
                valid |= signature.arguments.size() == 1 &&
                         sorts[terms[arguments[0].value].sort.value] ==
                             "(Array Int " + sorts[signature.arguments[0].value] + ")" &&
                         sorts[result.value] == "(Array Int " + sorts[signature.result.value] + ")";
            }
        }
    } else if (auto found = signatures_.find(operation); found != signatures_.end()) {
        for (const auto& signature : found->second) {
            bool matches =
                result == signature.result && arguments.size() == signature.arguments.size();
            for (size_t i = 0; matches && i < arguments.size(); ++i) {
                matches = terms[arguments[i].value].sort == signature.arguments[i];
            }
            valid |= matches;
        }
    }
    if (!valid) {
        throw std::logic_error("ill-typed verification operation: " + operation);
    }
    if (auto simpler = simplify(operation, result, arguments)) {
        return *simpler;
    }
    Term term{result, std::move(operation), std::move(arguments), {}, false, 0, {}, {}};
    for (auto arg : term.arguments) {
        const auto& free = terms[arg.value].free_variables;
        term.free_variables.insert(term.free_variables.end(), free.begin(), free.end());
    }
    std::sort(term.free_variables.begin(), term.free_variables.end(),
              [](auto a, auto b) { return a.value < b.value; });
    term.free_variables.erase(std::unique(term.free_variables.begin(), term.free_variables.end()),
                              term.free_variables.end());
    return add(std::move(term));
}
// Rewrite bounded read-over-write chains before quantifier instantiation; Z3 may
// report incomplete array reasoning rather than simplify instantiated terms.
std::optional<TermId> Context::field_of(const std::string& selector, TermId value) {
    if (indexed_datatypes_ != datatypes.size()) {
        for (; indexed_datatypes_ < datatypes.size(); ++indexed_datatypes_) {
            for (const auto& constructor : datatypes[indexed_datatypes_].constructors) {
                constructors_.insert(constructor.name);
                for (uint32_t i = 0; i < constructor.fields.size(); ++i) {
                    selectors_[constructor.fields[i].first] = {constructor.name, i};
                }
            }
        }
    }
    const auto& term = terms[value.value];
    auto found = selectors_.find(selector);
    if (found == selectors_.end() || found->second.first != term.operation ||
        found->second.second >= term.arguments.size()) {
        return std::nullopt;
    }
    return term.arguments[found->second.second];
}
std::optional<TermId> Context::simplify(const std::string& operation, SortId result,
                                        const std::vector<TermId>& arguments) {
    if (operation == "select") {
        if (!rewrite_reads || store_depth_ >= 4) {
            return std::nullopt;
        }
        // Copies: app below may grow `terms`.
        const auto array = terms[arguments[0].value];
        if (array.operation != "store" || array.atom) {
            return std::nullopt;
        }
        const auto index = arguments[1], stored = array.arguments[1], value = array.arguments[2];
        if (index == stored) {
            return value;
        }
        auto numeral = [&](TermId id) {
            const auto& term = terms[id.value];
            return term.atom && term.sort == integer &&
                   term.operation.find_first_not_of("0123456789") == std::string::npos;
        };
        const bool distinct = numeral(index) && numeral(stored);
        ++store_depth_;
        struct Depth {
            unsigned& depth;
            ~Depth() {
                --depth;
            }
        } depth{store_depth_};
        auto earlier = app("select", result, {array.arguments[0], index});
        if (distinct) {
            return earlier;
        }
        return choose(equal(index, stored), value, earlier);
    }
    if (operation == "=>" && arguments.size() == 2) {
        // A clause guarded by false says nothing (and reaches no definitions).
        if (arguments[0] == truth(false) || arguments[1] == truth(true)) {
            return truth(true);
        }
        if (arguments[0] == truth(true)) {
            return arguments[1];
        }
    }
    if (operation == "not" && arguments.size() == 1 &&
        (arguments[0] == truth(true) || arguments[0] == truth(false))) {
        return truth(arguments[0] == truth(false));
    }
    auto zero = [&](TermId id) { return terms[id.value].atom && terms[id.value].operation == "0"; };
    if (operation == "+" && arguments.size() == 2) {
        // 0 + x = x: a read at offset 0 is a plain read, which a pattern can match (o + 0
        // stays: a read at index 0 must keep matching a[o + i]); and o + (x - o) = x (a
        // positional quantifier reads at its own position).
        if (zero(arguments[0])) {
            return arguments[1];
        }
        const auto& second = terms[arguments[1].value];
        if (!second.atom && second.operation == "-" && second.arguments.size() == 2 &&
            second.arguments[1] == arguments[0]) {
            return second.arguments[0];
        }
        return std::nullopt;
    }
    if (operation == "-" && arguments.size() == 2 && zero(arguments[1])) {
        return arguments[0];
    }
    if (arguments.size() != 1) {
        return std::nullopt;
    }
    if (auto field = field_of(operation, arguments[0])) {
        return field;
    }
    const auto& value = terms[arguments[0].value];
    if (!operation.starts_with("(_ is ") || !operation.ends_with(")") ||
        !constructors_.contains(value.operation)) {
        return std::nullopt;
    }
    return truth(operation.substr(6, operation.size() - 7) == value.operation);
}
TermId Context::substitute(TermId root, TermId variable, TermId replacement) {
    std::map<uint32_t, TermId> done;
    auto mentions = [&](TermId id) {
        const auto& free = terms[id.value].free_variables;
        return std::find(free.begin(), free.end(), variable) != free.end();
    };
    std::vector<std::pair<TermId, bool>> pending{{root, false}};
    while (!pending.empty()) {
        auto [id, expanded] = pending.back();
        pending.pop_back();
        if (done.contains(id.value)) {
            continue;
        }
        if (id == variable) {
            done[id.value] = replacement;
            continue;
        }
        if (!mentions(id)) {
            done[id.value] = id;
            continue;
        }
        const auto term = terms[id.value]; // a copy: rebuilding grows `terms`
        if (!expanded) {
            pending.push_back({id, true});
            for (auto argument : term.arguments) {
                pending.push_back({argument, false});
            }
            for (const auto& pattern : term.patterns) {
                for (auto element : pattern) {
                    pending.push_back({element, false});
                }
            }
            continue;
        }
        std::vector<TermId> arguments;
        for (auto argument : term.arguments) {
            arguments.push_back(done.at(argument.value));
        }
        if (term.operation == "forall" || term.operation == "exists") {
            const bool universal = term.operation == "forall";
            if (!term.binders) {
                done[id.value] = quantify(universal, arguments[0], arguments[1]);
            } else {
                std::vector<TermId> binders(arguments.begin(), arguments.begin() + term.binders);
                std::vector<std::vector<TermId>> patterns;
                for (const auto& pattern : term.patterns) {
                    patterns.emplace_back();
                    for (auto element : pattern) {
                        patterns.back().push_back(done.at(element.value));
                    }
                }
                done[id.value] =
                    quantify(universal, binders, arguments[term.binders], patterns, term.qid);
            }
            continue;
        }
        done[id.value] = app(term.operation, term.sort, std::move(arguments));
    }
    return done.at(root.value);
}
// Rewrite an arithmetic index pattern a[o + i] as a[x] with x = o + i so reads
// with differently shaped sums still match.
std::optional<TermId> Context::positional(bool universal, TermId variable, TermId body,
                                          const std::vector<std::vector<TermId>>& patterns,
                                          const std::string& qid) {
    if (terms[variable.value].sort != integer || patterns.size() != 1 || patterns[0].size() != 1) {
        return std::nullopt;
    }
    auto mentions = [&](TermId id) {
        const auto& free = terms[id.value].free_variables;
        return std::find(free.begin(), free.end(), variable) != free.end();
    };
    const auto& read = terms[patterns[0][0].value];
    if (read.atom || read.operation != "select" || mentions(read.arguments[0])) {
        return std::nullopt;
    }
    const auto array = read.arguments[0];
    const auto& base = terms[array.value];
    const auto& index = terms[read.arguments[1].value];
    if (base.operation == "store" || base.operation.starts_with("(as const") || index.atom ||
        index.operation != "+" || index.arguments.size() != 2 || index.arguments[1] != variable ||
        mentions(index.arguments[0])) {
        return std::nullopt;
    }
    // Another read of `a` through i (a[o' + i]) would match each instance's own read again:
    // a matching loop. Such a quantifier keeps its pattern.
    std::set<uint32_t> seen;
    std::vector<TermId> pending{body};
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        if (!mentions(id) || !seen.insert(id.value).second) {
            continue;
        }
        if (seen.size() > 65536) {
            return std::nullopt;
        }
        const auto& term = terms[id.value];
        if (term.operation == "select" && !term.atom && term.arguments[0] == array &&
            id != patterns[0][0] && mentions(term.arguments[1])) {
            return std::nullopt;
        }
        pending.insert(pending.end(), term.arguments.begin(), term.arguments.end());
    }
    // Restrict positional rewriting to subrange sums: applying it to plain sequence
    // offsets creates reads that trigger quadratic instantiation.
    const auto& offset_term = terms[index.arguments[0].value];
    if (offset_term.atom || offset_term.operation != "+") {
        return std::nullopt;
    }

    const auto offset = index.arguments[0];
    auto position = symbol("at_" + std::to_string(variable.value), integer, true);
    auto shifted = substitute(body, variable, app("-", integer, {position, offset}));
    const auto& array_sort = sorts[terms[array.value].sort.value];
    auto element = sort(array_sort.substr(11, array_sort.size() - 12));
    bool previous = rewrite_reads;
    rewrite_reads = false;
    auto pattern = app("select", element, {array, position});
    rewrite_reads = previous;
    return quantify(universal, {position}, shifted, {{pattern}}, qid);
}
TermId Context::quantify(bool universal, TermId variable, TermId body) {
    if (!variable || !body || terms.at(body.value).sort != boolean ||
        terms.at(variable.value).free_variables != std::vector<TermId>{variable}) {
        throw std::logic_error("invalid quantified term");
    }

    auto free = terms[body.value].free_variables;
    free.erase(std::remove(free.begin(), free.end(), variable), free.end());
    return add({boolean,
                universal ? "forall" : "exists",
                {variable, body},
                std::move(free),
                false,
                0,
                {},
                {}});
}
bool Context::pattern_term(TermId id) const {
    const auto& term = terms.at(id.value);
    if (term.atom || term.arguments.empty() || term.binders) {
        return false;
    }
    static const std::set<std::string> interpreted{
        "and", "or", "not", "=>", "=",  "ite",   "+",      "-",      "*",       "div",
        "mod", "<",  "<=",  ">",  ">=", "store", "forall", "exists", "distinct"};
    return !interpreted.contains(term.operation) && !term.operation.starts_with("(as const") &&
           !term.operation.starts_with("(_ is ");
}
TermId Context::quantify(bool universal, std::vector<TermId> variables, TermId body,
                         std::vector<std::vector<TermId>> patterns, std::string qid) {
    if (variables.size() == 1 && patterns.empty() && qid.empty()) {
        return quantify(universal, variables[0], body);
    }
    if (variables.size() == 1 && qid.starts_with("eq") &&
        terms.at(variables[0].value).free_variables == std::vector<TermId>{variables[0]}) {
        if (auto restated = positional(universal, variables[0], body, patterns, qid)) {
            return *restated;
        }
    }

    if (variables.empty() || variables.size() > 64 || !body ||
        terms.at(body.value).sort != boolean || qid.size() > 128 ||
        qid.find_first_of(" ()|;\"\n") != std::string::npos) {
        throw std::logic_error("invalid quantified term");
    }
    std::set<uint32_t> bound;
    for (auto variable : variables) {
        if (!variable || terms.at(variable.value).free_variables != std::vector<TermId>{variable} ||
            !bound.insert(variable.value).second) {
            throw std::logic_error("invalid quantified term");
        }
    }
    for (const auto& pattern : patterns) {
        std::set<uint32_t> covered;
        if (pattern.empty() || pattern.size() > 8) {
            throw std::logic_error("invalid quantifier pattern");
        }
        for (auto element : pattern) {
            if (!pattern_term(element)) {
                throw std::logic_error("invalid quantifier pattern");
            }
            for (auto variable : terms[element.value].free_variables) {
                covered.insert(variable.value);
            }
        }
        if (!std::includes(covered.begin(), covered.end(), bound.begin(), bound.end())) {
            throw std::logic_error("quantifier pattern does not cover every binder");
        }
    }
    Term term{boolean, universal ? "forall" : "exists", variables, {}, false, 0, {}, {}};
    term.arguments.push_back(body);
    term.binders = static_cast<uint32_t>(variables.size());
    term.patterns = std::move(patterns);
    term.qid = std::move(qid);
    std::set<uint32_t> free;
    for (auto variable : terms[body.value].free_variables) {
        free.insert(variable.value);
    }
    for (const auto& pattern : term.patterns) {
        for (auto element : pattern) {
            for (auto variable : terms[element.value].free_variables) {
                free.insert(variable.value);
            }
        }
    }
    for (auto variable : variables) {
        free.erase(variable.value);
    }
    for (auto variable : free) {
        term.free_variables.push_back(TermId{variable});
    }
    return add(std::move(term));
}
TermId Context::both(TermId a, TermId b) {
    if (a == truth(true)) {
        return b;
    }
    if (b == truth(true) || a == b) {
        return a;
    }
    if (a == truth(false) || b == truth(false)) {
        return truth(false);
    }
    return app("and", boolean, {a, b});
}
TermId Context::either(TermId a, TermId b) {
    if (a == truth(false)) {
        return b;
    }
    if (b == truth(false) || a == b) {
        return a;
    }
    if (a == truth(true) || b == truth(true)) {
        return truth(true);
    }
    return app("or", boolean, {a, b});
}
TermId Context::choose(TermId condition, TermId a, TermId b) {
    if (a == b || condition == truth(true)) {
        return a;
    }
    if (condition == truth(false)) {
        return b;
    }
    return app("ite", terms.at(a.value).sort, {condition, a, b});
}
std::string Context::inline_term(TermId id, size_t& remaining, unsigned depth) const {
    if (depth > 512) {
        throw std::length_error("SMT inline nesting exceeds 512");
    }
    if (!id || id.value >= terms.size() || !remaining--) {
        throw std::length_error("SMT serialization budget exceeded");
    }
    const auto& term = terms[id.value];
    if (term.atom || term.arguments.empty()) {
        return term.operation;
    }
    std::string result = "(" + term.operation;
    auto ref = [&](TermId arg) {
        return terms[arg.value].atom || !terms[arg.value].free_variables.empty()
                   ? inline_term(arg, remaining, depth + 1)
                   : "t" + std::to_string(arg.value);
    };
    if ((term.operation == "forall" || term.operation == "exists") && !term.binders) {
        const auto& variable = terms[term.arguments[0].value];
        result += " ((" + variable.operation + " " + sorts[variable.sort.value] + ")) " +
                  ref(term.arguments[1]);
    } else if (term.operation == "forall" || term.operation == "exists") {
        result += " (";
        for (uint32_t i = 0; i < term.binders; ++i) {
            const auto& variable = terms[term.arguments[i].value];
            result += std::string(i ? " " : "") + "(" + variable.operation + " " +
                      sorts[variable.sort.value] + ")";
        }
        result += ") ";
        auto body = ref(term.arguments[term.binders]);
        if (term.patterns.empty() && term.qid.empty()) {
            result += body;
        } else {
            result += "(! " + body;
            for (const auto& pattern : term.patterns) {
                result += " :pattern (";
                for (size_t i = 0; i < pattern.size(); ++i) {
                    result += (i ? " " : "") + ref(pattern[i]);
                }
                result += ")";
            }
            if (!term.qid.empty()) {
                result += " :qid " + term.qid;
            }
            result += ")";
        }
    } else {
        for (auto arg : term.arguments) {
            result += " " + ref(arg);
        }
    }
    return result + ")";
}
std::string Context::reference(TermId id) const {
    size_t remaining = limit_ * 4;
    return terms.at(id.value).atom || !terms.at(id.value).free_variables.empty()
               ? inline_term(id, remaining)
               : "t" + std::to_string(id.value);
}
std::string Context::script(TermId formula, const std::vector<TermId>& values) const {
    if (!terms.at(formula.value).free_variables.empty() || terms[formula.value].sort != boolean) {
        throw std::logic_error("query contains free bound variables");
    }
    for (auto value : values) {
        if (!terms.at(value.value).free_variables.empty()) {
            throw std::logic_error("requested value contains free bound variables");
        }
    }
    std::vector<bool> reached(terms.size(), false);
    std::vector<TermId> stack{formula};
    stack.insert(stack.end(), values.begin(), values.end());
    while (!stack.empty()) {
        auto id = stack.back();
        stack.pop_back();
        if (reached.at(id.value)) {
            continue;
        }
        reached[id.value] = true;
        const auto& term = terms[id.value];
        stack.insert(stack.end(), term.arguments.begin(), term.arguments.end());
        for (const auto& pattern : term.patterns) {
            stack.insert(stack.end(), pattern.begin(), pattern.end());
        }
    }
    // Z3 expands define-fun inside patterns and drops interpreted patterns. Name
    // ground interpreted terms with declared constants and defining equations instead.
    std::set<uint32_t> named;
    // Z3 flattens nested sums in terms (`o + (i + 1)` becomes `o + i + 1`) but not in
    // patterns, so a pattern with index arithmetic such as `select(a, o + i)` misses
    // them. Queries with such patterns keep sums unflattened; others keep their text.
    bool arithmetic = false;
    std::vector<TermId> pending;
    for (uint32_t i = 1; i < terms.size(); ++i) {
        for (const auto& pattern : terms[i].patterns) {
            if (reached[i]) {
                pending.insert(pending.end(), pattern.begin(), pattern.end());
            }
        }
    }
    std::set<uint32_t> seen;
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        const auto& term = terms.at(id.value);
        if (term.atom || !seen.insert(id.value).second) {
            continue;
        }
        if (term.free_variables.empty() && !term.arguments.empty() && !pattern_term(id)) {
            named.insert(id.value);
            continue;
        }
        arithmetic |= !term.free_variables.empty() &&
                      (term.operation == "+" || term.operation == "-" || term.operation == "*");
        pending.insert(pending.end(), term.arguments.begin(), term.arguments.end());
    }
    std::string result = "(set-option :produce-models true)\n";
    if (arithmetic) {
        result += "(set-option :rewriter.flat false)\n";
    }
    for (const auto& declaration : declarations) {
        result += declaration + "\n";
    }
    result += std::string(query_marker);
    size_t remaining = limit_ * 8;
    for (uint32_t i = 1; i < terms.size(); ++i) {
        const auto& term = terms[i];
        if (!reached[i]) {
            continue;
        }
        if (!term.atom && term.free_variables.empty() && named.contains(i)) {
            const auto name = "t" + std::to_string(i);
            result += "(declare-fun " + name + " () " + sorts[term.sort.value] +
                      ")\n(assert (= " + name + " " + inline_term(TermId{i}, remaining) + "))\n";
        } else if (!term.atom && term.free_variables.empty()) {
            result += "(define-fun t" + std::to_string(i) + " () " + sorts[term.sort.value] + " " +
                      inline_term(TermId{i}, remaining) + ")\n";
        }
        if (result.size() > 32 * 1024 * 1024) {
            throw std::length_error("SMT serialization exceeds 32 MiB");
        }
    }
    result += "(assert " + reference(formula) + ")\n(check-sat)\n";
    if (!values.empty()) {
        result += "(get-value (";
        for (size_t i = 0; i < values.size(); ++i) {
            result += (i ? " " : "") + reference(values[i]);
        }
        result += "))\n";
    }
    return result;
}
}
