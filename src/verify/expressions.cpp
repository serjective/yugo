#include "engine.h"
#include <algorithm>

namespace yugo::proof {
void Generator::add_obligation(State& state, TermId goal, std::string kind, SourceSpan span,
                               std::string description, bool consistency) {
    if (defining_spec_) {
        return;
    }
    if (function().name.size() > 4096 || description.size() > 4096) {
        throw std::length_error("verification diagnostic text exceeds 4096 bytes");
    }
    if (obligations_.size() >= options_.limits.obligations) {
        throw std::length_error("verification obligation budget exceeded");
    }
    sites_.push_back({kind, description, span, static_cast<int64_t>(obligations_.size())});
    Obligation obligation;
    obligation.report.id = function().name + "/" + kind + "/" + std::to_string(obligations_.size());
    obligation.report.kind = std::move(kind);
    obligation.report.span = span;
    obligation.report.goal = std::move(description);
    obligation.formula =
        axiomatized(logic_.both(state.path, consistency ? goal : logic_.negate(goal)));
    obligation.consistency = consistency;
    obligation.path = state.path;
    obligation.goal = goal;
    obligations_.push_back(std::move(obligation));
}
TermId Generator::axiomatized(TermId formula) {
    // Unreachable quantified definitions can overwhelm instantiation. Include only those
    // reachable through patterns; omitting hypotheses cannot prove additional claims.
    std::set<std::string> symbols;
    collect_symbols(formula, symbols);
    std::vector<bool> included(axioms_.size(), false);
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t i = 0; i < axioms_.size(); ++i) {
            if (included[i]) {
                continue;
            }
            const auto& axiom = logic_.terms[axioms_[i].value];
            bool relevant = axiom.patterns.empty();
            for (const auto& pattern : axiom.patterns) {
                for (auto element : pattern) {
                    relevant |= symbols.contains(logic_.terms[element.value].operation);
                }
            }
            if (relevant) {
                included[i] = true;
                collect_symbols(axioms_[i], symbols);
                changed = true;
            }
        }
    }
    for (size_t i = 0; i < axioms_.size(); ++i) {
        if (included[i]) {
            formula = logic_.both(axioms_[i], formula);
        }
    }
    auto free = logic_.terms[formula.value].free_variables;
    for (auto it = free.rbegin(); it != free.rend(); ++it) {
        formula = logic_.quantify(false, *it, formula);
    }
    return formula;
}
void Generator::collect_symbols(TermId root, std::set<std::string>& symbols) {
    if (visited_.size() < logic_.terms.size()) {
        visited_.resize(logic_.terms.size(), 0);
    }
    if (++visit_epoch_ == 0) {
        std::fill(visited_.begin(), visited_.end(), 0);
        visit_epoch_ = 1;
    }
    std::vector<TermId> pending{root};
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        if (visited_[id.value] == visit_epoch_) {
            continue;
        }
        visited_[id.value] = visit_epoch_;
        const auto& term = logic_.terms[id.value];
        if (term.atom) {
            continue;
        }
        symbols.insert(term.operation);
        pending.insert(pending.end(), term.arguments.begin(), term.arguments.end());
    }
}
// `forall v. lo <= v && v < hi ==> P(v)` with literal bounds, as one obligation per value of
// v. Both encodings see the same term shape, so both split at the same sites.
bool Generator::require_lanes(State& state, TermId goal, const std::string& kind, SourceSpan span,
                              const std::string& description) {
    constexpr __int128 limit = 64;
    const auto universal = logic_.terms.at(goal.value);
    if (universal.operation != "forall" || universal.binders || universal.arguments.size() != 2) {
        return false;
    }
    auto variable = universal.arguments[0];
    const auto body = logic_.terms.at(universal.arguments[1].value);
    if (body.operation != "=>" || body.arguments.size() != 2) {
        return false;
    }
    std::optional<__int128> low, high; // low <= v < high
    std::vector<TermId> conjuncts{body.arguments[0]};
    while (!conjuncts.empty()) {
        const auto term = logic_.terms.at(conjuncts.back().value);
        conjuncts.pop_back();
        if (term.operation == "and") {
            conjuncts.insert(conjuncts.end(), term.arguments.begin(), term.arguments.end());
            continue;
        }
        if (term.arguments.size() != 2 || (term.operation != "<" && term.operation != "<=")) {
            continue;
        }
        bool strict = term.operation == "<";
        if (term.arguments[1] == variable) {
            if (auto bound = integer_constant(term.arguments[0])) {
                low = std::max(low.value_or(*bound + strict), *bound + strict);
            }
        } else if (term.arguments[0] == variable) {
            if (auto bound = integer_constant(term.arguments[1])) {
                high = std::min(high.value_or(*bound + !strict), *bound + !strict);
            }
        }
    }
    if (!low || !high || *high <= *low || *high - *low > limit || *low < 0) {
        return false;
    }
    for (auto lane = *low; lane < *high; ++lane) {
        auto instance = logic_.instantiate(goal, number(static_cast<uint64_t>(lane)));
        if (!instance) {
            return false;
        }
        add_obligation(state, instance, kind, span,
                       description + " (lane " + std::to_string(static_cast<uint64_t>(lane)) + ")");
    }
    return true;
}
bool Generator::require_cases(State& state, TermId goal, const std::string& kind, SourceSpan span,
                              const std::string& description) {
    constexpr size_t limit = 64, budget = 1u << 16;
    const auto universal = logic_.terms.at(goal.value);
    if (universal.operation != "forall" || universal.binders || universal.arguments.size() != 2) {
        return false;
    }
    auto variable = universal.arguments[0];
    auto body = universal.arguments[1];
    auto mentions = [&](TermId id) {
        const auto& free = logic_.terms.at(id.value).free_variables;
        return std::find(free.begin(), free.end(), variable) != free.end();
    };
    // The value of the variable at which `index` equals `stored`, for an index that is the
    // variable or the variable plus a term without it.
    std::vector<TermId> values;
    auto solve = [&](TermId index, TermId stored) {
        if (mentions(stored) || values.size() > limit) {
            return;
        }
        std::optional<TermId> value;
        const auto term = logic_.terms.at(index.value);
        if (index == variable) {
            value = stored;
        } else if (term.operation == "+" && term.arguments.size() == 2) {
            for (size_t k = 0; k < 2; ++k) {
                if (term.arguments[k] == variable && !mentions(term.arguments[1 - k])) {
                    value = op("-", stored, term.arguments[1 - k]);
                }
            }
        }
        if (value && std::find(values.begin(), values.end(), *value) == values.end()) {
            values.push_back(*value);
        }
    };
    std::set<uint32_t> seen;
    std::vector<TermId> pending{body};
    size_t visited = 0;
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        if (!mentions(id) || !seen.insert(id.value).second) {
            continue;
        }
        if (++visited > budget) {
            return false;
        }
        const auto term = logic_.terms.at(id.value);
        if (term.operation == "select" && term.arguments.size() == 2) {
            // Every store under the read is a case of its own.
            for (auto array = term.arguments[0];;) {
                const auto& inner = logic_.terms.at(array.value);
                if (inner.operation != "store" || inner.arguments.size() != 3) {
                    break;
                }
                solve(term.arguments[1], inner.arguments[1]);
                array = inner.arguments[0];
            }
        } else if (term.operation == "=" && term.arguments.size() == 2) {
            // A read the term graph already resolved against a store left its comparison.
            for (size_t k = 0; k < 2; ++k) {
                if (mentions(term.arguments[k]) && !mentions(term.arguments[1 - k]) &&
                    logic_.terms.at(term.arguments[k].value).sort == logic::Context::integer) {
                    solve(term.arguments[k], term.arguments[1 - k]);
                }
            }
        }
        pending.insert(pending.end(), term.arguments.begin(), term.arguments.end());
    }
    if (values.empty() || values.size() > limit) {
        return false;
    }
    auto elsewhere = truth(true);
    for (size_t k = 0; k < values.size(); ++k) {
        auto instance = logic_.instantiate(goal, values[k]);
        if (!instance) {
            return false;
        }
        add_obligation(state, instance, kind, span,
                       description + " (stored element " + std::to_string(k) + ")");
        elsewhere = logic_.both(elsewhere, logic_.negate(logic_.equal(variable, values[k])));
    }
    add_obligation(state, logic_.quantify(true, variable, logic_.implies(elsewhere, body)), kind,
                   span, description + " (elements not stored)");
    return true;
}
void Generator::asm_obligation(State& state, TermId goal, const std::string& kind, SourceSpan span,
                               const std::string& description) {
    if (goal != truth(true) && !require_lanes(state, goal, kind, span, description) &&
        !require_cases(state, goal, kind, span, description)) {
        add_obligation(state, goal, kind, span, description);
    }
}
void Generator::require(State& state, TermId goal, std::string kind, SourceSpan span,
                        std::string description) {
    if (asm_seen_ && goal != truth(true) &&
        (require_lanes(state, goal, kind, span, description) ||
         require_cases(state, goal, kind, span, description))) {
        state.path = logic_.both(state.path, goal);
        return;
    }
    if (goal != truth(true)) {
        add_obligation(state, goal, std::move(kind), span, std::move(description));
    } else if (!defining_spec_) {
        sites_.push_back({std::move(kind), std::move(description), span, -1});
    }
    state.path = logic_.both(state.path, goal);
}
Value Generator::evaluate(ExprId id, State& state, const State& old) {
    struct Depth {
        unsigned& count;
        explicit Depth(unsigned& count) : count(count) {
            if (++count > 256) {
                throw std::length_error("logical evaluation nesting exceeds 256");
            }
        }
        ~Depth() {
            --count;
        }
    } depth(evaluation_depth_);
    const auto expression = p_.expressions.at(id.value);
    Value result;
    result.type = instantiate(expression.type);
    auto eval = [&](size_t i) { return evaluate(expression.arguments.at(i), state, old); };
    switch (expression.kind) {
    case ExprKind::Integer:
        result.term = integer(expression.literal);
        require(state, range(result.type, result.term), "literal", expression.span,
                "logical machine integer literal must be representable");
        return result;
    case ExprKind::Boolean:
        result.term = truth(expression.literal == "true");
        return result;
    case ExprKind::Bytes: {
        auto byte = [&](uint64_t value) { return bits() ? bit_literal(8, value) : number(value); };
        auto array = logic_.sort(bits() ? "(Array Int (_ BitVec 8))" : "(Array Int Int)");
        auto data = logic_.app("(as const " + logic_.sorts[array.value] + ")", array, {byte(0)});
        for (size_t i = 0; i < expression.literal.size(); ++i) {
            data = logic_.app(
                "store", array,
                {data, number(i), byte(static_cast<unsigned char>(expression.literal[i]))});
        }
        result.term = logic_.app(constructor(result.type), sort(result.type),
                                 {data, number(0), number(expression.literal.size())});
        return result;
    }
    case ExprKind::Variable: {
        auto found = state.ghosts.find(expression.variable.value);
        if (found == state.ghosts.end()) {
            unsupported(expression.span, "ghost value is unavailable on this path");
        }
        return found->second;
    }
    case ExprKind::Local: {
        if (auto found = local_overrides_.find(expression.index); found != local_overrides_.end()) {
            return found->second;
        }
        auto found = state.values.find(expression.index);
        if (found == state.values.end()) {
            unsupported(expression.span, "specification reads a value unavailable on this path");
        }
        return found->second;
    }
    case ExprKind::Size: {
        auto [found, inserted] = sizes_.try_emplace(expression.index);
        if (inserted) {
            found->second = fresh(math_type, "size");
        }
        result.term = found->second;
        return result;
    }
    case ExprKind::Result:
        return result_;
    case ExprKind::Old: {
        auto saved = std::move(local_overrides_);
        local_overrides_ = old_overrides_;
        State snapshot = old;
        snapshot.path = state.path;
        snapshot.ghosts = state.ghosts;
        auto value = evaluate(expression.arguments[0], snapshot, old);
        local_overrides_ = std::move(saved);
        return value;
    }
    case ExprKind::Snapshot:
        return snapshot(eval(0), state, expression.span);
    case ExprKind::Field:
        return field(eval(0), expression.index, expression.span);
    case ExprKind::Count: {
        auto base = eval(0);
        result.term = local_vector_element(native_type(base.type))
                          ? observe_local_vector(base, state, expression.span).count
                          : count(base);
        return result;
    }
    case ExprKind::RawMemory:
        return raw_expression(expression,state,old);
    case ExprKind::RegionRemaining:
        result.term = region_remaining(eval(0), state, expression.span);
        return result;
    case ExprKind::Index: {
        auto base = eval(0);
        auto index_value = eval(1);
        return index(base, integer_term(index_value), state, expression.span);
    }
    case ExprKind::Pointee: {
        auto base = eval(0);
        if (base.targets.empty() && shared_owner(native_type(base.type))) {
            return field(base, 0, expression.span);
        }
        return read(state, referents(base, state, expression.span), expression.span);
    }
    case ExprKind::Callable: {
        auto callee = eval(0);
        if (!callee.targets.empty()) {
            callee = read(state, callee.targets, expression.span);
        }
        const bool ensures = expression.index == 1;
        std::vector<Value> arguments;
        for (size_t i = 1; i + (ensures ? 1 : 0) < expression.arguments.size(); ++i) {
            arguments.push_back(eval(i));
        }
        Value returned;
        if (ensures) {
            returned = eval(expression.arguments.size() - 1);
        }
        auto shape = callable(c_.semantics.types, native_type(callee.type));
        result.term =
            callable_condition(ensures, callee, arguments, ensures ? &returned : nullptr, state,
                               expression.span, shape && shape->mode == cfg::CallMode::Mutating);
        return result;
    }
    case ExprKind::Capacity: {
        auto base = eval(0);
        if (!base.targets.empty()) {
            base = read(state, base.targets, expression.span);
        }
        result.term = local_vector_element(native_type(base.type))
                          ? observe_local_vector(base, state, expression.span).capacity
                          : storage_field(base, 3).term;
        return result;
    }
    case ExprKind::Sequence: {
        // Quantifier-free: a Seq is (data, offset, count) over an unbounded array.
        auto base = snapshot(eval(0), state, expression.span);
        auto element = p_.types[base.type.value].element;
        auto array_sort = logic_.sort("(Array Int " + logic_.sorts[sort(element).value] + ")");
        auto data = logic_.app(selector(base.type, 0), array_sort, {base.term});
        auto offset = logic_.app(selector(base.type, 1), logic::Context::integer, {base.term});
        auto length = count(base);
        auto make = [&](TermId array, TermId start, TermId size) {
            result.term = logic_.app(constructor(base.type), sort(base.type), {array, start, size});
            return result;
        };
        auto position = [&](size_t i) { return integer_term(eval(i)); };
        auto stored = [&](size_t i) {
            auto value = eval(i);
            return bits() ? coerce(value, sort(element)) : value.term;
        };
        switch (static_cast<SequenceOperation>(expression.index)) {
        case SequenceOperation::Appending:
            return make(logic_.app("store", array_sort, {data, op("+", offset, length), stored(1)}),
                        offset, op("+", length, number(1)));
        case SequenceOperation::Updating: {
            auto at = position(1);
            require(state, logic_.both(compare("<=", number(0), at), compare("<", at, length)),
                    "bounds", expression.span, "updated position must be within the sequence");
            return make(logic_.app("store", array_sort, {data, op("+", offset, at), stored(2)}),
                        offset, length);
        }
        case SequenceOperation::DroppingLast:
        case SequenceOperation::DroppingFirst: {
            require(state, compare("<", number(0), length), "bounds", expression.span,
                    "only a nonempty sequence drops an element");
            bool first =
                expression.index == static_cast<uint32_t>(SequenceOperation::DroppingFirst);
            return make(data, first ? op("+", offset, number(1)) : offset,
                        op("-", length, number(1)));
        }
        case SequenceOperation::Subrange: {
            auto from = position(1), to = position(2);
            require(state,
                    logic_.both(compare("<=", number(0), from),
                                logic_.both(compare("<=", from, to), compare("<=", to, length))),
                    "bounds", expression.span, "a subrange must lie within the sequence");
            return make(data, op("+", offset, from), op("-", to, from));
        }
        }
        unsupported(expression.span, "unknown sequence operation");
    }
    case ExprKind::Construct:
    case ExprKind::Variant: {
        std::vector<Value> fields;
        for (size_t i = 0; i < expression.arguments.size(); ++i) {
            fields.push_back(eval(i));
        }
        return construct(result.type, fields, expression.index, &state, expression.span);
    }
    case ExprKind::IsVariant: {
        auto value = eval(0);
        result.term = logic_.app("(_ is " + constructor(value.type, expression.index) + ")",
                                 logic::Context::boolean, {value.term});
        return result;
    }
    case ExprKind::Payload: {
        auto value = eval(0);
        require(state,
                logic_.app("(_ is " + constructor(value.type, expression.index) + ")",
                           logic::Context::boolean, {value.term}),
                "variant", expression.span, "logical payload requires the selected enum case");
        if (p_.types[result.type.value].kind == TypeKind::Record) {
            const auto fields = p_.records.at(p_.types[result.type.value].aggregate).fields;
            std::vector<Value> values;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                values.push_back({fields[i].type,
                                  logic_.app(selector(value.type, i, expression.index),
                                             sort(fields[i].type), {value.term}),
                                  {},
                                  {},
                                  {},
                                  {}});
            }
            return construct(result.type, values, 0, &state, expression.span);
        }
        auto fields = c_.semantics.types.record(native_type(result.type)).fields;
        std::vector<Value> values;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            values.push_back(stored(fields[i].type,
                                    logic_.app(selector(value.type, i, expression.index),
                                               sort(stored_type(fields[i].type)), {value.term})));
        }
        return construct(result.type, values, 0, &state, expression.span);
    }
    case ExprKind::Cast:
        return cast(eval(0), result.type, state, expression.span, expression.index != 1);
    case ExprKind::Unary:
        // Negative literals at signed minima are one literal, not overflow in a positive literal.
        if (expression.op == TokenKind::Minus &&
            p_.expressions[expression.arguments[0].value].kind == ExprKind::Integer) {
            result.term =
                op("-", number(0), integer(p_.expressions[expression.arguments[0].value].literal));
            require(state, range(result.type, result.term), "literal", expression.span,
                    "negative literal must be representable");
            return result;
        }
        return unary(expression.op, eval(0), state, expression.span, c_.module.overflow_checked);
    case ExprKind::Binary: {
        auto left = eval(0);
        if (expression.op == TokenKind::AndAnd || expression.op == TokenKind::OrOr ||
            expression.op == TokenKind::Implies) {
            State right_state = state;
            right_state.path =
                logic_.both(state.path, expression.op == TokenKind::OrOr ? logic_.negate(left.term)
                                                                         : left.term);
            auto right = evaluate(expression.arguments[1], right_state, old);
            return binary(expression.op, left, right, state, expression.span,
                          c_.module.overflow_checked);
        }
        auto right = eval(1);
        return binary(expression.op, left, right, state, expression.span,
                      c_.module.overflow_checked);
    }
    case ExprKind::Conditional: {
        // Each branch is evaluated, and its obligations stated, only where it is taken.
        auto condition = eval(0);
        State yes = state, no = state;
        yes.path = logic_.both(state.path, condition.term);
        no.path = logic_.both(state.path, logic_.negate(condition.term));
        auto first = evaluate(expression.arguments[1], yes, old);
        auto second = evaluate(expression.arguments[2], no, old);
        return merge_value(condition.term, first, second);
    }
    case ExprKind::Forall:
    case ExprKind::Exists: {
        if (auto marked = p_.triggers.find(id.value); marked != p_.triggers.end()) {
            return triggered(id, marked->second, state, old);
        }
        State quantified = state;
        auto variable_type = instantiate(p_.variables[expression.variable.value].type);
        auto variable = arbitrary(variable_type, quantified, "q", true);
        quantified.ghosts[expression.variable.value] = variable;
        auto body = evaluate(expression.arguments[0], quantified, old);
        auto domain = valid(variable);
        auto proposition = expression.kind == ExprKind::Forall ? logic_.implies(domain, body.term)
                                                               : logic_.both(domain, body.term);
        result.term =
            logic_.quantify(expression.kind == ExprKind::Forall, variable.term, proposition);
        return result;
    }
    case ExprKind::Call:
        return logical_call(expression, state, old);
    default:
        unsupported(expression.span, "unmodeled logical expression");
    }
}
Value Generator::triggered(ExprId id, const Program::Trigger& trigger, State& state,
                           const State& old) {
    const auto outer = p_.expressions.at(id.value);
    // Patterns must meet reads as written, so neither they nor the body rewrite reads.
    struct Reads {
        logic::Context& logic;
        bool previous;
        ~Reads() {
            logic.rewrite_reads = previous;
        }
    } reads{logic_, logic_.rewrite_reads};
    logic_.rewrite_reads = false;
    State quantified = state;
    std::vector<TermId> variables;
    auto domain = truth(true);
    auto link = id;
    for (uint32_t i = 0; i < trigger.binders; ++i) {
        const auto& quantifier = p_.expressions.at(link.value);
        auto variable = arbitrary(instantiate(p_.variables[quantifier.variable.value].type),
                                  quantified, "q", true);
        quantified.ghosts[quantifier.variable.value] = variable;
        variables.push_back(variable.term);
        domain = logic_.both(domain, valid(variable));
        link = quantifier.arguments.at(0);
    }
    auto body = evaluate(link, quantified, old);
    std::vector<TermId> pattern;
    const bool previous = defining_spec_, previous_pattern = pattern_;
    defining_spec_ = true;
    pattern_ = true;
    for (auto term : trigger.terms) {
        pattern.push_back(evaluate(term, quantified, old).term);
    }
    defining_spec_ = previous;
    pattern_ = previous_pattern;
    // In a callee's contract at a call site, a trigger can lower to arithmetic (a callable
    // contract of a concrete closure is its definition); patterns are only hints, so that
    // quantifier keeps none.
    bool valid = true;
    for (auto term : pattern) {
        valid &= logic_.pattern_term(term);
    }
    if (!valid && !callee_contract_) {
        unsupported(outer.span, "this trigger term lowers to arithmetic or a connective, "
                                "which cannot guide instantiation; mark a spec function "
                                "call or a field instead");
    }
    if (!valid) {
        pattern.clear();
    }
    const bool universal = outer.kind == ExprKind::Forall;
    auto proposition =
        universal ? logic_.implies(domain, body.term) : logic_.both(domain, body.term);
    Value result;
    result.type = bool_type;
    try {
        result.term = logic_.quantify(universal, variables, proposition,
                                      pattern.empty() ? std::vector<std::vector<TermId>>{}
                                                      : std::vector<std::vector<TermId>>{pattern},
                                      "q" + std::to_string(id.value));
    } catch (const std::logic_error& error) {
        unsupported(outer.span, std::string("invalid trigger: ") + error.what());
    }
    return result;
}
std::vector<TermId> Generator::measure(const std::vector<ExprId>& expressions, State& state,
                                       const State& old) {
    std::vector<TermId> result;
    for (auto expr : expressions) {
        auto value = evaluate(expr, state, old);
        // The bit-vector encoding keeps an unsigned machine measure a bit-vector, so a
        // bit-level step (`bits &= bits - 1`) decreases without leaving that theory.
        const bool unsigned_bits = bits() && width(value.term) && !is_signed(value.type);
        result.push_back(unsigned_bits ? value.term : integer_term(value));
    }
    return result;
}
void Generator::decreases(State& state, const std::vector<TermId>& before,
                          const std::vector<TermId>& after, SourceSpan span) {
    if (before.empty() || before.size() != after.size()) {
        require(state, truth(false), "termination", span,
                "recursive calls and loops require compatible decreasing integer measures");
        return;
    }
    auto lex = truth(false), prefix = truth(true);
    for (size_t i = 0; i < before.size(); ++i) {
        auto x = before[i], y = after[i];
        const auto w = width(x);
        if (w && w == width(y)) {
            require(state, truth(true), "termination", span,
                    "the previous decreasing measure must be nonnegative");
            require(state, truth(true), "termination", span,
                    "the next decreasing measure must be nonnegative");
            lex = logic_.either(
                lex, logic_.both(prefix, bit_app("bvult", logic::Context::boolean, {y, x})));
            prefix = logic_.both(prefix, logic_.equal(y, x));
            continue;
        }
        auto as_integer = [&](TermId term) {
            return width(term) ? bit_app("ubv_to_int", logic::Context::integer, {term}) : term;
        };
        x = as_integer(x);
        y = as_integer(y);
        require(state, compare("<=", number(0), x), "termination", span,
                "the previous decreasing measure must be nonnegative");
        require(state, compare("<=", number(0), y), "termination", span,
                "the next decreasing measure must be nonnegative");
        lex = logic_.either(lex, logic_.both(prefix, compare("<", y, x)));
        prefix = logic_.both(prefix, logic_.equal(y, x));
    }
    require(state, lex, "termination", span, "the integer measure must decrease lexicographically");
}
const std::set<uint32_t>& Generator::triggered_specs() {
    if (triggered_specs_) {
        return *triggered_specs_;
    }
    triggered_specs_.emplace();
    std::vector<ExprId> pending;
    std::set<uint32_t> seen;
    for (const auto& [_, trigger] : p_.triggers) {
        pending.insert(pending.end(), trigger.terms.begin(), trigger.terms.end());
    }
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        if (!id || id.value >= p_.expressions.size() || !seen.insert(id.value).second) {
            continue;
        }
        const auto& expression = p_.expressions[id.value];
        if (expression.kind == ExprKind::Call && expression.function) {
            triggered_specs_->insert(expression.function.value);
        }
        pending.insert(pending.end(), expression.arguments.begin(), expression.arguments.end());
    }
    return *triggered_specs_;
}
bool Generator::quantified_body(FunctionId spec) {
    if (auto found = quantified_specs_.find(spec.value); found != quantified_specs_.end()) {
        return found->second;
    }
    std::vector<StmtId> statements{p_.functions[spec.value].body};
    std::vector<ExprId> expressions;
    std::set<uint32_t> seen;
    bool quantified = false;
    while (!quantified && (!statements.empty() || !expressions.empty())) {
        if (!statements.empty()) {
            auto id = statements.back();
            statements.pop_back();
            if (!id || id.value >= p_.statements.size()) {
                continue;
            }
            const auto& statement = p_.statements[id.value];
            statements.insert(statements.end(), statement.children.begin(),
                              statement.children.end());
            expressions.push_back(statement.expression);
            continue;
        }
        auto id = expressions.back();
        expressions.pop_back();
        if (!id || id.value >= p_.expressions.size() || !seen.insert(id.value).second) {
            continue;
        }
        const auto& expression = p_.expressions[id.value];
        quantified = expression.kind == ExprKind::Forall || expression.kind == ExprKind::Exists;
        expressions.insert(expressions.end(), expression.arguments.begin(),
                           expression.arguments.end());
    }
    quantified_specs_[spec.value] = quantified;
    return quantified;
}
bool Generator::expandable(FunctionId target, TypeId result, const std::vector<Value>& arguments) {
    const auto& callee = p_.functions[target.value];
    if (callee.mode != Mode::Specification || callee.opaque || fueled(target.value) ||
        !available_specs_.contains(target.value) || pattern_ || expanded_specs_ >= 256) {
        return false;
    }
    // Scalar results only: sequence and record values keep their definitions.
    const auto kind = p_.types.at(result.value).kind;
    const auto native = native_type(result);
    const bool scalar = result == math_type || kind == TypeKind::Bool ||
                        (native && (c_.semantics.types.integer(native) ||
                                    c_.semantics.types[native].kind == sem::TypeKind::Char));
    // Keep ground definition axioms for instantiation, except quantified bodies that
    // prevent model finding. Expand MathInt results in bit-vector encoding to retain
    // the exact width that their Int signature would hide.
    const bool quantified = scalar && quantified_body(target);
    if (!scalar || triggered_specs().contains(target.value) ||
        !(quantified || (bits() && result == math_type))) {
        return false;
    }
    for (const auto& argument : arguments) {
        if (!argument.term || !argument.components.empty() || !argument.targets.empty()) {
            return false;
        }
        // A quantified predicate can use an enclosing binder in its body. Its
        // own binders are fresh, so substitution preserves both scopes.
        if (!(quantified && kind == TypeKind::Bool) &&
            !logic_.terms[argument.term.value].free_variables.empty()) {
            return false;
        }
    }
    return true;
}
Value Generator::logical_call(const Expression& expression, State& state, const State& old) {
    auto target = expression.function;
    const auto callee = p_.functions[target.value];
    const auto types = type_arguments(expression);
    const auto result_type = instantiate(expression.type);
    std::vector<Value> arguments;
    for (auto argument : expression.arguments) {
        arguments.push_back(evaluate(argument, state, old));
    }
    auto saved = state.ghosts;
    for (size_t i = 0; i < arguments.size(); ++i) {
        state.ghosts[callee.parameters[i].value] = arguments[i];
    }
    auto caller_substitution = std::move(type_substitution_);
    type_substitution_ = bindings(target, types);
    State call_old = state;
    for (auto precondition : callee.preconditions) {
        Contract contract{callee_contract_};
        auto goal = evaluate(precondition, state, call_old);
        auto before = obligations_.size();
        require(state, goal.term, "precondition", expression.span,
                "call must establish " + callee.name + "'s precondition");
        if (obligations_.size() != before) {
            obligations_.back().report.related.push_back(
                {p_.expressions[precondition.value].span, "callee precondition"});
        }
    }
    if (recursive_group_.contains(target.value) && !function().partial && !defining_spec_) {
        decreases(state, entry_measure_, measure(callee.decreases, state, call_old),
                  expression.span);
    }
    Value value;
    value.type = result_type;
    if (expandable(target, result_type, arguments)) {
        // Only proved total definitions can expand without new body obligations.
        // Bound expansion separately from DAG interning.
        ++expanded_specs_;
        const bool previous_defining = defining_spec_, previous_literal = literal_;
        const auto previous_defining_fuel = defining_fuel_;
        auto previous_fuel = std::move(fuel_);
        defining_spec_ = true;
        literal_ = false;
        defining_fuel_.reset();
        fuel_.clear();
        State definition = state;
        definition.path = truth(true);
        State definition_old = definition;
        std::vector<std::pair<TermId, Value>> returns;
        ghost(callee.body, definition, definition_old, &returns);
        defining_spec_ = previous_defining;
        literal_ = previous_literal;
        defining_fuel_ = previous_defining_fuel;
        fuel_ = std::move(previous_fuel);
        if (returns.empty()) {
            decline("a mathematical specification without a return value");
        }
        // Return paths cover every input, so the final value is the
        // default exactly as in install_spec's total, nonrecursive definition.
        value = returns.back().second;
        for (size_t i = returns.size() - 1; i > 0; --i) {
            value = merge_value(returns[i - 1].first, returns[i - 1].second, value);
        }
    } else if (callee.mode == Mode::Specification) {
        auto group = spec_groups_.find(target.value);
        const bool own_group =
            defining_fuel_ && group != spec_groups_.end() && group->second == defining_fuel_->group;
        std::vector<TermId> terms;
        std::vector<SortId> sorts;
        // An Int-backed machine argument takes its parameter's bit-vector sort.
        auto argument_term = [&](const Value& argument) {
            return bits() ? coerce(argument, sort(argument.type)) : argument.term;
        };
        if (callee.opaque && !own_group && !fuel_.contains(target.value) && !concrete_fuel_) {
            for (const auto& argument : arguments) {
                terms.push_back(argument_term(argument));
            }
            value.term = hidden(target, types, terms);
        } else {
            install_spec(target, types);
            if (fueled(target.value)) {
                // Recursive definitions pass bound fuel; ground unfolding uses bottom fuel.
                // Triggers use bottom fuel too so they match applications at every fuel level.
                TermId fuel;
                if (pattern_) {
                    fuel = fuel_term(0);
                } else if (own_group) {
                    fuel = defining_fuel_->variable;
                } else if (literal_) {
                    fuel = fuel_term(0);
                } else {
                    auto revealed = fuel_.find(target.value);
                    fuel = fuel_term(std::max(
                        concrete_fuel_, revealed != fuel_.end() ? revealed->second : callee.fuel));
                }
                terms.push_back(fuel);
                sorts.push_back(fuel_sort());
            }
            for (const auto& argument : arguments) {
                terms.push_back(argument_term(argument));
                sorts.push_back(sort(argument.type));
            }
            auto name = instance(target, types);
            logic_.signature(name, {sorts, sort(result_type)});
            value.term = logic_.app(name, sort(result_type), terms);
            if (group != spec_groups_.end() && !callee.opaque &&
                available_specs_.contains(target.value) && (!defining_spec_ || literal_)) {
                unfold_literal(target, types, arguments);
            }
        }
    } else {
        for (auto postcondition : callee.postconditions) {
            Contract contract{callee_contract_};
            auto goal = evaluate(postcondition, state, call_old);
            state.path = logic_.both(state.path, goal.term);
        }
    }
    type_substitution_ = std::move(caller_substitution);
    state.ghosts = std::move(saved);
    return value;
}
// A call's type arguments in the current function's sorts. Generic proofs assume
// inhabited type parameters, so an uninhabited argument is unsupported.
std::vector<sem::TypeId> Generator::type_arguments(const Expression& call) {
    std::vector<sem::TypeId> result;
    for (auto type : call.type_arguments) {
        auto argument = type_substitution_.empty()
                            ? type
                            : c_.semantics.types.substitute(type, type_substitution_);
        std::set<uint32_t> visiting;
        if (!inhabited(argument, visiting)) {
            unsupported(call.span, "type argument '" + c_.semantics.types[argument].name +
                                       "' has no values; generic proofs assume inhabited types");
        }
        result.push_back(argument);
    }
    return result;
}
sem::Substitution Generator::bindings(FunctionId target, const std::vector<sem::TypeId>& types) {
    sem::Substitution result;
    const auto& generics = p_.functions[target.value].generics;
    for (size_t i = 0; i < generics.size(); ++i) {
        result[generics[i].value] = {types.at(i), {}};
    }
    return result;
}
std::string Generator::instance(FunctionId target, const std::vector<sem::TypeId>& types) {
    auto base = "spec" + std::to_string(target.value);
    if (types.empty()) {
        return base;
    }
    std::vector<uint32_t> key;
    for (auto type : types) {
        key.push_back(type.value);
    }
    auto [found, inserted] = instances_.try_emplace({target.value, std::move(key)});
    if (inserted) {
        if (++generic_instances_ > 64) {
            unsupported(function().span,
                        "more than 64 instances of generic specifications in one function");
        }
        found->second = base + "_" + std::to_string(instance_counts_[target.value]++);
    }
    return found->second;
}
// Opaque specifications need a separate axiom-free symbol until reveal; hiding
// a definition by instantiation hints alone would not make it opaque.
TermId Generator::hidden(FunctionId target, const std::vector<sem::TypeId>& types,
                         const std::vector<TermId>& arguments) {
    const auto& f = p_.functions[target.value];
    const auto name = "hidden" + instance(target, types).substr(4);
    const auto substitution = bindings(target, types);
    auto result = sort(instantiate(f.result, substitution));
    if (hidden_.insert(name).second) {
        std::vector<SortId> signature;
        std::string declaration = "(declare-fun " + name + " (";
        for (auto parameter : f.parameters) {
            auto type = sort(instantiate(p_.variables[parameter.value].type, substitution));
            signature.push_back(type);
            declaration += " " + logic_.sorts[type.value];
        }
        logic_.declarations.push_back(declaration + ") " + logic_.sorts[result.value] + ")");
        logic_.signature(name, {signature, result});
        logic_.functions.push_back({name, {signature, result}});
        if (revealed_.contains(target.value)) {
            link(target, types);
        }
    }
    return logic_.app(name, result, arguments);
}
void Generator::link(FunctionId target, const std::vector<sem::TypeId>& types) {
    const auto name = instance(target, types);
    if (!linked_.insert(name).second) {
        return;
    }
    install_spec(target, types);
    const auto& f = p_.functions[target.value];
    const auto substitution = bindings(target, types);
    std::vector<TermId> binders;
    for (auto parameter : f.parameters) {
        binders.push_back(
            fresh(instantiate(p_.variables[parameter.value].type, substitution), "s", true));
    }
    auto at_bottom = binders;
    if (fueled(target.value)) {
        at_bottom.insert(at_bottom.begin(), fuel_term(0));
    }
    auto concealed = hidden(target, types, binders);
    auto equation = logic_.equal(
        concealed, logic_.app(name, sort(instantiate(f.result, substitution)), at_bottom));
    axioms_.push_back(binders.empty() ? equation
                                      : logic_.quantify(true, binders, equation, {{concealed}},
                                                        name + ".reveal"));
}
void Generator::reveal_opaque(FunctionId target) {
    revealed_.insert(target.value);
    if (p_.functions[target.value].generics.empty()) {
        if (hidden_.contains("hidden" + std::to_string(target.value))) {
            link(target, {});
        }
        return;
    }
    std::vector<std::vector<sem::TypeId>> used;
    for (const auto& [key, name] : instances_) {
        if (key.first == target.value && hidden_.contains("hidden" + name.substr(4))) {
            used.emplace_back();
            for (auto type : key.second) {
                used.back().push_back(sem::TypeId{type});
            }
        }
    }
    for (const auto& types : used) {
        link(target, types);
    }
}
// Fuel applies to recursive specifications only. Z3 finds no models for fueled equations,
// so the others keep plain triggered definitions and their consistency checks can succeed.
bool Generator::fueled(uint32_t spec) const {
    return spec_groups_.contains(spec);
}
// Every fuel denotes the same total function; only successor-fuel applications
// trigger its definition. The real function satisfies this by ignoring fuel.
SortId Generator::fuel_sort() {
    if (auto found = logic_.find_sort("Fuel")) {
        return found;
    }
    auto result = logic_.sort("Fuel");
    logic_.declarations.push_back(
        "(declare-datatypes () ((Fuel (fuel_zero) (fuel_succ (fuel_pred Fuel)))))");
    logic_.signature("fuel_zero", {{}, result});
    logic_.signature("fuel_succ", {{result}, result});
    logic_.signature("fuel_pred", {{result}, result});
    logic_.signature("(_ is fuel_zero)", {{result}, logic::Context::boolean});
    logic_.signature("(_ is fuel_succ)", {{result}, logic::Context::boolean});
    logic_.datatypes.push_back(
        {result, {{"fuel_zero", {}}, {"fuel_succ", {{"fuel_pred", result}}}}});
    return result;
}
TermId Generator::fuel_term(uint32_t amount) {
    auto fuel = fuel_sort();
    auto term = logic_.app("fuel_zero", fuel, {});
    for (uint32_t i = 0; i < amount; ++i) {
        term = logic_.app("fuel_succ", fuel, {term});
    }
    return term;
}
namespace {
constexpr __int128 constant_bound = static_cast<__int128>(1) << 100;
}
std::optional<__int128> Generator::integer_constant(TermId id) const {
    const auto& term = logic_.terms.at(id.value);
    if (term.sort != logic::Context::integer) {
        return std::nullopt;
    }
    if (term.atom) {
        if (term.operation.empty() || term.operation.size() > 30 ||
            term.operation.find_first_not_of("0123456789") != std::string::npos) {
            return std::nullopt;
        }
        __int128 value = 0;
        for (char digit : term.operation) {
            value = value * 10 + (digit - '0');
        }
        return value;
    }
    const auto& op = term.operation;
    if (op == "ite" && term.arguments.size() == 3) {
        auto condition = boolean_constant(term.arguments[0]);
        if (!condition) {
            return std::nullopt;
        }
        return integer_constant(term.arguments[*condition ? 1 : 2]);
    }
    if (op == "-" && term.arguments.size() == 1) {
        auto value = integer_constant(term.arguments[0]);
        return value ? std::optional<__int128>(-*value) : std::nullopt;
    }
    if (term.arguments.size() != 2 ||
        (op != "+" && op != "-" && op != "*" && op != "div" && op != "mod")) {
        return std::nullopt;
    }
    auto a = integer_constant(term.arguments[0]);
    auto b = integer_constant(term.arguments[1]);
    if (!a || !b) {
        return std::nullopt;
    }
    __int128 value = 0;
    if (op == "+") {
        value = *a + *b;
    } else if (op == "-") {
        value = *a - *b;
    } else if (op == "*") {
        if ((*a > constant_bound || *a < -constant_bound) && *b != 0 && *b != 1 && *b != -1) {
            return std::nullopt;
        }
        value = *a * *b;
    } else {
        if (*b == 0) {
            return std::nullopt;
        }
        auto magnitude = *b < 0 ? -*b : *b;
        auto remainder = *a % magnitude;
        if (remainder < 0) {
            remainder += magnitude;
        }
        value = op == "mod" ? remainder : (*a - remainder) / *b;
    }
    if (value > constant_bound || value < -constant_bound) {
        return std::nullopt;
    }
    return value;
}
std::optional<bool> Generator::boolean_constant(TermId id) const {
    const auto& term = logic_.terms.at(id.value);
    if (term.sort != logic::Context::boolean) {
        return std::nullopt;
    }
    const auto& op = term.operation;
    if (term.atom) {
        if (op == "true" || op == "false") {
            return op == "true";
        }
        return std::nullopt;
    }
    if (op == "not" && term.arguments.size() == 1) {
        auto value = boolean_constant(term.arguments[0]);
        return value ? std::optional<bool>(!*value) : std::nullopt;
    }
    if ((op == "and" || op == "or" || op == "=>") && term.arguments.size() == 2) {
        auto a = boolean_constant(term.arguments[0]);
        auto b = boolean_constant(term.arguments[1]);
        if (op == "and" && ((a && !*a) || (b && !*b))) {
            return false;
        }
        if (op == "or" && ((a && *a) || (b && *b))) {
            return true;
        }
        if (op == "=>" && ((a && !*a) || (b && *b))) {
            return true;
        }
        if (!a || !b) {
            return std::nullopt;
        }
        return op == "and" ? (*a && *b) : op == "or" ? (*a || *b) : (!*a || *b);
    }
    if (op == "ite" && term.arguments.size() == 3) {
        auto condition = boolean_constant(term.arguments[0]);
        if (!condition) {
            return std::nullopt;
        }
        return boolean_constant(term.arguments[*condition ? 1 : 2]);
    }
    if ((op == "=" || op == "<" || op == "<=" || op == ">" || op == ">=") &&
        term.arguments.size() == 2) {
        if (op == "=" && logic_.terms[term.arguments[0].value].sort == logic::Context::boolean) {
            auto a = boolean_constant(term.arguments[0]);
            auto b = boolean_constant(term.arguments[1]);
            return a && b ? std::optional<bool>(*a == *b) : std::nullopt;
        }
        auto a = integer_constant(term.arguments[0]);
        auto b = integer_constant(term.arguments[1]);
        if (!a || !b) {
            return std::nullopt;
        }
        return op == "="    ? *a == *b
               : op == "<"  ? *a < *b
               : op == "<=" ? *a <= *b
               : op == ">"  ? *a > *b
                            : *a >= *b;
    }
    return std::nullopt;
}
void Generator::unfold_literal(FunctionId target, const std::vector<sem::TypeId>& types,
                               const std::vector<Value>& arguments) {
    const auto f = p_.functions[target.value];
    if (f.decreases.empty() || literal_instances_ >= options_.limits.function_unfoldings) {
        return;
    }
    for (const auto& argument : arguments) {
        if (!integer_constant(argument.term) && !boolean_constant(argument.term)) {
            return;
        }
    }
    const bool root = !literal_;
    if (root) {
        literal_root_ = 0;
    }
    if (literal_root_ >= options_.limits.literal_unfoldings) {
        return;
    }
    const bool previous_defining = defining_spec_, previous_literal = literal_;
    const auto previous_fuel = defining_fuel_;
    defining_spec_ = true;
    literal_ = true;
    defining_fuel_.reset();
    struct Restore {
        Generator& g;
        bool defining, literal;
        std::optional<DefiningFuel> fuel;
        std::map<uint32_t, uint32_t> revealed;
        sem::Substitution substitution;
        ~Restore() {
            g.defining_spec_ = defining;
            g.literal_ = literal;
            g.defining_fuel_ = fuel;
            g.fuel_ = std::move(revealed);
            g.type_substitution_ = std::move(substitution);
        }
    } restore{*this,         previous_defining, previous_literal,
              previous_fuel, std::move(fuel_),  std::move(type_substitution_)};
    fuel_.clear(); // ground instances are axioms of the whole function
    type_substitution_ = bindings(target, types);
    State state;
    state.path = truth(true);
    for (size_t i = 0; i < arguments.size(); ++i) {
        state.ghosts[f.parameters[i].value] = arguments[i];
    }
    State old = state;
    for (auto measure : f.decreases) {
        if (!integer_constant(evaluate(measure, state, old).term)) {
            return;
        }
    }
    std::vector<TermId> terms{fuel_term(0)};
    for (const auto& argument : arguments) {
        terms.push_back(argument.term);
    }
    auto application = logic_.app(instance(target, types), sort(instantiate(f.result)), terms);
    if (!unfolded_.insert(application.value).second) {
        return;
    }
    ++literal_root_;
    ++literal_instances_;
    std::vector<std::pair<TermId, Value>> returns;
    ghost(f.body, state, old, &returns);
    auto equation = truth(true);
    for (const auto& [path, value] : returns) {
        auto known = boolean_constant(path);
        if (known && !*known) {
            continue;
        }
        auto equal = logic_.equal(application, value.term);
        equation = logic_.both(equation, known ? equal : logic_.implies(path, equal));
    }
    axioms_.push_back(equation);
}
void Generator::install_spec(FunctionId target, const std::vector<sem::TypeId>& types) {
    const auto name = instance(target, types);
    if (!installed_specs_.insert(name).second) {
        return;
    }
    const auto f = p_.functions[target.value];
    struct Substituted {
        Generator& g;
        sem::Substitution previous;
        ~Substituted() {
            g.type_substitution_ = std::move(previous);
        }
    } substituted{*this, std::move(type_substitution_)};
    type_substitution_ = bindings(target, types);
    const bool with_fuel = fueled(target.value);
    std::vector<SortId> signature;
    std::string declaration = "(declare-fun " + name + " (";
    if (with_fuel) {
        signature.push_back(fuel_sort());
        declaration += " Fuel";
    }
    for (auto parameter : f.parameters) {
        auto type = sort(instantiate(p_.variables[parameter.value].type));
        signature.push_back(type);
        declaration += " " + logic_.sorts[type.value];
    }
    auto result_sort = sort(instantiate(f.result));
    declaration += ") " + logic_.sorts[result_sort.value] + ")";
    logic_.declarations.push_back(declaration);
    logic_.signature(name, {signature, result_sort});
    logic_.functions.push_back({name, {signature, result_sort}});
    if (!available_specs_.contains(target.value)) {
        return;
    }
    const bool previous = defining_spec_, previous_literal = literal_;
    const auto previous_fuel = defining_fuel_;
    auto revealed = std::move(fuel_);
    fuel_.clear(); // a definition does not depend on where it is first used
    defining_spec_ = true;
    literal_ = false;
    State state;
    state.path = truth(true);
    std::vector<TermId> arguments;
    // A nonrecursive definition is an explicit, total SMT term: stating it for every
    // argument, valid or not, is consistent and keeps model finding (consistency checks)
    // free of nested quantifiers. A recursive one terminates only on valid arguments.
    for (auto parameter : f.parameters) {
        auto type = instantiate(p_.variables[parameter.value].type);
        Value value;
        if (with_fuel) {
            value = arbitrary(type, state, "s", true);
        } else {
            value.type = type;
            value.term = fresh(type, "s", true);
        }
        state.ghosts[parameter.value] = value;
        arguments.push_back(value.term);
    }
    std::vector<TermId> binders = arguments;
    TermId fuel_variable;
    if (with_fuel) {
        fuel_variable = logic_.symbol("f" + std::to_string(++fresh_), fuel_sort(), true);
        binders.insert(binders.begin(), fuel_variable);
        auto group = spec_groups_.find(target.value);
        defining_fuel_ =
            DefiningFuel{group != spec_groups_.end() ? group->second : UINT32_MAX, fuel_variable};
    } else {
        defining_fuel_.reset();
    }
    State old = state;
    for (auto precondition : f.preconditions) {
        auto goal = evaluate(precondition, state, old);
        state.path = logic_.both(state.path, goal.term);
    }
    auto domain = state.path;
    std::vector<std::pair<TermId, Value>> returns;
    ghost(f.body, state, old, &returns);
    // Return coverage was proved with the function, before its definition became
    // available. A syntactically live remainder can be semantically unreachable.
    auto applied = arguments;
    if (with_fuel) {
        applied.insert(applied.begin(), logic_.app("fuel_succ", fuel_sort(), {fuel_variable}));
    }
    auto application = logic_.app(name, result_sort, applied);
    if (bits()) {
        // An Int-backed returned machine value takes the result's bit-vector sort.
        for (auto& [_, value] : returns) {
            value.term = coerce(value, result_sort);
        }
    }
    auto equation = truth(true);
    if (!with_fuel && domain == truth(true) && !returns.empty()) {
        // Use one total conditional expression for disjoint, exhaustive return paths.
        // Separate quantified equations prevent reliable model finding over arrays.
        auto chain = returns.back().second.term;
        for (size_t i = returns.size() - 1; i > 0; --i) {
            chain = logic_.choose(returns[i - 1].first, returns[i - 1].second.term, chain);
        }
        equation = logic_.equal(application, chain);
    } else {
        for (const auto& [path, value] : returns) {
            equation =
                logic_.both(equation, logic_.implies(path, logic_.equal(application, value.term)));
        }
        equation = logic_.implies(domain, equation);
    }
    axioms_.push_back(
        binders.empty() ? equation
                        : logic_.quantify(true, binders, equation, {{application}}, name + ".def"));
    if (with_fuel) {
        auto at_fuel = arguments;
        at_fuel.insert(at_fuel.begin(), fuel_variable);
        auto at_bottom = arguments;
        at_bottom.insert(at_bottom.begin(), fuel_term(0));
        auto any = logic_.app(name, result_sort, at_fuel);
        auto bottom = logic_.app(name, result_sort, at_bottom);
        axioms_.push_back(
            logic_.quantify(true, binders, logic_.equal(any, bottom), {{any}}, name + ".fuel"));
    }
    defining_spec_ = previous;
    literal_ = previous_literal;
    defining_fuel_ = previous_fuel;
    fuel_ = std::move(revealed);
}
void Generator::ghost(StmtId id, State& state, const State& old,
                      std::vector<std::pair<TermId, Value>>* returns) {
    if (!state.live) {
        return;
    }
    const auto statement = p_.statements.at(id.value);
    switch (statement.kind) {
    case StmtKind::Block: {
        auto saved_fuel = fuel_;
        ++ghost_depth_;
        for (auto child : statement.children) {
            ghost(child, state, old, returns);
        }
        if (--ghost_depth_) {
            fuel_ = std::move(saved_fuel);
        }
        break;
    }
    case StmtKind::Reveal:
        fuel_[statement.function.value] = statement.fuel;
        if (p_.functions[statement.function.value].opaque) {
            reveal_opaque(statement.function);
        }
        break;
    case StmtKind::Let:
    case StmtKind::Assign:
        state.ghosts[statement.variable.value] = evaluate(statement.expression, state, old);
        break;
    case StmtKind::Assert: {
        auto goal = evaluate(statement.expression, state, old);
        require(state, goal.term, "assertion", statement.span, "logical assertion must hold");
        break;
    }
    case StmtKind::Call:
        (void)evaluate(statement.expression, state, old);
        break;
    case StmtKind::If: {
        auto condition = evaluate(statement.expression, state, old);
        State first = state, second = state;
        first.path = logic_.both(state.path, condition.term);
        second.path = logic_.both(state.path, logic_.negate(condition.term));
        ghost(statement.children[0], first, old, returns);
        if (statement.children.size() > 1) {
            ghost(statement.children[1], second, old, returns);
        }
        state = merge(first, second);
        break;
    }
    case StmtKind::While: {
        for (auto invariant : statement.invariants) {
            auto goal = evaluate(invariant, state, old);
            require(state, goal.term, "invariant-entry", statement.span,
                    "loop invariant must hold initially");
        }
        State arbitrary_state = state;
        // Keep immutable snapshots; mutable ghost storage is an induction input.
        for (auto& [variable, value] : arbitrary_state.ghosts) {
            if (p_.variables[variable].mutable_variable) {
                // Ghost code may build any value: a ghost loop keeps no type invariant.
                invariants_enabled_ = false;
                value = arbitrary(value.type, arbitrary_state, "loop");
                invariants_enabled_ = true;
            }
        }
        for (auto invariant : statement.invariants) {
            auto goal = evaluate(invariant, arbitrary_state, old);
            arbitrary_state.path = logic_.both(arbitrary_state.path, goal.term);
        }
        auto previous = measure(statement.decreases, arbitrary_state, old);
        auto condition = evaluate(statement.expression, arbitrary_state, old);
        State iteration = arbitrary_state;
        iteration.path = logic_.both(iteration.path, condition.term);
        ghost(statement.children[0], iteration, old, returns);
        if (iteration.live) {
            for (auto invariant : statement.invariants) {
                auto goal = evaluate(invariant, iteration, old);
                require(iteration, goal.term, "invariant-step", statement.span,
                        "loop invariant must survive an iteration");
            }
            decreases(iteration, previous, measure(statement.decreases, iteration, old),
                      statement.span);
        }
        state = arbitrary_state;
        state.path = logic_.both(state.path, logic_.negate(condition.term));
        break;
    }
    case StmtKind::Return: {
        Value result;
        result.type = void_type;
        if (statement.expression) {
            result = evaluate(statement.expression, state, old);
        }
        if (returns) {
            returns->push_back({state.path, result});
            if (!defining_spec_) {
                postconditions(state, result);
            }
        } else {
            postconditions(state, result);
        }
        state.live = false;
        break;
    }
    }
}
}
