#include "collect.h"
#include "instances.h"
#include <algorithm>
#include <bit>

namespace yugo::detail {
NodeId Collector::clone_expansion(NodeId source) {
    auto& state = c_.metaprogramming;
    auto remaining = static_cast<size_t>(state.limits.instructions - state.report.instructions);
    auto before = remaining;
    std::unordered_map<uint32_t, uint32_t> map;
    NodeId result;
    auto span = node(source).span;
    try {
        result = c_.ast.clone(source, remaining, 0, synthesized_literals_.empty() ? nullptr : &map);
    } catch (const std::length_error&) {
        if (remaining) {
            throw;
        }
        throw meta::Failure(span,
                            "static expansion exhausted the compile-time instruction "
                            "budget. Reduce expansion or raise --meta-limit instructions=VALUE");
    }
    for (auto [original, copy] : map) {
        if (auto found = synthesized_literals_.find(original);
            found != synthesized_literals_.end()) {
            synthesized_literals_[copy] = found->second;
        }
    }
    auto count = before - remaining;
    auto bytes = count * (sizeof(Node) + sizeof(sem::NodeInfo));
    try {
        state.charge(bytes, span);
    } catch (meta::Failure& failure) {
        if (!expansion_bytes_.empty()) {
            auto largest = std::max_element(expansion_bytes_.begin(), expansion_bytes_.end(),
                                            [](auto& a, auto& b) { return a.second < b.second; });
            failure.trace.push_back({largest->first, "largest syntax expansion so far (" +
                                                         std::to_string(largest->second) +
                                                         " bytes across all instances)"});
        }
        throw;
    }
    expansion_bytes_[span] += bytes;
    state.report.instructions += count;
    sem_.info.resize(c_.ast.size());
    return result;
}
bool Collector::static_region(NodeId id, const std::function<void(NodeId)>* walk) {
    const auto syntax = node(id);
    sem_.functions[function_.value].has_static_regions = true;
    // Hidden handler parameters cannot be named, so no constant depends on them.
    bool generic =
        std::any_of(generic_context_.begin(), generic_context_.end(),
                    [&](auto parameter) { return !sem_.types.parameter(parameter).evidence; });
    if (generic && expansion_substitutions_.empty()) {
        sem_.functions[function_.value].staged = true;
        return false;
    }
    auto& state = c_.metaprogramming;
    meta::Expansion expansion;
    expansion.source = id;
    if (syntax.kind == NodeKind::If) {
        auto condition = evaluate_constant(syntax.condition(), builtin(mir::Builtin::Bool));
        if (!condition) {
            return false;
        }
        auto selected = state[condition].integer ? syntax.body() : syntax.else_body();
        if (selected) {
            expansion.bodies.push_back(selected);
        }
        state.expansions[id.value] = expansion;
        if (walk) {
            if (selected) {
                (*walk)(selected);
            }
            return false;
        }
        return selected && (node(selected).kind == NodeKind::Block ? block(selected)
                                                                   : check_statement(selected));
    }
    if ((syntax.marks & Mutable) ||
        (syntax.loop_pattern() && node(syntax.loop_pattern()).kind != NodeKind::PatternBinding)) {
        error(id, "E0352", "const for requires a single immutable loop binding");
        return false;
    }
    const auto range = node(syntax.condition());
    bool integer_range = range.kind == NodeKind::Binary &&
                         (range.op == TokenKind::RangeOpen || range.op == TokenKind::RangeClosed);
    int64_t first = 0;
    uint64_t count = 0;
    meta::ConstantId source;
    if (integer_range) {
        auto low = evaluate_constant(range.lhs(), sem_.types.named("Int"));
        auto high = evaluate_constant(range.rhs(), sem_.types.named("Int"));
        if (!low || !high) {
            return false;
        }
        first = std::bit_cast<int64_t>(state[low].integer);
        auto last = std::bit_cast<int64_t>(state[high].integer);
        bool closed = range.op == TokenKind::RangeClosed;
        if (first < last || (closed && first == last)) {
            count = uint64_t(last) - uint64_t(first);
            if (closed) {
                if (count == UINT64_MAX) {
                    throw meta::Failure(syntax.span, "static iteration count exceeds its limit");
                }
                ++count;
            }
        }
    } else {
        source = evaluate_constant(syntax.condition()); // Evaluate once, including empty arrays.
        if (!source) {
            return false;
        }
        if (sem_.types[state[source].type].kind != sem::TypeKind::Array) {
            error(id, "E0352", "const for requires an Int range or constant fixed array");
            return false;
        }
        count = state[source].elements.size();
    }
    if (state.report.iterations > state.limits.iterations ||
        count > state.limits.iterations - state.report.iterations) {
        throw meta::Failure(syntax.span, "static iteration limit exceeded");
    }
    state.report.iterations += count;
    enter_loop(id);
    auto errors = c_.diagnostics.error_count();
    for (uint64_t index = 0; index < count && !failed_since(errors); ++index) {
        auto body = clone_expansion(syntax.body());
        auto value = std::bit_cast<int64_t>(uint64_t(first) + index);
        expansion.bodies.push_back(body);
        expansion.iterations.push_back(value);
        Node constant{NodeKind::Constant, syntax.span};
        constant.name = syntax.name;
        auto binding = c_.ast.add(constant);
        sem_.info.resize(c_.ast.size());
        meta::ConstantId element;
        if (integer_range) {
            meta::Value number;
            number.type = sem_.types.named("Int");
            number.integer = std::bit_cast<uint64_t>(value);
            element = state.intern(number, syntax.span);
        } else {
            element = state[source].elements[index];
        }
        state.resolved[binding.value] = element;
        info(binding).type = state[element].type;
        scopes_.emplace_back();
        scopes_.back().constants.emplace(syntax.name.value, binding);
        auto labels = c_.diagnostics.context_labels.size();
        c_.diagnostics.context_labels.push_back(
            {syntax.span,
             (integer_range ? "in const for iteration '" + name(syntax.name) + " = " +
                                  std::to_string(value) + "'"
                            : "in const for array iteration " + std::to_string(index))});
        if (walk) {
            (*walk)(body);
        } else {
            block(body, false);
        }
        c_.diagnostics.context_labels.resize(labels);
        scopes_.pop_back();
    }
    exit_loop();
    state.expansions[id.value] = std::move(expansion);
    // Lowering checks actual expanded fallthrough. A static loop can break before
    // a syntactic return, so declaration checking does not infer totality here.
    return false;
}
sem::FunctionId Collector::expand(sem::FunctionId source,
                                  const std::vector<sem::Argument>& arguments, SourceSpan origin,
                                  std::span<const SourceSpan> requested) {
    auto original = sem_.functions.at(source.value);
    if (!original.staged && !original.dependent_metadata &&
        (arguments.empty() || !original.const_function)) {
        return source;
    }
    std::string key = std::to_string(source.value);
    for (auto argument : arguments) {
        key += argument.type ? ":t" + std::to_string(argument.type.value)
                             : ":n" + std::to_string(argument.size.value);
    }
    if (auto found = expanded_functions_.find(key); found != expanded_functions_.end()) {
        return found->second;
    }
    if (arguments.size() != original.generics.size() ||
        expanded_functions_.size() >= specialization_limit) {
        throw meta::Failure(origin, "invalid or excessive staged specialization request");
    }
    auto saved_substitutions = std::move(expansion_substitutions_);
    auto saved_parameters = std::move(expansion_parameters_);
    expansion_substitutions_.clear();
    for (size_t i = 0; i < arguments.size(); ++i) {
        expansion_substitutions_.emplace(original.generics[i].value, arguments[i]);
    }
    expansion_parameters_ = original.generics;
    auto concrete = original;
    concrete.syntax = clone_expansion(original.syntax);
    concrete.generics.clear();
    concrete.locals = {sem::Local{}};
    concrete.bindings.clear();
    concrete.calls.clear();
    concrete.dynamic_conversions.clear();
    concrete.callable_calls.clear();
    concrete.staged = false;
    concrete.dependent_metadata = false;
    concrete.body_checked = false;
    concrete.expansion_origin = source;
    concrete.result = sem_.types.substitute(original.result, expansion_substitutions_);
    concrete.owner = sem_.types.substitute(original.owner, expansion_substitutions_);
    for (auto& parameter : concrete.parameters) {
        parameter.type = sem_.types.substitute(parameter.type, expansion_substitutions_);
    }
    for (auto& entry : concrete.evidence) {
        entry.type = sem_.types.substitute(entry.type, expansion_substitutions_);
    }
    concrete.hidden_generics = 0;
    concrete.root_handlers.clear();
    sem::FunctionId result{static_cast<uint32_t>(sem_.functions.size())};
    std::string identity = "expansion:" + original.symbol;
    for (const auto& argument : arguments) {
        identity += ":" + identities_.argument(argument);
    }
    concrete.symbol = derived_symbol(stable_symbol(original.qualified_name, identity));
    sem_.functions.push_back(std::move(concrete));
    expanded_functions_.emplace(key, result);
    auto labels = c_.diagnostics.context_labels.size();
    c_.diagnostics.context_labels.push_back({origin, "requested by this staged instantiation"});
    for (auto span : requested) {
        c_.diagnostics.context_labels.push_back({span, "requested by this instantiation"});
    }
    try {
        ensure_body(result);
        // Closures lifted from the expansion: Collect's body loop may have finished.
        for (auto i = result.value + 1; i < sem_.functions.size(); ++i) {
            if (sem_.functions[i].expansion_origin == source) {
                ensure_body(sem::FunctionId{i});
            }
        }
        c_.diagnostics.context_labels.resize(labels);
    } catch (meta::Failure& failure) {
        c_.diagnostics.context_labels.resize(labels);
        if (failure.trace.size() < 16) {
            failure.trace.push_back({origin, "requested by this staged instantiation"});
        }
        for (auto span : requested) {
            if (failure.trace.size() < 16) {
                failure.trace.push_back({span, "requested by this instantiation"});
            }
        }
        // Editors continue after the failure: nothing may check the abandoned closures
        // outside the expansion, or under its substitutions.
        for (auto i = result.value + 1; i < sem_.functions.size(); ++i) {
            auto& function = sem_.functions[i];
            if (function.expansion_origin == source && !function.body_checked) {
                function.body_checked = function.body_errors = true;
            }
        }
        expansion_substitutions_ = std::move(saved_substitutions);
        expansion_parameters_ = std::move(saved_parameters);
        throw;
    }
    expansion_substitutions_ = std::move(saved_substitutions);
    expansion_parameters_ = std::move(saved_parameters);
    return result;
}
} // namespace yugo::detail
