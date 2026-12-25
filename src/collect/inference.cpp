#include "collect.h"
#include <algorithm>
#include <functional>

namespace yugo::detail {
std::vector<sem::Argument> Collector::infer_arguments(
    const std::vector<sem::ParameterId>& parameters, const std::vector<NodeId>& supplied,
    const sem::Substitution& seeds, const std::vector<InferenceInput>& inputs, NodeId where,
    bool check_payload, const std::vector<sem::TypeConstraint>& relationships) {
    // Caller parameters are rigid even in recursive calls to the same declaration.
    // Only errors from this call may invalidate its inference.
    auto errors_before = c_.diagnostics.error_count();
    auto eager_before = eager_errors_;
    // A closure body checked early reports its own errors; the call can still be typed.
    auto failed = [&] {
        return c_.diagnostics.error_count() - errors_before != eager_errors_ - eager_before;
    };
    sem::Substitution bindings = seeds;
    std::unordered_set<uint32_t> variables;
    std::unordered_map<uint32_t, NodeId> origins;
    for (auto parameter : parameters) {
        variables.insert(parameter.value);
    }
    bool valid = true;
    size_t work = 0;
    auto spend = [&](unsigned depth) {
        if (!valid) {
            return false;
        }
        if (++work > 65536 || depth > 256) {
            error(where, "E0252",
                  "generic inference exceeds its comparison (65536) or depth (256) limit");
            valid = false;
        }
        return valid;
    };
    for (size_t i = 0; i < parameters.size(); ++i) {
        auto syntax = supplied[i];
        if (!syntax || node(syntax).kind == NodeKind::InferredArgument) {
            continue;
        }
        const auto& parameter = sem_.types.parameter(parameters[i]);
        sem::Argument argument;
        if (parameter.size) {
            argument.size = parameter.boolean ? resolve_flag(syntax) : resolve_size(syntax);
        } else if (node(syntax).kind != NodeKind::Type &&
                   node(syntax).kind != NodeKind::TypeMember &&
                   node(syntax).kind != NodeKind::DynamicType &&
                   node(syntax).kind != NodeKind::OpaqueResult) {
            error(syntax, "E0250", "this generic argument must be a type");
            valid = false;
        } else {
            argument.type = resolve_type(syntax);
            valid &= bool(argument.type);
        }
        bindings[parameters[i].value] = argument;
        origins[parameters[i].value] = syntax;
    }
    auto bind = [&](sem::ParameterId parameter, sem::Argument argument, NodeId origin) {
        auto [previous, inserted] = bindings.emplace(parameter.value, argument);
        if (inserted) {
            origins[parameter.value] = origin;
        } else if (previous->second != argument && valid) {
            const auto& declaration = sem_.types.parameter(parameter);
            std::vector<Label> labels{
                {node(declaration.syntax).span, "generic parameter declared here"}};
            if (auto earlier = origins.find(parameter.value); earlier != origins.end()) {
                labels.push_back(
                    {node(earlier->second).span, "previous argument fixes this parameter"});
            }
            if (declaration.brand) {
                auto extent_label = [&](sem::TypeId brand) {
                    if (!sem_.types.brand(brand)) {
                        return;
                    }
                    const auto& binder =
                        sem_.types.parameter(std::get<sem::ParameterId>(sem_.types[brand].data));
                    if (binder.syntax) {
                        auto at = node(binder.syntax);
                        labels.push_back(
                            {at.kind == NodeKind::ExtentBlock
                                 ? SourceSpan{at.span.file, at.name_offset,
                                              at.name_offset +
                                                  static_cast<uint32_t>(name(at.name).size())}
                                 : at.span,
                             "extent '" + binder.display_name + "' is declared here"});
                    }
                };
                extent_label(previous->second.type);
                extent_label(argument.type);
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0293",
                     "extent parameter '" + declaration.display_name +
                         "' takes spans of two "
                         "extents, '" +
                         type_name(previous->second.type) + "' and '" + type_name(argument.type) +
                         "'",
                     node(origin).span,
                     std::move(labels),
                     {"spans of different extents need not have the same count; name both in "
                      "one extent block: 'extent n of (a, b) { ... }'"},
                     {}});
                valid = false;
                return;
            }
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0250",
                 "conflicting inputs for generic argument '" + declaration.display_name + "'",
                 node(origin).span,
                 std::move(labels),
                 {"provide consistent input types or use an explicit conversion"},
                 {}});
            valid = false;
        }
    };
    // Inference does not solve arithmetic: defer patterns such as N / 2 until other
    // arguments bind their variables.
    struct DeferredSize {
        sem::Size pattern, actual;
        NodeId origin;
    };
    std::vector<DeferredSize> deferred_sizes;
    auto unbound_variables = [&](sem::Size size) {
        std::vector<sem::ParameterId> leaves, unbound;
        sem_.types.size_parameters(size, leaves);
        for (auto leaf : leaves) {
            if (variables.contains(leaf.value) && !bindings.contains(leaf.value)) {
                unbound.push_back(leaf);
            }
        }
        return unbound;
    };
    auto mentions_variable = [&](sem::Size size) {
        std::vector<sem::ParameterId> leaves;
        sem_.types.size_parameters(size, leaves);
        return std::any_of(leaves.begin(), leaves.end(),
                           [&](sem::ParameterId leaf) { return variables.contains(leaf.value); });
    };
    auto match_size = [&](sem::Size pattern, sem::Size actual, NodeId origin) {
        if (pattern.parameter && variables.contains(pattern.parameter.value)) {
            bind(pattern.parameter, {{}, actual}, origin);
        } else if (pattern != actual && pattern.parameter &&
                   (sem_.types.size_expression(pattern.parameter) ||
                    sem_.types.constant_extent(pattern.parameter) ||
                    sem_.types.parameter(pattern.parameter).constant_owner) &&
                   mentions_variable(pattern)) {
            deferred_sizes.push_back({pattern, actual, origin});
        } else if (pattern != actual && valid) {
            error(origin, "E0250", "fixed-array sizes disagree during generic inference");
            valid = false;
        }
    };
    std::function<bool(sem::TypeId, unsigned)> known = [&](sem::TypeId type, unsigned depth) {
        if (!type || !spend(depth)) {
            return false;
        }
        auto metadata = sem_.types[type];
        if (metadata.kind == sem::TypeKind::Parameter && !sem_.types.opaque_id(type)) {
            auto id = std::get<sem::ParameterId>(metadata.data);
            if (variables.contains(id.value)) {
                return bindings.contains(id.value);
            }
            const auto& parameter = sem_.types.parameter(id);
            if (parameter.projection_base) {
                return known(parameter.projection_base, depth + 1);
            }
            return true;
        }
        if (metadata.kind == sem::TypeKind::Dynamic) {
            auto signature = sem_.types.dynamic(type).callable_signature;
            if (signature && !known(signature, depth + 1)) {
                return false;
            }
            for (auto [_, binding] : sem_.types.dynamic(type).bindings) {
                if (!known(binding, depth + 1)) {
                    return false;
                }
            }
        } else if (metadata.definition || sem_.types.opaque_id(type)) {
            for (auto argument : metadata.arguments) {
                if (argument.type ? !known(argument.type, depth + 1)
                                  : !unbound_variables(argument.size).empty()) {
                    return false;
                }
            }
        } else if (metadata.kind == sem::TypeKind::Tuple) {
            for (auto field : sem_.types.record(type).fields) {
                if (!known(field.type, depth + 1)) {
                    return false;
                }
            }
        } else if (metadata.kind == sem::TypeKind::Enum &&
                   sem_.types.enumeration(type).family != mir::EnumFamily::User) {
            for (auto variant : sem_.types.enumeration(type).variants) {
                if (!known(variant.payload, depth + 1)) {
                    return false;
                }
            }
        } else if (metadata.kind == sem::TypeKind::Pointer ||
                   metadata.kind == sem::TypeKind::Reference) {
            return known(sem_.types.pointer(type).element, depth + 1);
        } else if (metadata.kind == sem::TypeKind::Array) {
            auto a = sem_.types.array(type);
            return known(a.element, depth + 1) && unbound_variables(a.count).empty();
        } else if (metadata.kind == sem::TypeKind::Owner) {
            return known(sem_.types.owner(type).element, depth + 1);
        } else if (metadata.kind == sem::TypeKind::Span) {
            return known(sem_.types.span(type).element, depth + 1) &&
                   (!sem_.types.span(type).brand || known(sem_.types.span(type).brand, depth + 1));
        } else if (metadata.kind == sem::TypeKind::Guard) {
            return known(sem_.types.guard(type).element, depth + 1);
        } else if (metadata.kind == sem::TypeKind::ManualStorage) {
            return known(sem_.types.manual_storage(type).element, depth + 1);
        } else if (metadata.kind == sem::TypeKind::Cell) {
            return known(sem_.types.cell(type).element, depth + 1);
        } else if (metadata.kind == sem::TypeKind::Function) {
            auto f = sem_.types.function(type);
            if (f.row && !known(f.row, depth + 1)) {
                return false;
            }
            for (auto p : f.parameters) {
                if (!known(p, depth + 1)) {
                    return false;
                }
            }
            return known(f.result, depth + 1);
        } else if (metadata.kind == sem::TypeKind::Effects) {
            auto row = sem_.types.effect_set(type).row;
            return !row || known(row, depth + 1);
        }
        return true;
    };
    struct Deferred {
        sem::TypeId pattern, actual;
        NodeId origin;
    };
    std::vector<Deferred> deferred;
    std::unordered_set<uint64_t> matched;
    std::function<void(sem::TypeId, sem::TypeId, NodeId, unsigned)> match;
    match = [&](sem::TypeId pattern, sem::TypeId actual, NodeId origin, unsigned depth) {
        if (!pattern || !actual || !spend(depth)) {
            return;
        }
        auto p = sem_.types[pattern], a = sem_.types[actual];
        if (p.kind == sem::TypeKind::Parameter &&
            variables.contains(std::get<sem::ParameterId>(p.data).value)) {
            bind(std::get<sem::ParameterId>(p.data), {actual, {}}, origin);
            return;
        }
        if (p.kind == sem::TypeKind::Parameter &&
            sem_.types.parameter(std::get<sem::ParameterId>(p.data)).projection_base) {
            if (!known(pattern, 0)) {
                deferred.push_back({pattern, actual, origin});
                return;
            }
            auto normalized = sem_.types.substitute(pattern, bindings);
            // No projection: the base does not conform, which the bound check reports
            // (E0250) once inference ends.
            if (normalized && normalized != actual) {
                mismatch(origin, normalized, actual);
                valid = false;
            }
            return;
        }
        // Equal aggregate identities may still contain this call's variables:
        // recursive calls must bind those variables to rigid caller parameters.
        if (!matched.insert((uint64_t(pattern.value) << 32) | actual.value).second) {
            return;
        }
        auto incompatible = [&] {
            mismatch(origin, sem_.types.substitute(pattern, bindings), actual);
            valid = false;
        };
        if (p.kind != a.kind) {
            incompatible();
            return;
        }
        if (p.kind == sem::TypeKind::Dynamic) {
            auto x = sem_.types.dynamic(pattern), y = sem_.types.dynamic(actual);
            if (x.protocol != y.protocol || x.send != y.send || x.sync != y.sync ||
                x.bindings.size() != y.bindings.size() || x.call_mode != y.call_mode ||
                bool(x.callable_signature) != bool(y.callable_signature)) {
                incompatible();
                return;
            }
            if (x.callable_signature) {
                match(x.callable_signature, y.callable_signature, origin, depth + 1);
            }
            for (size_t i = 0; i < x.bindings.size(); ++i) {
                if (x.bindings[i].first != y.bindings[i].first) {
                    incompatible();
                    return;
                }
                match(x.bindings[i].second, y.bindings[i].second, origin, depth + 1);
            }
        } else if (p.definition || a.definition || sem_.types.opaque_id(pattern) ||
                   sem_.types.opaque_id(actual)) {
            if (p.definition != a.definition || p.arguments.size() != a.arguments.size() ||
                sem_.types.opaque_id(pattern) != sem_.types.opaque_id(actual)) {
                incompatible();
                return;
            }
            for (size_t i = 0; i < p.arguments.size(); ++i) {
                if (p.arguments[i].type) {
                    match(p.arguments[i].type, a.arguments[i].type, origin, depth + 1);
                } else {
                    match_size(p.arguments[i].size, a.arguments[i].size, origin);
                }
            }
        } else if (p.kind == sem::TypeKind::Tuple) {
            auto x = sem_.types.record(pattern).fields, y = sem_.types.record(actual).fields;
            if (x.size() != y.size()) {
                incompatible();
                return;
            }
            for (size_t i = 0; i < x.size(); ++i) {
                match(x[i].type, y[i].type, origin, depth + 1);
            }
        } else if (p.kind == sem::TypeKind::Enum &&
                   sem_.types.enumeration(pattern).family != mir::EnumFamily::User &&
                   sem_.types.enumeration(pattern).family ==
                       sem_.types.enumeration(actual).family) {
            auto x = sem_.types.enumeration(pattern).variants,
                 y = sem_.types.enumeration(actual).variants;
            for (size_t i = 0; i < x.size(); ++i) {
                match(x[i].payload, y[i].payload, origin, depth + 1);
            }
        } else if (p.kind == sem::TypeKind::Array) {
            auto x = sem_.types.array(pattern), y = sem_.types.array(actual);
            match_size(x.count, y.count, origin);
            match(x.element, y.element, origin, depth + 1);
        } else if (p.kind == sem::TypeKind::Pointer || p.kind == sem::TypeKind::Reference) {
            auto x = sem_.types.pointer(pattern), y = sem_.types.pointer(actual);
            if (x.writable != y.writable || x.volatile_access != y.volatile_access ||
                x.owning != y.owning) {
                incompatible();
            } else {
                match(x.element, y.element, origin, depth + 1);
            }
        } else if (p.kind == sem::TypeKind::Span) {
            auto x = sem_.types.span(pattern), y = sem_.types.span(actual);
            if (x.writable != y.writable || (x.brand && !y.brand)) {
                incompatible();
            } else {
                match(x.element, y.element, origin, depth + 1);
                if (x.brand) {
                    match(x.brand, y.brand, origin, depth + 1);
                }
            }
        } else if (p.kind == sem::TypeKind::Owner) {
            auto x = sem_.types.owner(pattern), y = sem_.types.owner(actual);
            if (x.kind != y.kind) {
                incompatible();
            } else {
                match(x.element, y.element, origin, depth + 1);
            }
        } else if (p.kind == sem::TypeKind::Guard) {
            auto x = sem_.types.guard(pattern), y = sem_.types.guard(actual);
            if (x.kind != y.kind) {
                incompatible();
            } else {
                match(x.element, y.element, origin, depth + 1);
            }
        } else if (p.kind == sem::TypeKind::ManualStorage) {
            auto x = sem_.types.manual_storage(pattern), y = sem_.types.manual_storage(actual);
            if (x.initialized != y.initialized) {
                incompatible();
            } else {
                match(x.element, y.element, origin, depth + 1);
            }
        } else if (p.kind == sem::TypeKind::Cell) {
            auto x = sem_.types.cell(pattern), y = sem_.types.cell(actual);
            if (x.atomic != y.atomic) {
                incompatible();
            } else {
                match(x.element, y.element, origin, depth + 1);
            }
        } else if (p.kind == sem::TypeKind::Function) {
            auto x = sem_.types.function(pattern), y = sem_.types.function(actual);
            auto row =
                x.row ? std::get<sem::ParameterId>(sem_.types[x.row].data) : sem::ParameterId{};
            if (row && variables.contains(row.value)) {
                auto declared = x.parameters.size() - x.evidence;
                if (x.stdcall != y.stdcall || x.variadic != y.variadic || x.unsafe != y.unsafe ||
                    y.parameters.size() - y.evidence != declared) {
                    incompatible();
                    return;
                }
                for (size_t i = 0; i < declared; ++i) {
                    if (x.convention(i) != y.convention(i)) {
                        incompatible();
                        return;
                    }
                    match(x.parameters[i], y.parameters[i], origin, depth + 1);
                }
                match(x.result, y.result, origin, depth + 1);
                sem::EffectSetType rest;
                rest.row = y.row;
                for (size_t i = declared; i < y.parameters.size(); ++i) {
                    auto effect = sem_.types.dynamic(y.parameters[i]).protocol;
                    bool fixed = false;
                    for (size_t j = declared; j < x.parameters.size(); ++j) {
                        fixed |= sem_.types.dynamic(x.parameters[j]).protocol == effect;
                    }
                    if (!fixed) {
                        rest.handlers.push_back(y.parameters[i]);
                        rest.conventions.push_back(y.convention(i));
                    }
                }
                for (size_t j = declared; j < x.parameters.size(); ++j) {
                    auto effect = sem_.types.dynamic(x.parameters[j]).protocol;
                    bool present = false;
                    for (size_t i = declared; i < y.parameters.size(); ++i) {
                        present |= sem_.types.dynamic(y.parameters[i]).protocol == effect;
                    }
                    if (!present) {
                        incompatible();
                        return;
                    }
                }
                bind(row, {sem_.types.effect_set(std::move(rest)), {}}, origin);
                x = sem_.types.function(sem_.types.substitute(pattern, bindings));
                if (x.borrow_contract != y.borrow_contract ||
                    x.borrows_environment != y.borrows_environment) {
                    incompatible();
                }
                return;
            }
            if (x.stdcall != y.stdcall || x.variadic != y.variadic || x.unsafe != y.unsafe ||
                x.row != y.row || x.parameters.size() != y.parameters.size() ||
                x.conventions != y.conventions) {
                incompatible();
                return;
            }
            for (size_t i = 0; i < x.parameters.size(); ++i) {
                match(x.parameters[i], y.parameters[i], origin, depth + 1);
            }
            match(x.result, y.result, origin, depth + 1);
            x = sem_.types.function(sem_.types.substitute(pattern, bindings));
            if (x.borrow_contract != y.borrow_contract ||
                x.borrows_environment != y.borrows_environment) {
                incompatible();
            }
        } else if (pattern != actual) {
            incompatible();
        }
    };
    auto propagate = [&] {
        size_t previous;
        do {
            previous = bindings.size();
            for (auto id : parameters) {
                auto parameter = sem_.types.parameter(id);
                if (parameter.callable && bindings.contains(id.value)) {
                    auto actual = sem_.types.callable(bindings.at(id.value).type);
                    if (actual) {
                        match(sem_.types.dynamic(parameter.callable).callable_signature,
                              sem_.types.dynamic(actual).callable_signature, where, 0);
                    }
                }
                auto equivalent = parameter.equivalent;
                if (!bindings.contains(id.value) && equivalent && known(equivalent, 0)) {
                    bind(id, {sem_.types.substitute(equivalent, bindings), {}}, where);
                }
            }
            for (auto constraint : relationships) {
                if (!constraint.rhs) {
                    continue;
                }
                bool left = known(constraint.lhs, 0), right = known(constraint.rhs, 0);
                if (left && !right) {
                    match(constraint.rhs, sem_.types.substitute(constraint.lhs, bindings), where,
                          0);
                }
                if (right && !left) {
                    match(constraint.lhs, sem_.types.substitute(constraint.rhs, bindings), where,
                          0);
                }
            }
        } while (valid && previous != bindings.size());
        auto waiting = std::move(deferred);
        deferred.clear();
        for (auto item : waiting) {
            match(item.pattern, item.actual, item.origin, 0);
        }
    };
    std::vector<InferenceInput> pending;
    std::function<void(InferenceInput, unsigned)> decompose = [&](InferenceInput input,
                                                                  unsigned depth) {
        if (!spend(depth)) {
            return;
        }
        if (inferred_inputs_.contains(input.expression.value)) {
            pending.push_back(input);
            return;
        }
        const auto syntax = node(input.expression);
        // Keep formal identities here. Substitution can introduce a rigid caller
        // parameter whose ID also names a different variable in a recursive call.
        auto pattern = input.pattern;
        auto kind = sem_.types[pattern].kind;
        if (syntax.kind == NodeKind::ArrayRepeat && kind == sem::TypeKind::Array) {
            auto array = sem_.types.array(pattern);
            match_size(array.count, resolve_size(syntax.extent()), syntax.extent());
            decompose({syntax.repeat_value(), array.element}, depth + 1);
        } else if (syntax.kind == NodeKind::Array && kind == sem::TypeKind::Array) {
            auto array = sem_.types.array(pattern);
            auto children = c_.ast.children(input.expression);
            match_size(array.count, {children.size(), {}}, input.expression);
            for (auto child : children) {
                decompose({child, array.element}, depth + 1);
            }
        } else if ((syntax.kind == NodeKind::Array || syntax.kind == NodeKind::ArrayRepeat) &&
                   vector_lanes(pattern)) {
            decompose({input.expression, vector_lanes(pattern)}, depth + 1);
        } else if (syntax.kind == NodeKind::Tuple && kind == sem::TypeKind::Tuple) {
            auto fields = sem_.types.record(pattern).fields;
            auto children = c_.ast.children(input.expression);
            if (fields.size() != children.size()) {
                error(input.expression, "E0250", "tuple shape disagrees during generic inference");
                valid = false;
                return;
            }
            for (size_t i = 0; i < children.size(); ++i) {
                decompose({children[i], fields[i].type}, depth + 1);
            }
        } else {
            pending.push_back(input);
        }
    };
    for (auto input : inputs) {
        decompose(input, 0);
    }
    // 0: independently typed; 1: numeric/aggregate literal defaults; 2: needs context.
    std::function<unsigned(NodeId, unsigned)> context = [&](NodeId id, unsigned depth) -> unsigned {
        if (!spend(depth)) {
            return 2;
        }
        if (inferred_inputs_.contains(id.value)) {
            return 0;
        }
        const auto syntax = node(id);
        if (syntax.kind == NodeKind::Integer || syntax.kind == NodeKind::Floating) {
            return 1;
        }
        if (syntax.kind == NodeKind::Nil || (syntax.kind == NodeKind::Member && !syntax.base())) {
            return 2;
        }
        if (syntax.kind == NodeKind::Call && node(syntax.callee()).kind == NodeKind::Member &&
            !node(syntax.callee()).base()) {
            return 2;
        }
        if (syntax.kind == NodeKind::Unary) {
            return context(syntax.operand(), depth + 1);
        }
        if (syntax.kind == NodeKind::ArrayRepeat) {
            return context(syntax.repeat_value(), depth + 1);
        }
        if (syntax.kind == NodeKind::Tuple || syntax.kind == NodeKind::Array) {
            unsigned result = 0;
            auto children = c_.ast.children(id);
            if (syntax.kind == NodeKind::Array && children.empty()) {
                return 2;
            }
            // An array literal's first element types the rest (`[Yon.kuzey, .guney]`).
            if (syntax.kind == NodeKind::Array) {
                return context(children.front(), depth + 1);
            }
            for (auto child : children) {
                result = std::max(result, context(child, depth + 1));
            }
            return result;
        }
        return 0;
    };
    auto callable_variable = [&](sem::TypeId pattern) {
        auto metadata = sem_.types[pattern];
        if (metadata.kind != sem::TypeKind::Parameter) {
            return false;
        }
        auto id = std::get<sem::ParameterId>(metadata.data);
        return variables.contains(id.value) && sem_.types.parameter(id).callable;
    };
    std::vector<unsigned> contexts;
    for (auto input : pending) {
        auto expression = input.expression;
        auto kind = context(expression, 0);
        if (node(expression).kind == NodeKind::Closure &&
            !inferred_inputs_.contains(expression.value) &&
            ((callable_variable(input.pattern) && incomplete_closure(expression)) ||
             (sem_.types[input.pattern].kind == sem::TypeKind::Function &&
              !known(input.pattern, 0)))) {
            kind = 3;
        }
        contexts.push_back(kind);
    }
    for (unsigned phase = 0; phase < 2 && valid; ++phase) {
        propagate();
        for (size_t i = 0; i < pending.size() && valid; ++i) {
            if (contexts[i] != phase) {
                continue;
            }
            const auto input = pending[i];
            auto expected = sem_.types.substitute(input.pattern, bindings);
            // A variable of this call that nothing bound yet is no context: an `if` value
            // would join its branches against it ("expected 'T'"). The input binds it.
            if (expected && sem_.types[expected].kind == sem::TypeKind::Parameter &&
                variables.contains(std::get<sem::ParameterId>(sem_.types[expected].data).value) &&
                phase == 0) {
                expected = {};
            }
            if (phase == 1 && expected && sem_.types[expected].kind == sem::TypeKind::Parameter &&
                !local_parameter(expected)) {
                auto family = numeric_family(expected);
                bool floating = node(input.expression).kind == NodeKind::Floating;
                if (family.floats && (!family.integers || floating)) {
                    expected = builtin(mir::Builtin::F64);
                } else if (family.integers) {
                    expected = sem_.types.named(family.sign < 0 ? "UInt" : "Int");
                }
            }
            bool literal = node(input.expression).kind == NodeKind::Closure;
            if (literal) {
                callback_call_ = where;
            }
            auto actual = expression(input.expression, expected);
            callback_call_ = {};
            if (!actual || failed()) {
                return {};
            }
            if (literal && marker_mismatch(input.expression, input.pattern, actual, where)) {
                return {};
            }
            inferred_inputs_.insert(input.expression.value);
            if (!info(input.expression).no_completion) {
                match(input.pattern, actual, input.expression, 0);
            }
        }
    }
    auto unbound_in = [&](sem::TypeId type) -> sem::ParameterId {
        for (auto parameter : parameters) {
            if (bindings.contains(parameter.value)) {
                continue;
            }
            sem::Substitution probe{{parameter.value, {sem_.types.named("Int"), {}}}};
            if (sem_.types.substitute(type, probe) != type) {
                return parameter;
            }
        }
        return {};
    };
    for (size_t i = 0; i < pending.size() && valid; ++i) {
        if (contexts[i] != 3) {
            continue;
        }
        propagate();
        const auto input = pending[i];
        auto literal = input.expression;
        auto metadata = sem_.types[input.pattern];
        bool thin = metadata.kind == sem::TypeKind::Function;
        ClosureContext supplied;
        auto signature = input.pattern;
        if (!thin) {
            auto contract = sem_.types.dynamic(
                sem_.types.parameter(std::get<sem::ParameterId>(metadata.data)).callable);
            signature = contract.callable_signature;
            supplied.mode = contract.call_mode;
        }
        const auto formal = sem_.types.function(signature);
        auto written = c_.ast.children(literal);
        for (size_t p = 0; p < formal.parameters.size() - formal.evidence && valid; ++p) {
            if (p >= written.size() || node(written[p]).annotation() ||
                known(formal.parameters[p], 0)) {
                continue;
            }
            auto spelling = name(node(written[p]).name);
            Diagnostic diagnostic{Severity::Error,
                                  "E0269",
                                  "the type of closure parameter '" + spelling +
                                      "' cannot be inferred from the other arguments",
                                  node(written[p]).span,
                                  {},
                                  {"write the parameter types"},
                                  {}};
            if (auto variable = unbound_in(formal.parameters[p])) {
                const auto& declaration = sem_.types.parameter(variable);
                diagnostic.message = "the type of closure parameter '" + spelling +
                                     "' depends on '" + declaration.display_name +
                                     "', which the other arguments do not determine";
                diagnostic.labels.push_back(
                    {node(declaration.syntax).span, "generic parameter declared here"});
                diagnostic.notes = {"write the parameter types, or pass an argument that "
                                    "fixes '" +
                                    declaration.display_name + "'"};
            }
            c_.diagnostics.emit(std::move(diagnostic));
            valid = false;
        }
        if (!valid) {
            break;
        }
        supplied.signature = sem_.types.function(sem_.types.substitute(signature, bindings));
        if (!node(literal).return_type() && !known(formal.result, 0)) {
            std::vector<sem::ParameterId> result_variables;
            std::function<bool(sem::TypeId, unsigned)> shape = [&](sem::TypeId type,
                                                                   unsigned depth) {
                if (!spend(depth)) {
                    return false;
                }
                if (known(type, depth)) {
                    return true;
                }
                if (sem_.types[type].kind == sem::TypeKind::Parameter) {
                    auto parameter = std::get<sem::ParameterId>(sem_.types[type].data);
                    if (!variables.contains(parameter.value)) {
                        return false;
                    }
                    if (std::find(result_variables.begin(), result_variables.end(), parameter) ==
                        result_variables.end()) {
                        result_variables.push_back(parameter);
                    }
                    return true;
                }
                if (sem_.types[type].kind != sem::TypeKind::Enum ||
                    sem_.types.enumeration(type).family == mir::EnumFamily::User) {
                    return false;
                }
                for (const auto& variant : sem_.types.enumeration(type).variants) {
                    for (const auto& field : sem_.types.record(variant.payload).fields) {
                        if (!shape(field.type, depth + 1)) {
                            return false;
                        }
                    }
                }
                return true;
            };
            auto result = supplied.signature.result;
            if (sem_.types[result].kind == sem::TypeKind::Enum && shape(result, 0)) {
                sem::Substitution holes;
                for (auto variable : result_variables) {
                    // Fresh identities keep rigid caller parameters distinct even in
                    // recursive calls to this same generic declaration.
                    auto metadata = sem_.types.parameter(variable);
                    auto fresh = sem_.types.parameter(metadata, metadata.display_name);
                    holes.emplace(variable.value,
                                  sem::Argument{sem_.types.parameter(fresh).type, {}});
                    supplied.result_holes.insert(fresh.value);
                }
                supplied.signature.result = sem_.types.substitute(result, holes);
            } else {
                supplied.signature.result = {};
            }
        }
        auto expected = thin ? sem_.types.substitute(input.pattern, bindings) : input.pattern;
        // Inference matches the literal's type against the pattern; closure_with must not
        // compare it with a type that still mentions unbound variables.
        bool previous = closure_inference_;
        closure_inference_ = true;
        callback_call_ = where;
        auto actual =
            closure_with(literal, expected, incomplete_closure(literal) ? &supplied : nullptr);
        callback_call_ = {};
        closure_inference_ = previous;
        if (!actual || failed()) {
            return {};
        }
        if (marker_mismatch(literal, input.pattern, actual, where)) {
            return {};
        }
        inferred_inputs_.insert(literal.value);
        match(input.pattern, actual, literal, 0);
    }
    propagate();
    for (const auto& deferred : deferred_sizes) {
        if (!valid || !unbound_variables(deferred.pattern).empty()) {
            continue;
        }
        auto value = sem_.types.substitute(sem::Argument{{}, deferred.pattern}, bindings).size;
        if (auto problem = sem_.types.invalid_problem(value); !problem.empty()) {
            error(deferred.origin, "E0215",
                  problem + " ('" + sem_.types.size_name(deferred.pattern) + "')");
            valid = false;
        } else if (value != deferred.actual) {
            error(deferred.origin, "E0250",
                  "fixed-array sizes disagree during generic inference: '" +
                      sem_.types.size_name(deferred.pattern) + "' is " +
                      sem_.types.size_name(value) + " here, not " +
                      sem_.types.size_name(deferred.actual));
            valid = false;
        }
    }
    std::vector<sem::Argument> result;
    for (size_t i = 0; i < parameters.size() && valid; ++i) {
        auto id = parameters[i];
        auto found = bindings.find(id.value);
        if (found == bindings.end() && sem_.types.parameter(id).effect_row) {
            const auto& parameter = sem_.types.parameter(id);
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0713",
                 "cannot infer effect variable '" + parameter.display_name + "' from this call",
                 node(where).span,
                 {{node(parameter.syntax).span, "effect variable declared here"}},
                 {"pass a callback whose type says which effects it uses"},
                 {}});
            valid = false;
            break;
        }
        if (found == bindings.end()) {
            const auto& parameter = sem_.types.parameter(id);
            std::vector<std::string> notes{
                "supply this argument explicitly; result types do not participate in inference"};
            for (const auto& deferred : deferred_sizes) {
                auto unbound = unbound_variables(deferred.pattern);
                if (std::find(unbound.begin(), unbound.end(), id) != unbound.end()) {
                    notes.insert(notes.begin(), "inference does not solve through size "
                                                "arithmetic such as '" +
                                                    sem_.types.size_name(deferred.pattern) + "'");
                    break;
                }
            }
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0250",
                 "cannot infer generic argument '" + parameter.display_name + "' from call inputs",
                 node(supplied[i] ? supplied[i] : where).span,
                 {{node(parameter.syntax).span, "generic parameter declared here"}},
                 std::move(notes),
                 {}});
            valid = false;
            break;
        }
        if (check_payload && !seeds.contains(id.value)) {
            // Seeds are fixed by the receiver and the caller: its type checked their bounds,
            // and a constrained extension's condition is the call's own check (E0254).
            check_constraints(id, found->second, supplied[i] ? supplied[i] : where);
        } else if (found->second.type == builtin(mir::Builtin::Void)) {
            auto origin = origins.find(id.value);
            error(origin != origins.end() ? origin->second : where, "E0203",
                  "stored values cannot have type Void; use the empty tuple '()'");
            valid = false;
            break;
        }
        result.push_back(found->second);
    }
    return valid && !failed() ? result : std::vector<sem::Argument>{};
}

sem::TypeId Collector::infer_construction(sem::TypeId type, NodeId use,
                                          std::span<const NodeId> arguments, Atom variant) {
    auto parameters = sem_.types[type].parameters;
    auto builtin_parameters = builtin_call_parameters_.find(type.value);
    bool builtin_type = builtin_parameters != builtin_call_parameters_.end();
    if (builtin_type) {
        parameters = builtin_parameters->second;
    }
    if (parameters.empty()) {
        return type;
    }
    auto explicit_arguments = c_.ast.children(node(use).generics);
    if (!explicit_arguments.empty() && explicit_arguments.size() != parameters.size()) {
        error(use, "E0250", "provide every generic slot, using '_' for inferred arguments");
        return {};
    }
    std::vector<NodeId> supplied(parameters.size());
    std::copy(explicit_arguments.begin(), explicit_arguments.end(), supplied.begin());
    std::vector<sem::Field> fields;
    if (sem_.types[type].kind == sem::TypeKind::Record) {
        fields = sem_.types.record(type).fields;
    } else if (sem_.types[type].kind == sem::TypeKind::Enum && variant) {
        for (const auto& candidate : sem_.types.enumeration(type).variants) {
            if (candidate.name == name(variant)) {
                fields = sem_.types.record(candidate.payload).fields;
                break;
            }
        }
    }
    if (fields.size() != arguments.size()) {
        error(use, "E0207", "constructor arguments must match the declared fields or case payload");
        return {};
    }
    std::vector<InferenceInput> inputs;
    for (size_t i = 0; i < fields.size(); ++i) {
        if (arguments[i]) {
            inputs.push_back({node(arguments[i]).operand(), fields[i].type});
        }
    }
    auto inferred = infer_arguments(parameters, supplied, {}, inputs, use, !builtin_type);
    if (inferred.size() != parameters.size()) {
        return {};
    }
    if (!builtin_type) {
        auto applied = sem_.types.apply(type, std::move(inferred));
        check_where_constraints(sem_.types[type].constraints, sem_.types.environment(applied), use);
        return applied;
    }
    sem::Substitution substitution;
    for (size_t i = 0; i < parameters.size(); ++i) {
        substitution.emplace(parameters[i].value, inferred[i]);
    }
    return sem_.types.substitute(type, substitution);
}
} // namespace yugo::detail
