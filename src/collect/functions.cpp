#include "../async_policy.h"
#include "collect.h"
#include "yugo/cfg/c_abi.h"
#include <algorithm>

namespace yugo::detail {
std::optional<Collector::AppliedSignature> Collector::apply_signature(sem::FunctionId target,
                                                                      sem::TypeId owner, NodeId use,
                                                                      NodeId call,
                                                                      bool erased_handlers) {
    const auto& declaration = sem_.functions[target.value];
    if constexpr (!user_async_enabled) {
        if (!check_async_api(declaration.syntax, use, declaration.owner)) {
            return {};
        }
    }
    AppliedSignature signature;
    std::vector<sem::Argument> handlers;
    for (const auto& entry : declaration.evidence) {
        if (entry.row) {
            continue;
        }
        if (entry.region) {
            if (erased_handlers) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0276",
                                     "'" + declaration.qualified_name +
                                         "' uses the ambient region, so it cannot be a "
                                         "function value yet",
                                     node(use).span,
                                     {{declaration.span, "declared 'uses region' here"}},
                                     {"call it directly, or wrap the call in a closure that "
                                      "captures [region]"},
                                     {}});
                return {};
            }
            const auto* scope = region_for(call ? call : use);
            if (!scope) {
                return {};
            }
            signature.evidence.push_back(scope->source);
            continue;
        }
        if (entry.owned) {
            if (erased_handlers ||
                !owned_evidence(declaration, entry, call ? call : use, signature.evidence)) {
                return {};
            }
            continue;
        }
        if (erased_handlers) {
            handlers.push_back({effect_object(entry.effect), {}});
            continue;
        }
        const auto* scope = evidence_for(entry.effect, call ? call : use);
        if (!scope) {
            return {};
        }
        handlers.push_back({scope->handler, {}});
        signature.evidence.push_back(scope->source);
    }
    const size_t hidden = declaration.hidden_generics;
    signature.name = declaration.qualified_name;
    signature.result = declaration.result;
    signature.parameters = declaration.parameters;
    signature.unsafe = declaration.unsafe;
    signature.variadic = declaration.variadic;
    signature.stdcall = declaration.stdcall;
    const auto method_syntax = c_.ast.children(node(use).generics);
    if (owner && sem_.types[owner].kind == sem::TypeKind::Dynamic && declaration.requirement) {
        if (!method_syntax.empty()) {
            error(use, "E0255", "dynamic requirements do not take method type arguments");
            return {};
        }
        sem::Substitution substitutions{{declaration.generics.front().value, {owner, {}}}};
        signature.arguments = {{owner, {}}};
        // Dynamic dispatch erases Self, but the call still supplies each effect handler.
        // Keep the complete argument list for the analysis signature and its evidence.
        signature.arguments.insert(signature.arguments.end(), handlers.begin(), handlers.end());
        for (size_t e = 0; e < hidden; ++e) {
            substitutions.emplace(
                declaration.generics[declaration.generics.size() - hidden + e].value, handlers[e]);
        }
        for (auto& parameter : signature.parameters) {
            parameter.type = sem_.types.substitute(parameter.type, substitutions);
        }
        signature.result = sem_.types.substitute(signature.result, substitutions);
        return signature;
    }
    size_t inherited = 0;
    bool infer_owner = owner && !sem_.types[owner].parameters.empty();
    sem::Substitution seeds;
    auto parameters = declaration.generics;
    bool protocol_owner = declaration.requirement && infer_owner;
    if (protocol_owner) {
        parameters = sem_.types[owner].parameters;
        inherited = parameters.size();
        parameters.insert(parameters.end(), declaration.generics.begin() + 1,
                          declaration.generics.end() - hidden);
        auto formal_self = declaration.generics.front();
        sem::Substitution self{{formal_self.value, {self_application(owner), {}}}};
        for (auto& parameter : signature.parameters) {
            parameter.type = sem_.types.substitute(parameter.type, self);
        }
        signature.result = sem_.types.substitute(signature.result, self);
    } else if (declaration.requirement) {
        inherited = 1;
        seeds.emplace(parameters.front().value, sem::Argument{owner, {}});
    } else if (declaration.owner) {
        auto definition = sem_.types[owner].definition ? sem_.types[owner].definition : owner;
        inherited = sem_.types[definition].parameters.size();
        if (!infer_owner) {
            for (size_t i = 0; i < inherited; ++i) {
                seeds.emplace(parameters[i].value, sem_.types[owner].arguments[i]);
            }
        }
    }
    if (!protocol_owner) {
        for (size_t e = 0; e < hidden; ++e) {
            seeds.emplace(parameters[parameters.size() - hidden + e].value, handlers[e]);
        }
    }
    // Effect variables are never written in `<...>`: calls infer them from callback types.
    const size_t own_end = parameters.size() - (protocol_owner ? 0 : hidden);
    size_t rows = 0;
    for (size_t i = inherited; i < own_end; ++i) {
        rows += sem_.types.parameter(parameters[i]).effect_row;
    }
    if (rows && !call) {
        error(use, "E0713",
              "'" + declaration.qualified_name +
                  "' forwards an effect variable, so it can be called but not used as a "
                  "function value");
        return {};
    }
    size_t own_count = own_end - inherited - rows;
    if ((!method_syntax.empty() && method_syntax.size() != own_count) ||
        (!call && method_syntax.size() != own_count)) {
        error(use, "E0250",
              "expected " + std::to_string(own_count) +
                  " generic arguments; provide every slot, using '_' only in calls");
        return {};
    }
    std::vector<NodeId> supplied(parameters.size());
    for (size_t i = inherited, k = 0; i < own_end && k < method_syntax.size(); ++i) {
        if (!sem_.types.parameter(parameters[i]).effect_row) {
            supplied[i] = method_syntax[k++];
        }
    }
    if (infer_owner) {
        const auto owner_syntax = c_.ast.children(node(node(use).base()).generics);
        if (!owner_syntax.empty() && owner_syntax.size() != inherited) {
            error(node(use).base(), "E0250",
                  "provide every owner generic slot, using '_' for inference");
            return {};
        }
        std::copy(owner_syntax.begin(), owner_syntax.end(), supplied.begin());
    }
    bool infer = infer_owner || method_syntax.size() != own_count || rows;
    for (auto argument : method_syntax) {
        infer |= node(argument).kind == NodeKind::InferredArgument;
    }
    if (infer && call) {
        std::vector<InferenceInput> inputs;
        // Omitted defaults have concrete types: they never drive inference.
        const auto syntax = sem_.slots(call, c_.ast.children(call));
        size_t offset = declaration.owner && !(node(declaration.syntax).modifiers & Static) ? 1 : 0;
        if (signature.parameters.size() != syntax.size() + offset) {
            error(call, "E0207", "call arguments must match the declared parameter count");
            return {};
        }
        for (size_t i = 0; i < syntax.size(); ++i) {
            if (!syntax[i]) {
                continue;
            }
            auto value = node(syntax[i]).operand();
            const auto& parameter = signature.parameters[i + offset];
            if (parameter.convention == mir::Convention::Inout &&
                node(value).kind == NodeKind::Unary && node(value).op == TokenKind::Amp) {
                value = node(value).operand();
            }
            if (parameter.convention == mir::Convention::Out &&
                node(value).kind == NodeKind::Unary && node(value).op == TokenKind::Out) {
                value = node(value).operand();
            }
            inputs.push_back({value, parameter.type});
        }
        signature.arguments = infer_arguments(parameters, supplied, seeds, inputs, call, true,
                                              declaration.constraints);
        if (signature.arguments.size() != parameters.size()) {
            return {};
        }
    } else {
        for (size_t i = 0; i < inherited; ++i) {
            signature.arguments.push_back(seeds.at(parameters[i].value));
        }
        std::vector<sem::ParameterId> own(parameters.begin() + inherited,
                                          parameters.end() - (protocol_owner ? 0 : hidden));
        auto explicit_arguments = generic_arguments(own, method_syntax, use);
        if (explicit_arguments.size() != own.size()) {
            return {};
        }
        signature.arguments.insert(signature.arguments.end(), explicit_arguments.begin(),
                                   explicit_arguments.end());
        if (!protocol_owner) {
            signature.arguments.insert(signature.arguments.end(), handlers.begin(), handlers.end());
        }
    }
    sem::Substitution substitutions;
    for (size_t i = 0; i < parameters.size(); ++i) {
        substitutions.emplace(parameters[i].value, signature.arguments[i]);
    }
    sem::TypeId concrete_owner;
    if (protocol_owner) {
        concrete_owner = sem_.types.apply(
            owner, std::vector<sem::Argument>(signature.arguments.begin(),
                                              signature.arguments.begin() + inherited));
        substitutions.emplace(declaration.generics.front().value,
                              sem::Argument{concrete_owner, {}});
    }
    check_callable_constraints(parameters, signature.arguments, use);
    if (declaration.extension && node(declaration.extension).constraints.count) {
        check_member_condition(declaration, substitutions, use);
    } else {
        check_where_constraints(declaration.constraints, substitutions, use);
    }
    for (auto& parameter : signature.parameters) {
        parameter.type = sem_.types.substitute(parameter.type, substitutions);
    }
    signature.result = sem_.types.substitute(signature.result, substitutions);
    std::string invalid;
    if (sem_.types.invalid_sizes()) {
        invalid = sem_.types.invalid_size(signature.result);
        for (size_t i = 0; i < signature.parameters.size() && invalid.empty(); ++i) {
            invalid = sem_.types.invalid_size(signature.parameters[i].type);
        }
    }
    if (!invalid.empty()) {
        error(use, "E0215", invalid + " in this call's signature");
        return {};
    }
    bool forwards = std::any_of(declaration.evidence.begin(), declaration.evidence.end(),
                                [](const auto& entry) { return bool(entry.row); });
    if (forwards && call && !row_handlers(declaration, substitutions, signature, call)) {
        return {};
    }
    if (protocol_owner) {
        std::vector<sem::Argument> arguments{{concrete_owner, {}}};
        arguments.insert(arguments.end(), signature.arguments.begin() + inherited,
                         signature.arguments.end());
        arguments.insert(arguments.end(), handlers.begin(), handlers.end());
        signature.arguments = std::move(arguments);
    }
    return signature;
}
bool Collector::row_handlers(const sem::Function& declaration,
                             const sem::Substitution& substitutions, AppliedSignature& signature,
                             NodeId call) {
    sem::Module::RowArguments forwarded;
    for (const auto& entry : declaration.evidence) {
        if (!entry.row) {
            continue;
        }
        auto bound = sem_.types.substitute(entry.type, substitutions);
        if (sem_.types[bound].kind != sem::TypeKind::Effects) {
            if (!sem_.types.effect_row(bound)) {
                error(call, "E0713",
                      "cannot infer effect variable '" +
                          sem_.types.parameter(entry.row).display_name + "' from this call");
                return false;
            }
            if (!forwarded_row(bound, call)) {
                return false;
            }
            continue;
        }
        const auto set = sem_.types.effect_set(bound);
        for (size_t h = 0; h < set.handlers.size(); ++h) {
            auto effect = sem_.types.dynamic(set.handlers[h]).protocol;
            bool fixed = std::any_of(declaration.evidence.begin(), declaration.evidence.end(),
                                     [&](const auto& other) { return other.effect == effect; });
            if (fixed && set.conventions[h] == mir::Convention::Inout) {
                error(call, "E0713",
                      "'" + declaration.qualified_name + "' uses '" +
                          sem_.protocols[effect.value].name +
                          "' and also forwards it through an effect variable; an effect with "
                          "mutating operations can be lent only once per call");
                return false;
            }
            auto argument = handler_argument(call, set.handlers[h], set.conventions[h]);
            if (!argument) {
                return false;
            }
            forwarded.known.emplace_back(effect, argument);
        }
        if (set.row && !forwarded_row(set.row, call)) {
            return false;
        }
    }
    signature.row = std::move(forwarded);
    return true;
}
bool Collector::c_compatible(sem::TypeId type, unsigned depth) {
    (void)depth;
    return cfg::c_compatible(sem_.types, type);
}
sem::TypeId Collector::function_value(NodeId expression) {
    auto syntax = node(expression);
    sem::FunctionId target;
    sem::TypeId owner;
    if (syntax.kind == NodeKind::Name) {
        target = named_function(name(syntax.name), expression);
    } else if (syntax.kind == NodeKind::Member && syntax.base()) {
        auto base = node(syntax.base());
        if (base.kind == NodeKind::Name && !value_binding(base.name) &&
            imported_module(base.name, expression)) {
            target = named_function(name(base.name) + "." + name(syntax.name), expression);
        } else if (auto type = expression_type(syntax.base())) {
            owner = type;
            auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
            auto found = methods_.find(type_name(definition) + "." + name(syntax.name));
            if (found != methods_.end()) {
                target = found->second;
                visible(sem_.functions[target.value].syntax, expression);
            } else {
                target = protocol_method(type, syntax.name, expression);
            }
            if (target) {
                if (!(node(sem_.functions[target.value].syntax).modifiers & Static)) {
                    error(expression, "E0260",
                          "an instance method requires a receiver; use an explicit closure to "
                          "capture it");
                    return {};
                }
            }
        }
    }
    if (!target) {
        return {};
    }
    if (sem_.functions[target.value].primitive != sem::Primitive::None ||
        sem_.functions[target.value].qualified_name == "core.static_map") {
        error(expression, "E0270",
              "compiler primitives cannot form function values; use a source wrapper");
        return {};
    }
    if (sem_.functions[target.value].naked && !sem_.functions[target.value].exported &&
        !sym_operand_) {
        error(expression, "E0827",
              "a naked code block is named only by sym operands: it has no calling convention");
        return {};
    }
    if (sem_.functions[target.value].async) {
        if constexpr (!user_async_enabled) {
            if (!check_async_api(sem_.functions[target.value].syntax, expression)) {
                return {};
            }
        }
        error(expression, "E0263",
              "async functions cannot form function values; call one to create its future, or "
              "wrap the call in a closure");
        return {};
    }
    if (sem_.functions[target.value].generator) {
        error(expression, "E0230",
              "generators cannot form function values; call one to create its iterator, or "
              "wrap the call in a closure");
        return {};
    }
    if (sem_.functions[target.value].requesting) {
        error(expression, "E0717",
              "a function that uses a suspending effect cannot form a function value; await a "
              "call of it");
        return {};
    }
    if (sem_.functions[target.value].yielding) {
        error(expression, "E0230",
              "a function that uses Yield<T> cannot form a function value; await a call of it "
              "from a generator");
        return {};
    }
    if (sem_.functions[target.value].gpu_entry) {
        return kernel_reference(expression, target);
    }
    auto applied = apply_signature(target, owner, expression, {}, true);
    if (!applied) {
        return {};
    }
    auto& signature = *applied;
    sem::FunctionType type;
    type.result = signature.result;
    type.unsafe = signature.unsafe;
    type.variadic = signature.variadic;
    type.stdcall = signature.stdcall;
    sem::Substitution substitutions;
    const auto& declaration = sem_.functions[target.value];
    for (size_t p = 0; p < declaration.generics.size(); ++p) {
        substitutions[declaration.generics[p].value] = signature.arguments[p];
    }
    type.borrow_contract = sem::effective_borrow_contract(sem_.types, declaration, substitutions);
    for (auto parameter : signature.parameters) {
        type.parameters.push_back(parameter.type);
        type.conventions.push_back(parameter.convention);
    }
    for (const auto& entry : sem_.functions[target.value].evidence) {
        type.parameters.push_back(effect_object(entry.effect));
        type.conventions.push_back(entry.convention);
        ++type.evidence;
    }
    cfg::specialize_function_contract(sem_.types, type);
    require_cpu_features(target, expression, true);
    info(expression).resolution = sem::Resolution::FunctionValue;
    info(expression).target = target.value;
    info(expression).arguments = std::move(signature.arguments);
    info(expression).type = sem_.types.function(std::move(type));
    sem_.functions[function_.value].calls.push_back(expression);
    return info(expression).type;
}
sem::TypeId Collector::indirect_call(NodeId id, sem::TypeId callable) {
    if (callable && sem_.types[callable].kind == sem::TypeKind::Record &&
        sem_.types.record(callable).closure) {
        return closure_call(id, callable);
    }
    if (callable && sem_.types[callable].kind != sem::TypeKind::Function) {
        auto contract = sem_.types.callable(callable);
        if (sem_.types[callable].kind == sem::TypeKind::Owner &&
            sem_.types.owner(callable).kind == cfg::OwnerKind::Unique) {
            auto element = sem_.types.owner(callable).element;
            if (sem_.types[element].kind == sem::TypeKind::Dynamic &&
                sem_.types.dynamic(element).call_mode == cfg::CallMode::Consuming) {
                contract = element;
            }
        }
        if (contract) {
            return callable_call(id, callable, contract);
        }
    }
    if (silence(!callable)) {
        return {};
    }
    if (sem_.types[callable].kind != sem::TypeKind::Function) {
        error(node(id).callee(), "E0260", "this value is not a function pointer");
        return {};
    }
    auto signature = sem_.types.function(callable);
    auto arguments = c_.ast.children(id);
    // Handler parameters (`uses`) are supplied from the handlers in scope, not written.
    auto declared = signature.parameters.size() - signature.evidence;
    if (arguments.size() < declared || (!signature.variadic && arguments.size() != declared)) {
        error(id, "E0207", "function pointer expects " + std::to_string(declared) + " arguments");
        return {};
    }
    if (node(node(id).callee()).generics.count) {
        error(id, "E0260", "a function pointer already has a concrete signature");
    }
    if (signature.unsafe) {
        require_unsafe(id);
    }
    for (size_t i = 0; i < arguments.size(); ++i) {
        if (i >= declared) {
            c_variadic_argument(arguments[i]);
            continue;
        }
        auto argument = node(arguments[i]);
        if (argument.name) {
            error(arguments[i], "E0207", "function pointer arguments are unlabeled");
        }
        auto value = argument.operand();
        auto mode = signature.convention(i);
        if (mode == mir::Convention::Out && !(value = out_argument(value))) {
            continue;
        }
        if (mode == mir::Convention::Inout) {
            if (node(value).kind != NodeKind::Unary || node(value).op != TokenKind::Amp) {
                error(value, "E0207", "pass an inout argument using '&'");
                continue;
            }
            value = node(value).operand();
        }
        auto actual = expression(value, signature.parameters[i]);
        if (mode == mir::Convention::Inout) {
            mismatch(value, signature.parameters[i], actual);
        } else {
            value_mismatch(value, signature.parameters[i], actual);
        }
        if (mode == mir::Convention::Owned) {
            require_owned(value);
        } else if (mode == mir::Convention::Inout && !info(value).place) {
            if (!exclusive_column_row(value, "an inout argument")) {
                error(value, "E0216", "an inout argument requires named mutable storage");
            }
        } else if (mode == mir::Convention::Inout && !info(value).writable) {
            error(value, "E0206", "an inout argument requires mutable storage");
        }
        if (mode == mir::Convention::Inout) {
            mark_written(value);
        } else if (mode == mir::Convention::Out) {
            out_target(value);
        }
    }
    if (!effect_arguments(id, evidence_parameters(signature), signature.row)) {
        return {};
    }
    info(id).resolution = sem::Resolution::IndirectCall;
    return info(id).type = signature.result;
}
} // namespace yugo::detail
