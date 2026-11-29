#include "collect.h"
#include <algorithm>

namespace yugo::detail {
sem::TypeId Collector::inline_handler(NodeId id) {
    const auto syntax = node(id);
    const auto enclosing = function_;
    if (sem_.functions[enclosing.value].const_function) {
        error(id, "E0351", "inline handlers are unavailable in a pure const function");
        return {};
    }
    auto path = syntax.annotation();
    auto spelling = name(node(path).name);
    auto found = protocol_names_.find(lookup_key(spelling, path));
    if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
        if (!effect_variable_misuse(path, node(path).name,
                                    "an inline handler implements a named effect")) {
            error(path, "E0701", not_an_effect(path, spelling));
        }
        return {};
    }
    auto effect = found->second;
    visible(sem_.protocols[effect.value].syntax, path);
    auto members = c_.ast.children(id);
    for (auto member : members) {
        if (node(member).kind != NodeKind::Function || (node(member).modifiers & Static)) {
            error(member, "E0706",
                  "an inline handler declares only the operations of '" + spelling + "'");
            return {};
        }
    }
    if (!members.empty() && signature_done_.contains(members.front().value)) {
        error(id, "E0706",
              "an inline handler cannot appear in a function expanded per instantiation yet");
        return {};
    }
    sem::RecordType environment;
    std::unordered_set<uint32_t> names;
    for (auto capture : c_.ast.children(syntax.captures())) {
        const auto field = node(capture);
        bool effect_capture = field.evidence_capture();
        if (!effect_capture && field.op == TokenKind::Identifier &&
            node(field.initializer()).kind == NodeKind::Name && !value_binding(field.name)) {
            auto named = protocol_names_.find(lookup_key(name(field.name), capture));
            effect_capture =
                named != protocol_names_.end() && sem_.protocols[named->second.value].effect;
        }
        if (effect_capture) {
            error(capture, "E0706",
                  "an inline handler cannot capture a handler: its operations cannot use effects");
            return {};
        }
        if (!value_capture(capture, environment, names)) {
            return {};
        }
        // A handler is an owned value (E0706 at `provide`): it cannot hold views.
        if (sem_.types.scoped(environment.fields.back().type)) {
            error(capture, "E0706",
                  "an inline handler holds owned values; capture a copy or 'consume' the value");
            return {};
        }
    }
    auto qualified =
        sem_.functions[enclosing.value].qualified_name + ".handler" + std::to_string(id.value);
    auto definition = sem_.types.record(qualified);
    sem_.types[definition].declaration = id;
    sem_.types[definition].origin = syntax.span;
    if (!sem_.functions[enclosing.value].expansion_origin) {
        sem_.types[definition].parameters = generic_context_;
    }
    sem_.types.record(definition) = std::move(environment);
    sem_.types[definition].protocols.push_back(effect);
    if (!effect_arguments_valid(path, effect)) {
        return {};
    }
    auto arguments = c_.ast.children(path);
    for (size_t i = 0; i < arguments.size(); ++i) {
        auto atom = sem_.protocols[effect.value].primary[i];
        sem_.types[definition].associated[atom.value] = {path, resolve_type(arguments[i])};
    }
    auto type = self_application(definition);
    auto outer = enclosing_bindings();
    auto& operations = handler_operations_[id.value];
    for (auto member : members) {
        auto first = sem_.functions.size();
        signed_function(member, definition);
        for (auto i = first; i < sem_.functions.size(); ++i) {
            auto& operation = sem_.functions[i];
            if (operation.syntax != member) {
                continue;
            }
            operation.inline_handler = id;
            operation.outer_bindings = outer;
            operation.expansion_origin = sem_.functions[enclosing.value].expansion_origin;
            const auto& constraints = sem_.functions[enclosing.value].constraints;
            operation.constraints.insert(operation.constraints.begin(), constraints.begin(),
                                         constraints.end());
            operation.cpu_features = sem_.functions[enclosing.value].cpu_features;
            operations.push_back(sem::FunctionId{static_cast<uint32_t>(i)});
        }
    }
    std::unordered_set<uint32_t> reported;
    check_conformance_scope(id, definition, type, {effect}, nullptr, reported);
    for (const auto& [requirement, implementation] : sem_.conformances[definition.value]) {
        if (sem_.functions[requirement].allocates && implementation) {
            sem_.functions[implementation.value].allocates = true;
        }
    }
    return type;
}

bool Collector::handler_captures_complete(const sem::Function& operation) const {
    const auto& operations = handler_operations_.at(operation.inline_handler.value);
    return std::all_of(operations.begin(), operations.end(), [&](sem::FunctionId other) {
        return sem_.functions[other.value].body_checked;
    });
}
}
