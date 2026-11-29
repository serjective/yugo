#include "collect.h"
#include "yugo/cfg/c_abi.h"
#include "yugo/cfg/layout.h"
#include <algorithm>
#include <functional>

namespace yugo::detail {
sem::TypeId Collector::resolve_dynamic_type(NodeId id) {
    const auto syntax = node(id);
    auto protocol_syntax = syntax.dynamic_protocol();
    auto spelling = name(node(protocol_syntax).name);
    if (spelling == "Call" || spelling == "CallMut" || spelling == "CallOnce") {
        return resolve_callable(id);
    }
    auto found = protocol_names_.find(lookup_key(name(node(protocol_syntax).name), id));
    if (found == protocol_names_.end()) {
        if (!effect_variable_misuse(protocol_syntax, node(protocol_syntax).name,
                                    "'any' needs one declared protocol or effect")) {
            error(protocol_syntax, "E0255", "'any' requires a declared protocol");
        }
        return {};
    }
    auto protocol = found->second;
    visible(sem_.protocols[protocol.value].syntax, id);
    sem::DynamicType data;
    data.protocol = protocol;
    data.protocol_name = sem_.protocols[protocol.value].name;
    const auto& capabilities = sem_.types.parameter(
        std::get<sem::ParameterId>(sem_.types[sem_.protocols[protocol.value].self].data));
    data.send = capabilities.send;
    data.sync = capabilities.sync;
    data.copyable = capabilities.copyable;
    data.bitwise_copyable = capabilities.bitwise_copyable;
    std::unordered_set<uint32_t> members;
    for (auto binding : c_.ast.children(id)) {
        auto member = node(binding).name;
        if (!members.insert(member.value).second) {
            error(binding, "E0255", "duplicate dynamic associated binding");
            continue;
        }
        bool effect = false;
        for (auto associated : sem_.types.protocol_associated[protocol.value]) {
            const auto& declaration = sem_.types.associated_types[associated.value];
            effect |= declaration.name == member && declaration.bounds.effect_row;
        }
        auto type = effect ? effect_set_of_type(node(binding).annotation())
                           : resolve_type(node(binding).annotation());
        data.bindings.emplace_back(member, type);
    }
    std::unordered_set<uint32_t> bounds;
    for (auto bound : c_.ast.children(syntax.constraints)) {
        auto spelling = name(node(bound).name);
        if (spelling != "Send" && spelling != "Sync") {
            error(bound, "E0255",
                  "a dynamic type permits one named protocol and Send/Sync; "
                  "declare a child protocol to combine interfaces");
        } else if (!bounds.insert(node(bound).name.value).second) {
            error(bound, "E0255", "duplicate dynamic capability bound");
        } else if (spelling == "Send") {
            data.send = true;
        } else {
            data.sync = true;
        }
    }
    auto result = sem_.types.dynamic(std::move(data));
    if (headers_complete_) {
        check_dynamic_type(result, id);
    } else {
        pending_dynamic_types_.emplace_back(result, id);
    }
    return result;
}

bool Collector::dynamic_requirement_invalid(sem::FunctionId requirement, sem::TypeId type) {
    const auto& function = sem_.functions[requirement.value];
    bool invalid = function.const_function || (node(function.syntax).modifiers & Static) ||
                   function.declared_generics() > 1;
    sem::Substitution substitutions{{function.generics.front().value, {type, {}}}};
    std::unordered_set<uint32_t> visited;
    size_t work = 0;
    std::function<bool(sem::TypeId, unsigned)> residual_self = [&](sem::TypeId input,
                                                                   unsigned depth) -> bool {
        if (++work > 65536 || depth > 256) {
            throw std::length_error("dynamic signature work/depth limit (65536/256)");
        }
        if (input == function.owner) {
            return true;
        }
        if (!input || !visited.insert(input.value).second) {
            return false;
        }
        auto metadata = sem_.types[input];
        if (metadata.kind == sem::TypeKind::Parameter) {
            auto normalized = sem_.types.substitute(input, substitutions);
            return normalized != input && residual_self(normalized, depth + 1);
        }
        for (auto argument : metadata.arguments) {
            if (argument.type && residual_self(argument.type, depth + 1)) {
                return true;
            }
        }
        switch (metadata.kind) {
        case sem::TypeKind::Reference:
        case sem::TypeKind::Pointer:
            return residual_self(sem_.types.pointer(input).element, depth + 1);
        case sem::TypeKind::Owner:
            return residual_self(sem_.types.owner(input).element, depth + 1);
        case sem::TypeKind::Span:
            return residual_self(sem_.types.span(input).element, depth + 1);
        case sem::TypeKind::Guard:
            return residual_self(sem_.types.guard(input).element, depth + 1);
        case sem::TypeKind::ManualStorage:
            return residual_self(sem_.types.manual_storage(input).element, depth + 1);
        case sem::TypeKind::Cell:
            return residual_self(sem_.types.cell(input).element, depth + 1);
        case sem::TypeKind::Array:
            return residual_self(sem_.types.array(input).element, depth + 1);
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple:
            for (auto field : sem_.types.record(input).fields) {
                if (residual_self(field.type, depth + 1)) {
                    return true;
                }
            }
            break;
        case sem::TypeKind::Enum:
            for (auto variant : sem_.types.enumeration(input).variants) {
                if (residual_self(variant.payload, depth + 1)) {
                    return true;
                }
            }
            break;
        case sem::TypeKind::Function: {
            auto signature = sem_.types.function(input);
            for (auto parameter : signature.parameters) {
                if (residual_self(parameter, depth + 1)) {
                    return true;
                }
            }
            return residual_self(signature.result, depth + 1);
        }
        case sem::TypeKind::Dynamic:
            if (auto callable = sem_.types.dynamic(input).callable_signature;
                callable && residual_self(callable, depth + 1)) {
                return true;
            }
            for (auto [_, binding] : sem_.types.dynamic(input).bindings) {
                if (residual_self(binding, depth + 1)) {
                    return true;
                }
            }
            break;
        default:
            break;
        }
        return false;
    };
    invalid |= residual_self(function.result, 0);
    for (size_t i = 1; i < function.parameters.size(); ++i) {
        invalid |= residual_self(function.parameters[i].type, 0);
    }
    return invalid;
}

void Collector::check_dynamic_type(sem::TypeId type, NodeId where) {
    if (!checked_dynamic_types_.insert(type.value).second) {
        return;
    }
    auto errors = c_.diagnostics.error_count();
    const auto data = sem_.types.dynamic(type);
    if (data.callable_signature) {
        return;
    }
    const auto protocol = sem_.protocols[data.protocol.value];
    if (!sem_.types.protocol_constants[data.protocol.value].empty()) {
        error(where, "E0255", "a protocol with associated constants cannot form an any type");
        return;
    }
    std::unordered_set<uint32_t> required;
    for (auto member : sem_.types.protocol_associated[data.protocol.value]) {
        auto declaration = sem_.types.associated_types[member.value];
        required.insert(declaration.name.value);
        auto found = std::find_if(data.bindings.begin(), data.bindings.end(),
                                  [&](const auto& b) { return b.first == declaration.name; });
        if (declaration.bounds.effect_row) {
            if (found == data.bindings.end()) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0715",
                                     "'any' of a protocol with associated effect '" +
                                         name(declaration.name) + "' needs a binding for it",
                                     node(where).span,
                                     {{node(declaration.syntax).span, "associated effect"}},
                                     {"write any P<" + name(declaration.name) +
                                      " = Effects>, or `= ()` for "
                                      "none"},
                                     {}});
            }
            continue;
        }
        if (found == data.bindings.end()) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0255",
                 "dynamic type requires an explicit binding for '" + name(declaration.name) + "'",
                 node(where).span,
                 {{node(declaration.syntax).span, "associated requirement"}},
                 {},
                 {}});
            continue;
        }
        auto actual = found->second;
        const auto& bounds = declaration.bounds;
        bool valid = actual && actual != builtin(mir::Builtin::Void) && sem_.types.sized(actual) &&
                     !sem_.types.scoped(actual);
        valid = valid && (!bounds.copyable || sem_.types.copyable(actual)) &&
                (!bounds.const_value || sem_.types.const_value(actual)) &&
                (!bounds.bitwise_copyable || sem_.types.bitwise_copyable(actual)) &&
                (!bounds.zero_valid || sem_.types.zero_valid(actual)) &&
                (!bounds.any_bits_valid || sem_.types.any_bits_valid(actual)) &&
                (!bounds.send || sem_.types.sendable(actual)) &&
                (!bounds.sync || sem_.types.shareable(actual));
        for (auto bound : bounds.protocols) {
            valid = valid && satisfies(actual, bound);
        }
        if (!valid) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0255",
                                 "dynamic associated binding must be a sized owned type satisfying "
                                 "its declared bounds",
                                 node(where).span,
                                 {{node(declaration.syntax).span, "associated requirement"}},
                                 {},
                                 {}});
        }
    }
    for (auto [member, _] : data.bindings) {
        if (!required.contains(member.value)) {
            error(where, "E0255", "unknown dynamic associated binding '" + name(member) + "'");
        }
    }
    if (failed_since(errors)) {
        return;
    }
    for (auto ancestor : protocol.closure) {
        auto self = sem_.protocols[ancestor.value].self;
        sem::Substitution substitutions{
            {std::get<sem::ParameterId>(sem_.types[self].data).value, {type, {}}}};
        check_where_constraints(sem_.protocols[ancestor.value].constraints, substitutions, where);
    }
    for (auto requirement : protocol.inherited_requirements) {
        const auto function = sem_.functions[requirement.value];
        if (std::any_of(function.parameters.begin(), function.parameters.end(),
                        [](const auto& p) { return p.convention == mir::Convention::Out; })) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0847",
                                 "protocol '" + protocol.name + "' cannot be used dynamically",
                                 node(where).span,
                                 {{function.span, "requirement with an out parameter"}},
                                 {"dynamic methods do not take out parameters yet"},
                                 {}});
            continue;
        }
        if (function.declared_generics() > 1) {
            // A witness table has one entry per requirement, not per generic instantiation.
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0255",
                 "protocol '" + protocol.name + "' cannot be used dynamically",
                 node(where).span,
                 {{function.span, "generic requirement '" + name(function.name) + "'"}},
                 {"generic requirements dispatch statically; move the operations an erased "
                  "value needs into a separate protocol without generic requirements"},
                 {}});
            continue;
        }
        if (dynamic_requirement_invalid(requirement, type)) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0255",
                                 "protocol '" + protocol.name + "' cannot be used dynamically",
                                 node(where).span,
                                 {{function.span, "static or concrete-Self requirement"}},
                                 {"use a smaller protocol containing instance methods whose "
                                  "signatures use fixed associated types instead of concrete Self"},
                                 {}});
        }
    }
}

void Collector::check_type_storage(sem::TypeId type, SourceSpan where) {
    using K = sem::TypeKind;
    auto kind = sem_.types[type].kind;
    bool valid = true;
    if (kind == K::Record || kind == K::Tuple || kind == K::Enum || kind == K::Array ||
        kind == K::ManualStorage || kind == K::Cell) {
        valid = cfg::c_pointer_only(sem_.types, type) || sem_.types.sized(type);
    } else if (kind == K::Owner) {
        auto owner = sem_.types.owner(type);
        valid = owner.kind == cfg::OwnerKind::Unique || cfg::shared_family(owner.kind) ||
                cfg::weak_family(owner.kind) || !cfg::owner_has_payload(owner.kind) ||
                sem_.types.sized(owner.element);
    } else if (kind == K::Pointer) {
        auto element = sem_.types.pointer(type).element;
        valid = thin_pointee(element);
        if (!valid && sem_.types[element].kind == K::Parameter) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0257",
                 "a raw pointer to '" + type_name(element) + "' requires a sized or thin pointee",
                 where,
                 {},
                 {"declare '" + type_name(element) +
                  ": ?Sized & Thin' to accept sized types, Void and C "
                  "pointer-only records; a pointer to a dynamic value would "
                  "need its witness table"},
                 {}});
            return;
        }
    } else if (kind == K::Span) {
        valid = sem_.types.sized(sem_.types.span(type).element);
    } else if (kind == K::Guard) {
        valid = sem_.types.sized(sem_.types.guard(type).element);
    } else if (kind == K::Function) {
        auto signature = sem_.types.function(type);
        valid =
            signature.result == builtin(mir::Builtin::Never) || sem_.types.sized(signature.result);
        for (size_t i = 0; i < signature.parameters.size(); ++i) {
            valid = valid && (signature.convention(i) != cfg::Convention::Owned ||
                              sem_.types.sized(signature.parameters[i]));
        }
    }
    if (kind == K::Record) {
        const auto& record = sem_.types.record(type);
        if (record.c_layout.explicit_layout &&
            !cfg::LayoutQuery<sem::Types, sem::TypeId>(sem_.types, c_.module.target.layout)
                 .layout(type)) {
            c_.diagnostics.error("E0803", where, "invalid imported C storage layout");
            return;
        }
        if (auto problem = simd_shape_problem(sem_.types, type); !problem.empty()) {
            c_.diagnostics.error("E0250", where, problem);
            return;
        }
    }
    if (!valid) {
        if (!where.file && sem_.types[type].declaration) {
            where = node(sem_.types[type].declaration).span;
        }
        c_.diagnostics.error("E0257", where,
                             "unsized types require Ref, MutRef, Unique, Shared or Weak "
                             "indirection; this storage requires a sized type");
    }
}

sem::TypeId Collector::dynamic_conversion(NodeId id, sem::TypeId target) {
    auto arguments = c_.ast.children(id);
    if (arguments.size() != 1 || node(arguments[0]).name) {
        error(id, "E0256", "dynamic conversion takes one unlabeled reference or owner");
        return {};
    }
    auto value = node(arguments[0]).operand();
    auto source = expression(value);
    if (!source) {
        return {};
    }
    auto kind = sem_.types[target].kind;
    bool reference = kind == sem::TypeKind::Reference;
    bool valid = sem_.types[source].kind == kind;
    sem::TypeId input, output;
    if (reference) {
        auto to = sem_.types.pointer(target);
        output = to.element;
        if (valid) {
            auto from = sem_.types.pointer(source);
            input = from.element;
            valid = !to.writable || from.writable;
        }
    } else {
        auto to = sem_.types.owner(target);
        output = to.element;
        if (valid) {
            auto from = sem_.types.owner(source);
            input = from.element;
            valid = from.kind == to.kind;
        }
    }
    if (!valid) {
        error(value, "E0256",
              "dynamic conversion preserves ownership kind and cannot add mutation");
        return {};
    }
    const auto to = sem_.types.dynamic(output);
    bool upcast = sem_.types[input].kind == sem::TypeKind::Dynamic;
    if (upcast) {
        auto from = sem_.types.dynamic(input);
        if (to.callable_signature || from.callable_signature) {
            valid = to.callable_signature && from.callable_signature &&
                    sem_.types.satisfies_callable(input, output);
        } else {
            const auto& closure = sem_.protocols[from.protocol.value].closure;
            valid = std::find(closure.begin(), closure.end(), to.protocol) != closure.end();
        }
        valid = valid && (!to.send || from.send) && (!to.sync || from.sync);
        for (auto binding : to.bindings) {
            valid = valid && std::find(from.bindings.begin(), from.bindings.end(), binding) !=
                                 from.bindings.end();
        }
    } else {
        bool deferred = (to.send || to.sync) && sem_.types.pending_frame(input);
        if (deferred) {
            pending_frame_obligations_.push_back({input, to.send, to.sync, value, {}});
        }
        valid = sem_.types.sized(input) &&
                (to.callable_signature ? sem_.types.satisfies_callable(input, output)
                                       : satisfies(input, to.protocol)) &&
                (deferred || ((!to.send || sem_.types.sendable(input)) &&
                              (!to.sync || sem_.types.shareable(input))));
        if (sem_.types.scoped(input) && sem_.types.scoped_protocols.contains(to.protocol.value) &&
            !cfg::closure_environment(sem_.types, input)) {
            valid &= reference && !sem_.types.pointer(target).writable &&
                     cfg::descriptor_shape(sem_.types, input) &&
                     cfg::readonly_view_shape(sem_.types, input);
        }
        for (auto [member, binding] : to.bindings) {
            valid = valid && sem_.types.projection(input, member, name(member)) == binding;
        }
        // A dynamic caller cannot know the size of an async answer frame.
        if (valid && async_answers(input, to.protocol)) {
            error(value, "E0717",
                  "a handler whose answers await cannot be erased to 'any " +
                      sem_.protocols[to.protocol.value].name + "'; provide it as its own type");
            return {};
        }
    }
    if (!valid) {
        Diagnostic diagnostic{Severity::Error,
                              "E0256",
                              "source does not satisfy the dynamic protocol, associated bindings "
                              "or capabilities; only ancestor upcasts may change an erased type",
                              node(value).span,
                              {},
                              {},
                              {}};
        // A concrete source that lacks a requested capability gets its reasons listed.
        if (!upcast && !sem_.types.pending_frame(input)) {
            if (to.send) {
                explain_capability(input, cfg::Capability::Send, diagnostic);
            }
            if (to.sync) {
                explain_capability(input, cfg::Capability::Sync, diagnostic);
            }
        }
        c_.diagnostics.emit(std::move(diagnostic));
    }
    if (reference && to.call_mode == cfg::CallMode::Consuming) {
        error(
            value, "E0262",
            "one-shot erasure requires an owning callback; a view cannot transfer its environment");
    }
    require_owned(value);
    info(id).resolution = upcast ? sem::Resolution::DynamicUpcast : sem::Resolution::DynamicErase;
    sem_.functions[function_.value].dynamic_conversions.push_back(id);
    return info(id).type = target;
}
} // namespace yugo::detail
