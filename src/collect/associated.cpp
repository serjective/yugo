#include "collect.h"
#include <algorithm>

namespace yugo::detail {
void Collector::resolve_bounds(sem::GenericParameter& parameter, std::span<const NodeId> bounds) {
    for (auto bound : bounds) {
        auto spelling = name(node(bound).name);
        if (node(bound).kind != NodeKind::Type || !c_.ast.children(bound).empty()) {
            error(bound, "E0254", "a bound names a protocol or capability without arguments");
            continue;
        }
        if (node(bound).marks & MaybeScoped) {
            if (parameter.maybe_scoped) {
                error(bound, "E0254", "duplicate '?Owned' associated bound");
            }
            parameter.maybe_scoped = true;
        } else if (node(bound).op == TokenKind::Question && spelling == "Movable") {
            if (parameter.maybe_immovable) {
                error(bound, "E0254", "duplicate '?Movable' associated bound");
            }
            parameter.maybe_immovable = true;
        } else if (spelling == "ConstValue") {
            parameter.const_value = true;
            parameter.copyable = true;
        } else if (spelling == "Copyable" || spelling == "BitwiseCopyable") {
            parameter.copyable = true;
            parameter.bitwise_copyable |= spelling == "BitwiseCopyable";
        } else if (sem::reflection_marker(spelling).read) {
            parameter.reflection.merge(sem::reflection_marker(spelling));
        } else if (spelling == "Send" || spelling == "Sync") {
            parameter.send |= spelling == "Send";
            parameter.sync |= spelling == "Sync";
        } else if (spelling == "AtomicValue" || spelling == "AtomicInteger") {
            parameter.atomic_value = true;
            parameter.atomic_integer |= spelling == "AtomicInteger";
            parameter.copyable = true;
            parameter.bitwise_copyable = true;
        } else if (spelling == "IntegerBits" || spelling == "FloatingBits") {
            parameter.integer_bits |= spelling == "IntegerBits";
            parameter.floating_bits |= spelling == "FloatingBits";
            parameter.copyable = true;
            parameter.bitwise_copyable = true;
        } else if (spelling == "ZeroValid") {
            parameter.zero_valid = true;
        } else if (spelling == "AnyBitsValid") {
            parameter.any_bits_valid = parameter.zero_valid = true;
            parameter.copyable = parameter.bitwise_copyable = true;
        } else if (auto found = protocol_names_.find(lookup_key(spelling, bound));
                   found != protocol_names_.end()) {
            visible(sem_.protocols[found->second.value].syntax, bound);
            parameter.protocols.push_back(found->second);
        } else {
            error(bound, "E0254", "unknown protocol bound '" + spelling + "'");
        }
    }
    inherit_capabilities(parameter);
}

void Collector::declare_associated_types() {
    for (uint32_t p = 1; p < sem_.protocols.size(); ++p) {
        const auto& protocol = sem_.protocols[p];
        std::unordered_set<uint32_t> names;
        for (auto generic : c_.ast.children(node(protocol.syntax).generics)) {
            if (!protocol.effect) {
                break;
            }
            const auto& syntax = node(generic);
            if (reserved_type_name(name(syntax.name)) || !names.insert(syntax.name.value).second) {
                error(generic, "E0253", "invalid or duplicate effect type parameter");
                continue;
            }
            if (syntax.annotation() || (syntax.marks & ValueParameter) ||
                syntax.effect_parameter()) {
                error(generic, "E0253",
                      "an effect's type parameter is a name without bounds, 'const' or 'effect'");
            }
            sem::AssociatedType declaration;
            declaration.syntax = generic;
            declaration.name = syntax.name;
            declaration.protocol = sem::ProtocolId{p};
            declaration.bounds.syntax = generic;
            declaration.bounds.display_name = name(syntax.name);
            auto bounds = sem_.types.parameter(declaration.bounds,
                                               protocol.name + "." + name(syntax.name) + " bounds");
            declared_parameters_.push_back(bounds);
            auto id = sem::AssociatedId{static_cast<uint32_t>(sem_.types.associated_types.size())};
            sem_.types.associated_types.push_back(std::move(declaration));
            sem_.types.protocol_associated[p].push_back(id);
        }
        for (auto member : c_.ast.children(protocol.syntax)) {
            const auto& syntax = node(member);
            if (syntax.kind != NodeKind::AssociatedType) {
                continue;
            }
            if (syntax.modifiers || syntax.attributes.count ||
                reserved_type_name(name(syntax.name)) || !names.insert(syntax.name.value).second) {
                error(member, "E0253", "invalid or duplicate associated type declaration");
                continue;
            }
            sem::AssociatedType declaration;
            declaration.syntax = member;
            declaration.name = syntax.name;
            declaration.protocol = sem::ProtocolId{p};
            declaration.bounds.syntax = member;
            declaration.bounds.display_name = name(syntax.name);
            declaration.bounds.effect_row = syntax.associated_effect();
            if (!declaration.bounds.effect_row) {
                resolve_bounds(declaration.bounds, c_.ast.children(member));
            }
            if (protocol.scoped && declaration.bounds.maybe_scoped) {
                error(member, "E0254",
                      "scoped associated types are not supported in '?Owned' protocols");
                sem_.protocols[p].poisoned = true;
            }
            for (auto bound : declaration.bounds.protocols) {
                if (exposes(node(protocol.syntax).modifiers,
                            node(sem_.protocols[bound.value].syntax).modifiers)) {
                    error(member, "E0242",
                          exposure(node(protocol.syntax).modifiers, "associated requirement",
                                   "protocol bounds"));
                }
            }
            // Check a declared composition even when no body ever projects it.
            // One archetype per declaration keeps recursive bounds finite.
            auto bounds = sem_.types.parameter(declaration.bounds,
                                               protocol.name + "." + name(syntax.name) + " bounds");
            declared_parameters_.push_back(bounds);
            auto id = sem::AssociatedId{static_cast<uint32_t>(sem_.types.associated_types.size())};
            sem_.types.associated_types.push_back(std::move(declaration));
            sem_.types.protocol_associated[p].push_back(id);
        }
    }
    auto direct = sem_.types.protocol_associated;
    for (uint32_t p = 1; p < sem_.protocols.size(); ++p) {
        auto& members = sem_.types.protocol_associated[p];
        members.clear();
        for (auto ancestor : sem_.protocols[p].closure) {
            for (auto member : direct[ancestor.value]) {
                if (++inherited_entries_ > 65536) {
                    error(sem_.protocols[p].syntax, "E0252",
                          "cached associated entries exceed 65536");
                    return;
                }
                members.push_back(member);
            }
        }
    }
}

sem::TypeId Collector::project_type(sem::TypeId base, Atom member, NodeId where) {
    if (!base) {
        return {};
    }
    base = sem_.types.substitute(base, {});
    const auto& type = sem_.types[base];
    if (type.kind != sem::TypeKind::Parameter) {
        const auto& definition = sem_.types[type.definition ? type.definition : base];
        if (!definition.parameters.empty() && !type.definition) {
            error(where, "E0250",
                  "provide the generic owner's arguments before its associated member");
            return {};
        }
        auto found = definition.associated.find(member.value);
        if (found != definition.associated.end()) {
            visible(found->second.syntax, where);
        }
    } else {
        for (auto origin : sem_.types.associated_members(base, member)) {
            visible(sem_.protocols[sem_.types.associated_types[origin.value].protocol.value].syntax,
                    where);
        }
    }
    auto result = sem_.types.projection(base, member, name(member));
    if (!result) {
        error(where, "E0253",
              "type '" + type_name(base) + "' has no associated member '" + name(member) + "'");
    }
    if (result &&
        (sem_.types.effect_row(result) || sem_.types[result].kind == sem::TypeKind::Effects)) {
        error(where, "E0712",
              "'" + name(member) + "' is an associated effect; name it only in 'uses' clauses");
        return {};
    }
    return result;
}

void Collector::declare_associated_bindings() {
    // Reserve every binding before resolving any right-hand side or stored field.
    for (auto declaration : declarations_) {
        auto found = type_names_.find(qualified_name(declaration));
        if (found == type_names_.end() || sem_.types[found->second].declaration != declaration) {
            continue;
        }
        auto type = found->second;
        for (auto member : type_members(type)) {
            const auto& syntax = node(member);
            if (syntax.kind != NodeKind::AssociatedBinding) {
                continue;
            }
            if (syntax.modifiers & ~AccessModifiers || syntax.attributes.count) {
                error(member, "E0253", "a typealias takes only a visibility modifier");
                continue;
            }
            if (syntax.generics.count) {
                error(member, "E0244",
                      "a member typealias cannot have generic parameters; declare it at module "
                      "level");
                continue;
            }
            sem::GenericParameter placeholder;
            placeholder.syntax = member;
            placeholder.binding_placeholder = true;
            placeholder.maybe_immovable = true;
            auto parameter = sem_.types.parameter(std::move(placeholder),
                                                  type_name(type) + "." + name(syntax.name));
            auto [previous, inserted] = sem_.types[type].associated.emplace(
                syntax.name.value,
                sem::AssociatedBinding{member, sem_.types.parameter(parameter).type});
            if (!inserted) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0253",
                                     "duplicate associated binding",
                                     syntax.span,
                                     {{node(previous->second.syntax).span, "previous binding"}},
                                     {},
                                     {}});
            }
        }
    }
    declare_protocol_constraints();
    for (auto id : declarations_) {
        auto found = type_names_.find(qualified_name(id));
        if (found == type_names_.end() || sem_.types[found->second].declaration != id) {
            continue;
        }
        generic_context_ = sem_.types[found->second].parameters;
        self_type_ = self_application(found->second);
        sem_.types[found->second].constraints = where_constraints(id);
    }
    for (auto declaration : declarations_) {
        auto found = type_names_.find(qualified_name(declaration));
        if (found == type_names_.end() || sem_.types[found->second].declaration != declaration) {
            continue;
        }
        auto type = found->second;
        generic_context_ = sem_.types[type].parameters;
        self_type_ = self_application(type);
        for (auto member : type_members(type)) {
            if (node(member).kind != NodeKind::AssociatedBinding) {
                continue;
            }
            auto found_binding = sem_.types[type].associated.find(node(member).name.value);
            if (found_binding == sem_.types[type].associated.end() ||
                found_binding->second.syntax != member) {
                continue;
            }
            auto placeholder =
                std::get<sem::ParameterId>(sem_.types[found_binding->second.type].data);
            // Keep placeholders until every RHS has been collected (including forward aliases).
            // `effect E = A, B` binds a set of effects instead of a type.
            sem_.types.parameter(placeholder).equivalent =
                node(member).associated_effect() ? effect_set_of(node(member).annotation())
                                                 : resolve_type(node(member).annotation());
            sem_.types.invalidate_normalization();
        }
    }
    generic_context_.clear();
    self_type_ = {};
    for (auto declaration : declarations_) {
        auto found = type_names_.find(qualified_name(declaration));
        if (found == type_names_.end() || sem_.types[found->second].declaration != declaration) {
            continue;
        }
        for (auto& [_, binding] : sem_.types[found->second].associated) {
            try {
                binding.type = sem_.types.substitute(binding.type, {});
            } catch (const std::length_error&) {
                error(binding.syntax, "E0253",
                      "associated binding contains an expansion cycle or exceeds depth 256");
                return;
            }
        }
    }
    for (auto declaration : declarations_) {
        auto found = type_names_.find(qualified_name(declaration));
        if (found != type_names_.end() && sem_.types[found->second].declaration == declaration) {
            sem_.types.assume(sem_.types[found->second].constraints);
        }
    }
}

void Collector::check_public_associated_type(sem::TypeId type, NodeId binding, bool alias,
                                             uint32_t modifiers) {
    const auto code = alias ? "E0244" : "E0242";
    const auto subject =
        std::string(access_word(modifiers)) + (alias ? " typealias" : " associated binding");
    const bool everywhere = access_rank(modifiers) == 3;
    std::vector<std::pair<sem::TypeId, unsigned>> pending{{type, 0}};
    std::unordered_set<uint32_t> seen;
    while (!pending.empty()) {
        auto [current, depth] = pending.back();
        pending.pop_back();
        if (depth > 256 || seen.size() > 65536) {
            error(binding, "E0252", "public associated type visibility exceeds the work limit");
            return;
        }
        if (!seen.insert(current.value).second) {
            continue;
        }
        const auto metadata = sem_.types[current];
        auto push = [&](sem::TypeId type) {
            if (type) {
                pending.push_back({type, depth + 1});
            }
        };
        if (metadata.declaration && exposes(modifiers, node(metadata.declaration).modifiers)) {
            c_.diagnostics.emit({Severity::Error,
                                 code,
                                 "a " + subject +
                                     (everywhere ? " requires publicly expressible types"
                                                 : " requires types visible to its package"),
                                 node(binding).span,
                                 {{node(metadata.declaration).span,
                                   everywhere ? "nonpublic type" : "type internal to its module"}},
                                 {},
                                 {}});
            return;
        }
        if (metadata.kind == sem::TypeKind::Dynamic) {
            const auto& data = sem_.types.dynamic(current);
            auto declaration = sem_.protocols[data.protocol.value].syntax;
            if (data.callable_signature) {
                push(data.callable_signature);
            } else if (exposes(modifiers, node(declaration).modifiers)) {
                error(binding, code,
                      "a " + subject +
                          (everywhere ? " requires a public dynamic protocol"
                                      : " requires a package or public dynamic protocol"));
            }
            for (auto [_, type] : data.bindings) {
                push(type);
            }
        } else if (auto result = sem_.types.opaque_id(current)) {
            const auto& bounds = sem_.types.opaque(result).bounds;
            for (auto protocol : bounds.protocols) {
                if (exposes(modifiers, node(sem_.protocols[protocol.value].syntax).modifiers)) {
                    error(binding, code, exposure(modifiers, "opaque result", "protocols"));
                }
            }
            push(sem_.types.callable(current));
            for (auto [_, associated] : metadata.associated) {
                push(associated.type);
            }
            for (auto argument : metadata.arguments) {
                push(argument.type);
            }
        } else if (metadata.definition) {
            for (auto argument : metadata.arguments) {
                push(argument.type);
            }
        } else if (metadata.kind == sem::TypeKind::Tuple) {
            for (auto field : sem_.types.record(current).fields) {
                push(field.type);
            }
        } else if (metadata.kind == sem::TypeKind::Enum &&
                   sem_.types.enumeration(current).family != mir::EnumFamily::User) {
            for (auto variant : sem_.types.enumeration(current).variants) {
                push(variant.payload);
            }
        } else if (metadata.kind == sem::TypeKind::Pointer ||
                   metadata.kind == sem::TypeKind::Reference) {
            push(sem_.types.pointer(current).element);
        } else if (metadata.kind == sem::TypeKind::Array) {
            push(sem_.types.array(current).element);
        } else if (metadata.kind == sem::TypeKind::Owner) {
            push(sem_.types.owner(current).element);
        } else if (metadata.kind == sem::TypeKind::Span) {
            push(sem_.types.span(current).element);
        } else if (metadata.kind == sem::TypeKind::Guard) {
            push(sem_.types.guard(current).element);
        } else if (metadata.kind == sem::TypeKind::ManualStorage) {
            push(sem_.types.manual_storage(current).element);
        } else if (metadata.kind == sem::TypeKind::Cell) {
            push(sem_.types.cell(current).element);
        } else if (metadata.kind == sem::TypeKind::Function) {
            auto signature = sem_.types.function(current);
            push(signature.result);
            for (auto parameter : signature.parameters) {
                push(parameter);
            }
        } else if (metadata.kind == sem::TypeKind::Parameter) {
            const auto& parameter = sem_.types.parameter(std::get<sem::ParameterId>(metadata.data));
            push(parameter.projection_base);
            for (auto origin : parameter.associated_origins) {
                auto protocol = sem_.types.associated_types[origin.value].protocol;
                if (exposes(modifiers, node(sem_.protocols[protocol.value].syntax).modifiers)) {
                    error(binding, "E0242",
                          exposure(modifiers, "associated projection", "protocols"));
                }
            }
        }
    }
}

void Collector::check_associated_bindings() {
    for (auto declaration : declarations_) {
        auto found = type_names_.find(qualified_name(declaration));
        if (found == type_names_.end() || sem_.types[found->second].declaration != declaration) {
            continue;
        }
        auto type = found->second;
        for (auto protocol : sem_.types[type].protocols) {
            auto self =
                std::get<sem::ParameterId>(sem_.types[sem_.protocols[protocol.value].self].data);
            check_where_constraints(sem_.protocols[protocol.value].constraints,
                                    {{self.value, {self_application(type), {}}}}, declaration);
            for (auto member : sem_.types.protocol_associated[protocol.value]) {
                auto requirement = sem_.types.associated_types[member.value];
                auto binding = sem_.types[type].associated.find(requirement.name.value);
                bool effect = requirement.bounds.effect_row;
                if (binding == sem_.types[type].associated.end()) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0253",
                         std::string(effect ? "missing associated effect binding '"
                                            : "missing explicit associated binding '") +
                             name(requirement.name) + "'",
                         node(declaration).span,
                         {{node(requirement.syntax).span, "associated requirement"}},
                         {effect ? "add effect " + name(requirement.name) +
                                       " = Effects, or `= ()` for none"
                                 : "add typealias " + name(requirement.name) + " = YourType"},
                         {}});
                    continue;
                }
                if (effect != node(binding->second.syntax).associated_effect()) {
                    error(binding->second.syntax, "E0253",
                          effect ? "'" + name(requirement.name) +
                                       "' is an associated effect: bind it with effect " +
                                       name(requirement.name) + " = ..."
                                 : "'" + name(requirement.name) +
                                       "' is an associated type: bind it with typealias");
                    continue;
                }
                auto actual = sem_.types.substitute(binding->second.type, {});
                if (!actual || effect) {
                    continue;
                }
                // A view-only `?Owned` parameter may be bound: the conformance then
                // holds only for owned instantiations (Types::conforms).
                if (actual == builtin(mir::Builtin::Void) ||
                    (!requirement.bounds.maybe_scoped && scoped_beyond_view_parameters(actual)) ||
                    (requirement.bounds.maybe_scoped &&
                     !cfg::iterator_value_shape(sem_.types, actual))) {
                    error(binding->second.syntax, "E0253",
                          "associated bindings require owned, storable types");
                    continue;
                }
                const auto& bound = requirement.bounds;
                if (!bound.maybe_immovable && !sem_.types.movable(actual)) {
                    immovable_error(
                        node(binding->second.syntax).span,
                        "'" + type_name(actual) +
                            "' is immovable, but this associated type requires Movable",
                        actual,
                        {"declare the associated type '?Movable' where the protocol never "
                         "moves its values"},
                        {}, {{node(requirement.syntax).span, "required bounds"}});
                    continue;
                }
                bool valid = (!bound.copyable || sem_.types.copyable(actual)) &&
                             (!bound.const_value || sem_.types.const_value(actual)) &&
                             (!bound.bitwise_copyable || sem_.types.bitwise_copyable(actual)) &&
                             (!bound.send || sem_.types.sendable(actual)) &&
                             (!bound.sync || sem_.types.shareable(actual)) &&
                             sem_.types.reflection_permissions(actual).contains(bound.reflection);
                for (auto required : bound.protocols) {
                    valid &= satisfies(actual, required);
                }
                if (!valid) {
                    c_.diagnostics.emit({Severity::Error,
                                         "E0254",
                                         "associated binding does not satisfy its declared bounds",
                                         node(binding->second.syntax).span,
                                         {{node(requirement.syntax).span, "required bounds"}},
                                         {},
                                         {}});
                }
                auto type_access = node(declaration).modifiers;
                auto protocol_access =
                    node(sem_.protocols[requirement.protocol.value].syntax).modifiers;
                auto conformance = access_rank(type_access) < access_rank(protocol_access)
                                       ? type_access
                                       : protocol_access;
                if (exposes(conformance, node(binding->second.syntax).modifiers)) {
                    error(binding->second.syntax, "E0242",
                          exposure(conformance, "conformance", "associated bindings"));
                }
                if (exported_access(node(binding->second.syntax).modifiers)) {
                    check_public_associated_type(actual, binding->second.syntax, false,
                                                 node(binding->second.syntax).modifiers);
                }
            }
        }
    }
}
// Remove inherited effects when canonicalizing: substitution splices this set into rows.
sem::TypeId Collector::effect_set_of(NodeId list) {
    sem::EffectSetType set;
    for (auto [effect, entry] : effect_list(list)) {
        (void)entry;
        set.handlers.push_back(effect_object(effect));
        set.conventions.push_back(sem_.protocols[effect.value].exclusive
                                      ? mir::Convention::Inout
                                      : mir::Convention::Borrowing);
    }
    return sem_.types.effect_set(std::move(set));
}
sem::TypeId Collector::effect_set_of_type(NodeId type) {
    const auto& syntax = node(type);
    if (syntax.kind == NodeKind::Type && name(syntax.name) == "Tuple") {
        return effect_set_of(type);
    }
    Node list{NodeKind::Tuple, syntax.span};
    list.children = c_.ast.list({type});
    return effect_set_of(synthesized(list));
}
}
