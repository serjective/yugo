#include "collect.h"
#include <algorithm>

namespace yugo::sem {
bool Types::conforms(TypeId type, ProtocolId protocol) {
    type = substitute(type, {});
    if (!type) {
        return false;
    }
    if (structural(type)) {
        if (!structural_protocol(protocol)) {
            return false;
        }
        auto components = structural_components(type);
        return std::all_of(components.begin(), components.end(),
                           [&](TypeId component) { return conforms(component, protocol); });
    }
    const auto& metadata = (*this)[type];
    auto protocol_owner = protocol_self.find(protocol.value);
    const bool lending =
        protocol_owner != protocol_self.end() && iterator_parameter(protocol_owner->second);
    if (metadata.definition && metadata.kind != TypeKind::Parameter) {
        const auto& generics = (*this)[metadata.definition].parameters;
        for (size_t i = 0; i < generics.size() && i < metadata.arguments.size(); ++i) {
            if (!lending && !scoped_protocols.contains(protocol.value) &&
                parameter(generics[i]).view_only && metadata.arguments[i].type &&
                scoped(metadata.arguments[i].type)) {
                return false;
            }
        }
    }
    const auto& protocols =
        metadata.kind == TypeKind::Parameter
            ? parameter(std::get<ParameterId>(metadata.data)).protocols
            : (*this)[metadata.definition ? metadata.definition : type].protocols;
    for (auto bound : protocols) {
        const auto& closure = protocol_closure[bound.value];
        if (bound == protocol ||
            std::find(closure.begin(), closure.end(), protocol) != closure.end()) {
            return true;
        }
    }
    return conditionally_conforms(type, protocol);
}

bool Types::applies(const ConditionalConformance& entry, TypeId application) {
    const auto& arguments = (*this)[application].arguments;
    if (arguments.size() != entry.parameters.size()) {
        return false;
    }
    Substitution substitution;
    for (size_t i = 0; i < arguments.size(); ++i) {
        substitution.emplace(entry.parameters[i].value, arguments[i]);
    }
    return std::all_of(
        entry.condition.begin(), entry.condition.end(),
        [&](const TypeConstraint& constraint) { return holds(constraint, substitution); });
}

bool Types::conditionally_conforms(TypeId type, ProtocolId protocol) {
    if (conditional.empty() || !type || (*this)[type].kind == TypeKind::Parameter) {
        return false;
    }
    auto definition = (*this)[type].definition;
    auto entries = conditional.find(definition.value);
    if (!definition || entries == conditional.end()) {
        return false;
    }
    uint64_t key = (uint64_t(type.value) << 32) | protocol.value;
    if (auto answer = conditional_answers_.find(key); answer != conditional_answers_.end()) {
        return answer->second;
    }
    // A condition that depends on the conformance being decided does not hold.
    if (!conditional_pending_.insert(key).second) {
        for (const auto& entry : entries->second) {
            for (const auto& condition : entry.condition) {
                if (condition.predicate) {
                    throw ConstraintError(condition.syntax,
                                          "cycle in constant conformance conditions");
                }
            }
        }
        return false;
    }
    struct Pending {
        std::unordered_set<uint64_t>& entries;
        uint64_t key;
        ~Pending() {
            entries.erase(key);
        }
    } pending{conditional_pending_, key};
    bool result = false;
    auto candidates = entries->second;
    for (const auto& entry : candidates) {
        const auto& closure = protocol_closure[entry.protocol.value];
        if (entry.protocol != protocol &&
            std::find(closure.begin(), closure.end(), protocol) == closure.end()) {
            continue;
        }
        if (entry.poisoned ? protocol != view_iterator_protocol : applies(entry, type)) {
            result = true;
            break;
        }
    }
    conditional_pending_.erase(key);
    if (conditional_pending_.empty()) {
        conditional_answers_[key] = result;
    }
    return result;
}

bool Types::structural(TypeId type) const {
    const auto& metadata = (*this)[type];
    return metadata.kind == TypeKind::Tuple || metadata.kind == TypeKind::Array ||
           (metadata.kind == TypeKind::Enum &&
            // Nominal applications materialize their payloads lazily. The family
            // belongs to the definition and is available before that expansion.
            std::get<EnumType>((*this)[metadata.definition ? metadata.definition : type].data)
                    .family != mir::EnumFamily::User);
}

std::vector<TypeId> Types::structural_components(TypeId type) {
    std::vector<TypeId> components;
    auto kind = (*this)[type].kind;
    if (kind == TypeKind::Array) {
        components.push_back(array(type).element);
    } else if (kind == TypeKind::Tuple) {
        for (const auto& field : record(type).fields) {
            components.push_back(field.type);
        }
    } else {
        // Optional and Result payloads are one-element tuples (none has an empty one).
        auto variants = enumeration(type).variants;
        for (const auto& variant : variants) {
            for (const auto& field : record(variant.payload).fields) {
                components.push_back(field.type);
            }
        }
    }
    return components;
}

bool Types::structural_protocol(ProtocolId protocol) const {
    return std::find(structural_protocols.begin(), structural_protocols.end(), protocol) !=
           structural_protocols.end();
}

std::vector<ProtocolId> Types::protocols_of(TypeId type) {
    auto kind = (*this)[type].kind;
    if (kind == TypeKind::Parameter) {
        return parameter(std::get<ParameterId>((*this)[type].data)).protocols;
    }
    if (structural(type)) {
        std::vector<ProtocolId> result;
        for (auto protocol : structural_protocols) {
            if (conforms(type, protocol)) {
                result.push_back(protocol);
            }
        }
        return result;
    }
    auto definition = (*this)[type].definition;
    auto result = (*this)[definition ? definition : type].protocols;
    if (auto entries = conditional.find(definition.value);
        definition && entries != conditional.end()) {
        auto candidates = entries->second;
        for (const auto& entry : candidates) {
            if (std::find(result.begin(), result.end(), entry.protocol) == result.end() &&
                conditionally_conforms(type, entry.protocol)) {
                result.push_back(entry.protocol);
            }
        }
    }
    return result;
}

TypeId Types::structural_failure(TypeId composite, ProtocolId protocol) {
    for (auto component : structural_components(composite)) {
        if (conforms(component, protocol)) {
            continue;
        }
        if (structural(component) && structural_protocol(protocol)) {
            return structural_failure(component, protocol);
        }
        return component;
    }
    return {};
}

bool Types::holds(const TypeConstraint& constraint, const Substitution& substitutions) {
    if (constraint.predicate) {
        return predicate_resolver && predicate_resolver(constraint, substitutions);
    }
    auto actual = substitute(constraint.lhs, substitutions);
    if (!actual) {
        return false;
    }
    if (constraint.rhs) {
        return actual == substitute(constraint.rhs, substitutions);
    }
    const auto& bound = parameter(constraint.bound);
    if (actual == sem::builtin(mir::Builtin::Void) || (!bound.maybe_scoped && scoped(actual)) ||
        (!bound.maybe_immovable && !movable(actual)) ||
        (bound.callable &&
         !satisfies_callable(actual, substitute(bound.callable, substitutions))) ||
        (!bound.unsized && !sized(actual)) || (bound.copyable && !copyable(actual)) ||
        (bound.bitwise_copyable && !bitwise_copyable(actual)) ||
        (bound.const_value && !const_value(actual)) || (bound.send && !sendable(actual)) ||
        (bound.sync && !shareable(actual)) || (bound.atomic_value && !atomic_value(actual)) ||
        (bound.atomic_integer && !atomic_integer(actual)) ||
        (bound.integer_bits && !integer_bits(actual)) ||
        (bound.floating_bits && !floating_bits(actual)) ||
        (bound.zero_valid && !zero_valid(actual)) ||
        (bound.any_bits_valid && !any_bits_valid(actual)) ||
        (bound.readonly_views && !cfg::readonly_view_shape(*this, actual)) ||
        !reflection_permissions(actual).contains(bound.reflection)) {
        return false;
    }
    for (auto protocol : bound.protocols) {
        if (!conforms(actual, protocol)) {
            return false;
        }
    }
    return true;
}

void Types::assume(const std::vector<TypeConstraint>& constraints) {
    if (constraints.empty()) {
        return;
    }
    invalidate_normalization();
    std::vector<TypeConstraint> pending = constraints;
    size_t work = 0;
    auto merge = [](GenericParameter& into, const GenericParameter& from) {
        into.unsized &= from.unsized;
        into.maybe_scoped &= from.maybe_scoped;
        into.maybe_immovable &= from.maybe_immovable;
        if (from.callable) {
            if (into.callable && into.callable != from.callable) {
                throw ConstraintError(from.syntax, "conflicting callable signature bounds", {});
            }
            into.callable = from.callable;
        }
        into.copyable |= from.copyable;
        into.const_value |= from.const_value;
        into.bitwise_copyable |= from.bitwise_copyable;
        into.iterator_state |= from.iterator_state;
        into.readonly_views |= from.readonly_views;
        into.send |= from.send;
        into.sync |= from.sync;
        into.atomic_value |= from.atomic_value;
        into.atomic_integer |= from.atomic_integer;
        into.integer_bits |= from.integer_bits;
        into.floating_bits |= from.floating_bits;
        into.zero_valid |= from.zero_valid;
        into.any_bits_valid |= from.any_bits_valid;
        into.reflection.merge(from.reflection);
        for (auto protocol : from.protocols) {
            if (std::find(into.protocols.begin(), into.protocols.end(), protocol) ==
                into.protocols.end()) {
                into.protocols.push_back(protocol);
                ++into.bound_revision;
            }
        }
    };
    // An occurs check follows constructors and projection bases, but never expands
    // nominal fields or recursively bounded protocol declarations.
    auto occurs = [&](TypeId needle, TypeId root) {
        std::vector<std::pair<TypeId, unsigned>> stack{{root, 0}};
        std::unordered_set<uint32_t> seen;
        while (!stack.empty()) {
            auto [id, depth] = stack.back();
            stack.pop_back();
            if (++work > 65536 || depth > 256) {
                throw std::length_error("constraint work (65536) or depth (256) limit");
            }
            id = substitute(id, {});
            if (id == needle) {
                return true;
            }
            if (!seen.insert(id.value).second) {
                continue;
            }
            auto push = [&](TypeId child) {
                if (child) {
                    stack.push_back({child, depth + 1});
                }
            };
            const auto metadata = (*this)[id];
            if (opaque_id(id)) {
                for (auto argument : metadata.arguments) {
                    push(argument.type);
                }
            } else if (metadata.kind == TypeKind::Parameter) {
                push(parameter(std::get<ParameterId>(metadata.data)).projection_base);
            } else if (metadata.kind == TypeKind::Dynamic) {
                push(dynamic(id).callable_signature);
                for (auto [_, binding] : dynamic(id).bindings) {
                    push(binding);
                }
            } else if (metadata.definition) {
                for (auto argument : metadata.arguments) {
                    push(argument.type);
                }
            } else if (metadata.kind == TypeKind::Tuple) {
                for (auto field : record(id).fields) {
                    push(field.type);
                }
            } else if (metadata.kind == TypeKind::Enum &&
                       enumeration(id).family != mir::EnumFamily::User) {
                for (auto variant : enumeration(id).variants) {
                    push(variant.payload);
                }
            } else if (metadata.kind == TypeKind::Pointer || metadata.kind == TypeKind::Reference) {
                push(pointer(id).element);
            } else if (metadata.kind == TypeKind::Array) {
                push(array(id).element);
            } else if (metadata.kind == TypeKind::Span) {
                push(span(id).element);
            } else if (metadata.kind == TypeKind::Owner) {
                push(owner(id).element);
            } else if (metadata.kind == TypeKind::Guard) {
                push(guard(id).element);
            } else if (metadata.kind == TypeKind::ManualStorage) {
                push(manual_storage(id).element);
            } else if (metadata.kind == TypeKind::Cell) {
                push(cell(id).element);
            } else if (metadata.kind == TypeKind::Function) {
                for (auto item : function(id).parameters) {
                    push(item);
                }
                push(function(id).result);
            }
        }
        return false;
    };
    size_t revision = 0;
    for (size_t cursor = 0; cursor < pending.size(); ++cursor) {
        if (++work > 65536 || pending.size() > 65536) {
            throw std::length_error("constraint work limit (65536)");
        }
        auto constraint = pending[cursor];
        if (constraint.predicate) {
            auto same = [&](const TypeConstraint& previous) {
                return previous.predicate == constraint.predicate &&
                       previous.environment == constraint.environment;
            };
            if (std::none_of(predicate_assumptions.begin(), predicate_assumptions.end(), same)) {
                if (predicate_assumptions.size() >= 65536) {
                    throw ConstraintError(constraint.syntax, "value constraint assumption limit");
                }
                predicate_assumptions.push_back(constraint);
            }
            continue;
        }
        auto left = substitute(constraint.lhs, {});
        auto right = substitute(constraint.rhs, {});
        if (!left || (constraint.rhs && !right)) {
            continue;
        }
        auto fail = [&] {
            std::vector<NodeId> related;
            for (auto type : {constraint.lhs, constraint.rhs}) {
                if (type && (*this)[type].kind == TypeKind::Parameter) {
                    const auto& metadata = parameter(std::get<ParameterId>((*this)[type].data));
                    for (auto origin : {metadata.syntax, metadata.equality_origin}) {
                        if (origin && origin != constraint.syntax &&
                            std::find(related.begin(), related.end(), origin) == related.end()) {
                            related.push_back(origin);
                        }
                    }
                }
            }
            throw ConstraintError(constraint.syntax,
                                  "contradictory or unsatisfied type constraints",
                                  std::move(related));
        };
        if (!constraint.rhs) {
            if ((*this)[left].kind == TypeKind::Parameter && !opaque_id(left)) {
                auto& target = parameter(std::get<ParameterId>((*this)[left].data));
                merge(target, parameter(constraint.bound));
                invalidate_normalization();
            } else if (constraints_complete && !holds(constraint)) {
                fail();
            }
            continue;
        }
        if (left == right) {
            continue;
        }
        auto a = (*this)[left], b = (*this)[right];
        // Only a declaration's own variables can acquire bounds or equality representatives.
        if (opaque_id(left) || opaque_id(right)) {
            if (opaque_id(left)) {
                std::swap(left, right);
                std::swap(a, b);
            }
            if (opaque_id(left) || a.kind != TypeKind::Parameter || occurs(left, right)) {
                fail();
            }
            auto variable = std::get<ParameterId>(a.data);
            if (constraints_complete && !holds({constraint.syntax, right, {}, variable})) {
                fail();
            }
            parameter(variable).equivalent = right;
            parameter(variable).equality_origin = constraint.syntax;
            invalidate_normalization();
            continue;
        }
        if (a.kind == TypeKind::Parameter || b.kind == TypeKind::Parameter) {
            // Prefer binding a plain variable to a projection, so known owners can
            // propagate their associated values into remaining inference slots.
            if (a.kind != TypeKind::Parameter ||
                (b.kind == TypeKind::Parameter &&
                 parameter(std::get<ParameterId>(a.data)).projection_base &&
                 !parameter(std::get<ParameterId>(b.data)).projection_base)) {
                std::swap(left, right);
                std::swap(a, b);
            }
            if (occurs(left, right)) {
                if (b.kind != TypeKind::Parameter || occurs(right, left)) {
                    fail();
                }
                std::swap(left, right);
                std::swap(a, b);
            }
            auto id = std::get<ParameterId>(a.data);
            auto metadata = parameter(id);
            if (b.kind == TypeKind::Parameter) {
                merge(parameter(std::get<ParameterId>(b.data)), metadata);
            } else {
                auto bound = parameter(metadata, metadata.display_name);
                if (constraints_complete && !holds({constraint.syntax, right, {}, bound})) {
                    fail();
                }
            }
            parameter(id).equivalent = right;
            parameter(id).equality_origin = constraint.syntax;
            invalidate_normalization();
            ++revision;
            // Revisit original relationships when their projection bases merge.
            // Congruence is forward-only: equal projections never unify owners.
            for (const auto& original : constraints) {
                if (original.rhs &&
                    (original.lhs != constraint.lhs || original.rhs != constraint.rhs)) {
                    pending.push_back(original);
                }
            }
            continue;
        }
        if (a.kind != b.kind) {
            fail();
        }
        auto pair = [&](TypeId x, TypeId y) { pending.push_back({constraint.syntax, x, y, {}}); };
        auto arguments = [&](const std::vector<Argument>& x, const std::vector<Argument>& y) {
            if (x.size() != y.size()) {
                fail();
            }
            for (size_t i = 0; i < x.size(); ++i) {
                if (x[i].type && y[i].type) {
                    pair(x[i].type, y[i].type);
                } else if (x[i] != y[i]) {
                    fail();
                }
            }
        };
        if (a.kind == TypeKind::Dynamic) {
            auto x = dynamic(left), y = dynamic(right);
            if (x.protocol != y.protocol || x.send != y.send || x.sync != y.sync ||
                x.bindings.size() != y.bindings.size() || x.call_mode != y.call_mode) {
                fail();
            }
            if (x.callable_signature && y.callable_signature) {
                pair(x.callable_signature, y.callable_signature);
            } else if (x.callable_signature != y.callable_signature) {
                fail();
            }
            for (size_t i = 0; i < x.bindings.size(); ++i) {
                if (x.bindings[i].first != y.bindings[i].first) {
                    fail();
                }
                pair(x.bindings[i].second, y.bindings[i].second);
            }
        } else if (a.definition || b.definition) {
            if (a.definition != b.definition) {
                fail();
            }
            arguments(a.arguments, b.arguments);
        } else if (a.kind == TypeKind::Tuple) {
            auto x = record(left).fields, y = record(right).fields;
            if (x.size() != y.size()) {
                fail();
            }
            for (size_t i = 0; i < x.size(); ++i) {
                pair(x[i].type, y[i].type);
            }
        } else if (a.kind == TypeKind::Enum && enumeration(left).family != mir::EnumFamily::User &&
                   enumeration(left).family == enumeration(right).family) {
            auto x = enumeration(left).variants, y = enumeration(right).variants;
            for (size_t i = 0; i < x.size(); ++i) {
                pair(x[i].payload, y[i].payload);
            }
        } else if (a.kind == TypeKind::Array) {
            auto x = array(left), y = array(right);
            if (x.count != y.count) {
                fail();
            }
            pair(x.element, y.element);
        } else if (a.kind == TypeKind::Pointer || a.kind == TypeKind::Reference) {
            auto x = pointer(left), y = pointer(right);
            if (x.writable != y.writable || x.volatile_access != y.volatile_access) {
                fail();
            }
            pair(x.element, y.element);
        } else if (a.kind == TypeKind::Owner) {
            auto x = owner(left), y = owner(right);
            if (x.kind != y.kind) {
                fail();
            }
            pair(x.element, y.element);
        } else if (a.kind == TypeKind::Span) {
            auto x = span(left), y = span(right);
            if (x.writable != y.writable) {
                fail();
            }
            pair(x.element, y.element);
        } else if (a.kind == TypeKind::Guard) {
            auto x = guard(left), y = guard(right);
            if (x.kind != y.kind) {
                fail();
            }
            pair(x.element, y.element);
        } else if (a.kind == TypeKind::ManualStorage) {
            auto x = manual_storage(left), y = manual_storage(right);
            if (x.initialized != y.initialized) {
                fail();
            }
            pair(x.element, y.element);
        } else if (a.kind == TypeKind::Cell) {
            auto x = cell(left), y = cell(right);
            if (x.atomic != y.atomic) {
                fail();
            }
            pair(x.element, y.element);
        } else if (a.kind == TypeKind::Function) {
            auto x = function(left), y = function(right);
            if (x.stdcall != y.stdcall || x.variadic != y.variadic || x.unsafe != y.unsafe ||
                x.parameters.size() != y.parameters.size() || x.conventions != y.conventions ||
                x.borrow_contract != y.borrow_contract ||
                x.borrows_environment != y.borrows_environment) {
                fail();
            }
            pair(x.result, y.result);
            for (size_t i = 0; i < x.parameters.size(); ++i) {
                pair(x.parameters[i], y.parameters[i]);
            }
        } else {
            fail();
        }
    }
    if (revision) {
        for (const auto& constraint : constraints) {
            if (!constraint.rhs) {
                auto left = substitute(constraint.lhs, {});
                if (left && (*this)[left].kind == TypeKind::Parameter && !opaque_id(left)) {
                    merge(parameter(std::get<ParameterId>((*this)[left].data)),
                          parameter(constraint.bound));
                } else if (constraints_complete && left && !holds(constraint)) {
                    throw ConstraintError(constraint.syntax,
                                          "contradictory or unsatisfied type bounds");
                }
            }
        }
    }
}
} // namespace yugo::sem

namespace yugo::detail {
std::vector<sem::TypeConstraint> Collector::where_constraints(NodeId declaration) {
    std::vector<sem::TypeConstraint> result;
    constraint_entries_ += node(declaration).constraints.count;
    if (constraint_entries_ > 65536) {
        error(declaration, "E0252", "cached constraint entries exceed the limit (65536)");
        return result;
    }
    // Bounds establish the names available in later projections. Install shorter
    // paths first, independent of clause order, then resolve all equalities before
    // installing their representatives so call checks retain original identities.
    std::vector<NodeId> bounds, equalities, predicates;
    for (auto syntax : c_.ast.children(node(declaration).constraints)) {
        if (node(syntax).modifiers & CompileTime) {
            predicates.push_back(syntax);
        } else {
            (node(syntax).op == TokenKind::Colon ? bounds : equalities).push_back(syntax);
        }
    }
    auto length = [&](NodeId id) {
        auto span = node(node(id).lhs()).span;
        return std::count(c_.sources.text(span).begin(), c_.sources.text(span).end(), '.');
    };
    std::stable_sort(bounds.begin(), bounds.end(),
                     [&](auto a, auto b) { return length(a) < length(b); });
    // Facts are assumed only when this declaration's clauses resolved without error;
    // errors elsewhere (Continue mode) must not withdraw valid facts.
    auto errors = c_.diagnostics.error_count();
    auto resolved = [&] {
        return c_.diagnostics.error_count() == errors && !c_.diagnostics.full();
    };
    for (auto syntax : bounds) {
        auto left = resolve_type(node(syntax).lhs());
        sem::GenericParameter bound;
        bound.unsized = true;         // A capability clause does not independently require Sized.
        bound.maybe_scoped = true;    // Nor does it impose owned storage.
        bound.maybe_immovable = true; // Nor movability.
        bound.syntax = syntax;
        resolve_bounds(bound, c_.ast.children(syntax));
        if (node(declaration).kind == NodeKind::Protocol) {
            for (auto protocol : bound.protocols) {
                if (exposes(node(declaration).modifiers,
                            node(sem_.protocols[protocol.value].syntax).modifiers)) {
                    error(syntax, "E0242",
                          exposure(node(declaration).modifiers, "associated relationship",
                                   "protocol bounds"));
                }
            }
        }
        auto id = sem_.types.parameter(std::move(bound), "where bound");
        result.push_back({syntax, left, {}, id});
        if (resolved()) {
            sem_.types.assume({result.back()});
        }
    }
    for (auto syntax : equalities) {
        auto left = resolve_type(node(syntax).lhs());
        result.push_back({syntax, left, resolve_type(node(syntax).rhs()), {}});
    }
    for (auto syntax : predicates) {
        c_.metaprogramming.charge(sizeof(ValuePredicate) +
                                      generic_context_.size() * sizeof(sem::ParameterId),
                                  node(syntax).span);
        sem::PredicateId predicate{static_cast<uint32_t>(value_predicates_.size())};
        value_predicates_.push_back(
            {syntax, generic_context_, self_type_, node(declaration).kind == NodeKind::Extension});
        result.push_back({syntax, {}, {}, {}, predicate, {}});
    }
    sem_.types.predicate_resolver = [this](const sem::TypeConstraint& constraint,
                                           const sem::Substitution& scope) {
        return predicate_holds(constraint, scope);
    };
    if (resolved()) {
        sem_.types.assume(result);
    }
    return result;
}

void Collector::declare_protocol_constraints() {
    // Parents are complete before derived clauses; source order does not affect facts.
    std::vector<sem::ProtocolId> order;
    for (uint32_t p = 1; p < sem_.protocols.size(); ++p) {
        order.push_back(sem::ProtocolId{p});
        sem_.types.protocol_self[p] = sem_.protocols[p].self;
        sem_.types.protocol_closure[p] = sem_.protocols[p].closure;
    }
    std::stable_sort(order.begin(), order.end(), [&](auto a, auto b) {
        return sem_.protocols[a.value].inheritance_depth <
               sem_.protocols[b.value].inheritance_depth;
    });
    for (auto p : order) {
        auto& protocol = sem_.protocols[p.value];
        self_type_ = protocol.self;
        generic_context_ = {std::get<sem::ParameterId>(sem_.types[self_type_].data)};
        for (auto parent : protocol.parents) {
            auto formal =
                std::get<sem::ParameterId>(sem_.types[sem_.protocols[parent.value].self].data);
            sem::Substitution substitution{{formal.value, {self_type_, {}}}};
            for (auto constraint : sem_.protocols[parent.value].constraints) {
                if (++constraint_entries_ > 65536) {
                    error(protocol.syntax, "E0252",
                          "cached constraint entries exceed the limit (65536)");
                    return;
                }
                constraint = sem_.types.substitute_constraint(std::move(constraint), substitution);
                protocol.constraints.push_back(constraint);
            }
        }
        sem_.types.assume(protocol.constraints);
        auto own = where_constraints(protocol.syntax);
        protocol.constraints.insert(protocol.constraints.end(), own.begin(), own.end());
        sem_.types.protocol_constraints[p.value] = protocol.constraints;
        ++sem_.types.protocol_epoch;
        sem_.types.invalidate_normalization();
    }
    generic_context_.clear();
    self_type_ = {};
}

void Collector::check_where_constraints(const std::vector<sem::TypeConstraint>& constraints,
                                        const sem::Substitution& substitutions, NodeId where,
                                        bool declaration) {
    for (const auto& constraint : constraints) {
        if (!sem_.types.holds(constraint, substitutions)) {
            // An inactive extension is still checked, but its condition is an
            // availability test, not an obligation of declaring its members.
            if (declaration && constraint.predicate &&
                value_predicates_[constraint.predicate.value].conditional) {
                continue;
            }
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0254",
                 "generic arguments do not satisfy a where requirement",
                 node(where).span,
                 {{node(constraint.syntax).span, "required relationship"}},
                 {"supply arguments satisfying the declared type and constant requirements"},
                 {}});
            break;
        }
    }
}
} // namespace yugo::detail
