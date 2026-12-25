#include "collect.h"
#include "yugo/cfg/scoped.h"
#include <algorithm>
#include <functional>
#include <unordered_set>

namespace yugo::detail {
void Collector::inherit_capabilities(sem::GenericParameter& parameter) {
    for (auto protocol : parameter.protocols) {
        const auto self = sem_.protocols[protocol.value].self;
        const auto& inherited =
            sem_.types.parameter(std::get<sem::ParameterId>(sem_.types[self].data));
        parameter.copyable |= inherited.copyable;
        parameter.const_value |= inherited.const_value;
        parameter.bitwise_copyable |= inherited.bitwise_copyable;
        parameter.zero_valid |= inherited.zero_valid;
        parameter.any_bits_valid |= inherited.any_bits_valid;
        parameter.send |= inherited.send;
        parameter.sync |= inherited.sync;
        parameter.reflection.merge(inherited.reflection);
        parameter.iterator_state |= inherited.iterator_state;
        parameter.readonly_views |= inherited.readonly_views;
    }
}

void Collector::declare_protocol_parents() {
    for (uint32_t i = 1; i < sem_.protocols.size(); ++i) {
        auto& protocol = sem_.protocols[i];
        auto& self =
            sem_.types.parameter(std::get<sem::ParameterId>(sem_.types[protocol.self].data));
        self.maybe_scoped = protocol.name == "core.Iterator";
        self.iterator_state = protocol.name == "core.Iterator";
        self.readonly_views = protocol.name == "core.ViewIterator";
        if (self.readonly_views) {
            sem_.types.view_iterator_protocol = sem::ProtocolId{i};
        }
        if (protocol.name == "core.ContiguousIterable") {
            sem_.types.contiguous_iterable_protocol = sem::ProtocolId{i};
        }
        std::unordered_set<uint32_t> parents;
        for (auto base : c_.ast.children(node(protocol.syntax).annotation())) {
            auto spelling = name(node(base).name);
            if (node(base).marks & MaybeScoped) {
                if (protocol.scoped || protocol.effect) {
                    error(base, "E0251",
                          protocol.effect ? "effects cannot declare '?Owned'"
                                          : "duplicate '?Owned' protocol bound");
                    protocol.poisoned = true;
                }
                protocol.scoped = true;
                self.maybe_scoped = true;
                continue;
            }
            if (node(base).op == TokenKind::Question && spelling == "Movable") {
                // Self may be immovable: no requirement or default body moves a Self value.
                if (self.maybe_immovable || protocol.effect) {
                    error(base, "E0251",
                          protocol.effect ? "effects cannot declare '?Movable'"
                                          : "duplicate '?Movable' protocol bound");
                    protocol.poisoned = true;
                }
                self.maybe_immovable = true;
                continue;
            }
            if (!c_.ast.children(base).empty()) {
                error(base, "E0251",
                      "a parent protocol or structural capability takes no arguments");
                continue;
            }
            if (spelling == "ConstValue") {
                self.const_value = true;
                self.copyable = true;
                continue;
            }
            if (spelling == "Copyable" || spelling == "BitwiseCopyable") {
                self.copyable = true;
                self.bitwise_copyable |= spelling == "BitwiseCopyable";
                continue;
            }
            if (spelling == "ZeroValid" || spelling == "AnyBitsValid") {
                self.zero_valid = true;
                if (spelling == "AnyBitsValid") {
                    self.any_bits_valid = self.copyable = self.bitwise_copyable = true;
                }
                continue;
            }
            if (sem::reflection_marker(spelling).read) {
                self.reflection.merge(sem::reflection_marker(spelling));
                continue;
            }
            if (spelling == "Send" || spelling == "Sync") {
                self.send |= spelling == "Send";
                self.sync |= spelling == "Sync";
                continue;
            }
            auto found = protocol_names_.find(lookup_key(spelling, base));
            if (found == protocol_names_.end()) {
                error(base, "E0251", "unknown parent protocol '" + spelling + "'");
                continue;
            }
            const auto& parent = sem_.protocols[found->second.value];
            visible(parent.syntax, base);
            if (exposes(node(protocol.syntax).modifiers, node(parent.syntax).modifiers)) {
                error(base, "E0242",
                      exposure(node(protocol.syntax).modifiers, "protocol", "parent protocols"));
            }
            if (!parents.insert(found->second.value).second) {
                error(base, "E0251", "duplicate parent protocol");
            } else {
                protocol.parents.push_back(found->second);
            }
        }
    }
    if (halted()) {
        return;
    }
    std::vector<uint8_t> state(sem_.protocols.size());
    std::vector<sem::ProtocolId> path;
    std::function<bool(sem::ProtocolId)> visit = [&](sem::ProtocolId id) {
        auto& protocol = sem_.protocols[id.value];
        if (state[id.value] == 2) {
            return true;
        }
        if (state[id.value] == 1) {
            Diagnostic diagnostic{Severity::Error,
                                  "E0251",
                                  "protocol inheritance contains a cycle",
                                  node(protocol.syntax).span,
                                  {},
                                  {},
                                  {}};
            for (auto step : path) {
                if (diagnostic.labels.size() == 16) {
                    break;
                }
                diagnostic.labels.push_back({node(sem_.protocols[step.value].syntax).span,
                                             "protocol in the inheritance chain"});
            }
            c_.diagnostics.emit(std::move(diagnostic));
            return false;
        }
        if (path.size() >= 256) {
            error(protocol.syntax, "E0252", "protocol inheritance exceeds the depth limit (256)");
            return false;
        }
        state[id.value] = 1;
        path.push_back(id);
        std::unordered_set<uint32_t> seen;
        auto append = [&](sem::ProtocolId ancestor) {
            if (!seen.insert(ancestor.value).second) {
                return true;
            }
            if (++inherited_entries_ > 65536) {
                error(protocol.syntax, "E0252", "cached protocol entries exceed the limit (65536)");
                return false;
            }
            protocol.closure.push_back(ancestor);
            return true;
        };
        if (!append(id)) {
            return false;
        }
        auto& self =
            sem_.types.parameter(std::get<sem::ParameterId>(sem_.types[protocol.self].data));
        for (auto parent : protocol.parents) {
            if (!visit(parent)) {
                return false;
            }
            const auto& inherited = sem_.protocols[parent.value];
            protocol.scoped |= inherited.scoped;
            protocol.inheritance_depth =
                std::max(protocol.inheritance_depth, inherited.inheritance_depth + 1);
            if (protocol.inheritance_depth > 256) {
                error(protocol.syntax, "E0252",
                      "protocol inheritance exceeds the depth limit (256)");
                return false;
            }
            for (auto ancestor : inherited.closure) {
                if (!append(ancestor)) {
                    return false;
                }
            }
            const auto& capabilities =
                sem_.types.parameter(std::get<sem::ParameterId>(sem_.types[inherited.self].data));
            self.copyable |= capabilities.copyable;
            self.const_value |= capabilities.const_value;
            self.bitwise_copyable |= capabilities.bitwise_copyable;
            self.send |= capabilities.send;
            self.sync |= capabilities.sync;
            self.reflection.merge(capabilities.reflection);
            self.maybe_scoped |= capabilities.maybe_scoped;
            // A parent that moves Self keeps the refinement Movable.
            self.maybe_immovable &= capabilities.maybe_immovable;
            self.iterator_state |= capabilities.iterator_state;
            self.readonly_views |= capabilities.readonly_views;
        }
        if (protocol.scoped) {
            sem_.types.scoped_protocols.insert(id.value);
            // Format also admits compiler-generated environments, whose captures
            // follow the callable rules. User protocols guarantee readonly views.
            self.readonly_views |= protocol.name != "core.Format";
            if (protocol.effect) {
                error(protocol.syntax, "E0251", "effects cannot inherit a '?Owned' protocol");
                protocol.poisoned = true;
            }
            for (auto parent : protocol.parents) {
                if (!sem_.protocols[parent.value].scoped) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0251",
                         "a '?Owned' protocol requires scoped-capable parent protocols",
                         node(protocol.syntax).span,
                         {{node(sem_.protocols[parent.value].syntax).span,
                           "owned-only parent declared here"}},
                         {"opt the parent into '?Owned' after checking its requirements"},
                         {}});
                    protocol.poisoned = true;
                }
            }
        }
        path.pop_back();
        state[id.value] = 2;
        return true;
    };
    for (uint32_t i = 1; i < sem_.protocols.size(); ++i) {
        if (!visit(sem::ProtocolId{i})) {
            if (!continuing()) {
                return;
            }
            for (auto step : path) {
                state[step.value] = 2;
                sem_.protocols[step.value].poisoned = true;
            }
            path.clear();
        }
    }
}

size_t Collector::owner_generics(const sem::Function& function) const {
    if (function.requirement || function.default_owner) {
        return 1;
    }
    return function.owner ? sem_.types[function.owner].arguments.size() : 0;
}

const sem::Substitution& Collector::requirement_instance(sem::FunctionId id, sem::TypeId self) {
    auto key = (uint64_t(id.value) << 32) | self.value;
    if (auto found = requirement_instances_.find(key); found != requirement_instances_.end()) {
        return found->second;
    }
    const auto& requirement = sem_.functions[id.value];
    auto generics = requirement.generics;
    auto declared = requirement.declared_generics();
    auto constraints = requirement.constraints;
    sem::Substitution scope{{generics.front().value, {self, {}}}};
    std::vector<sem::ParameterId> copies;
    for (size_t i = 1; i < declared; ++i) {
        auto metadata = sem_.types.parameter(generics[i]);
        metadata.equivalent = {};
        auto copy = sem_.types.parameter(metadata, metadata.display_name);
        copies.push_back(copy);
        scope.emplace(generics[i].value, metadata.size
                                             ? sem::Argument{{}, {0, copy}}
                                             : sem::Argument{sem_.types.parameter(copy).type, {}});
    }
    // Callable bounds may name Self and sibling parameters; read them for this Self too.
    for (auto copy : copies) {
        if (auto callable = sem_.types.parameter(copy).callable) {
            auto substituted = sem_.types.substitute(callable, scope);
            sem_.types.parameter(copy).callable = substituted;
        }
    }
    try {
        for (auto& constraint : constraints) {
            sem_.types.assume({sem_.types.substitute_constraint(std::move(constraint), scope)});
        }
    } catch (const sem::ConstraintError&) {
        // Facts that contradict this Self leave the copies rigid; witnesses then fail to match.
    }
    return requirement_instances_.emplace(key, std::move(scope)).first->second;
}

bool Collector::map_method_generics(const sem::Function& from, const sem::Function& to,
                                    const sem::Substitution& to_scope, sem::Substitution& into) {
    auto from_begin = owner_generics(from), to_begin = owner_generics(to);
    auto from_end = from.declared_generics(), to_end = to.declared_generics();
    if (from_end < from_begin || to_end < to_begin || from_end - from_begin != to_end - to_begin) {
        return false;
    }
    for (size_t i = 0; i < from_end - from_begin; ++i) {
        auto source = from.generics[from_begin + i];
        auto target = to.generics[to_begin + i];
        const auto& x = sem_.types.parameter(source);
        const auto& y = sem_.types.parameter(target);
        if (x.size != y.size || x.effect_row != y.effect_row || x.thin != y.thin ||
            x.view_only != y.view_only || x.any_scoped != y.any_scoped) {
            return false;
        }
        auto found = to_scope.find(target.value);
        into.insert_or_assign(source.value, found != to_scope.end() ? found->second
                                            : y.size                ? sem::Argument{{}, {0, target}}
                                                                    : sem::Argument{y.type, {}});
    }
    return true;
}

bool Collector::method_bounds_implied(const sem::Function& function,
                                      const sem::Substitution& mapping) {
    for (size_t i = owner_generics(function); i < function.declared_generics(); ++i) {
        auto id = function.generics[i];
        const auto parameter = sem_.types.parameter(id);
        if (parameter.size || parameter.effect_row) {
            continue; // Sizes carry no bounds; effect variables are rejected on requirements.
        }
        // The parameter as its own capability bound: what it is read as must satisfy it.
        if (!sem_.types.holds({parameter.syntax, parameter.type, {}, id}, mapping)) {
            return false;
        }
    }
    return true;
}

bool Collector::mentions_parameter(sem::TypeId type,
                                   const std::vector<sem::ParameterId>& parameters,
                                   unsigned depth) {
    if (!type || depth > 64) {
        return false;
    }
    const auto& t = sem_.types[type];
    if (t.kind == sem::TypeKind::Parameter && !sem_.types.opaque_id(type)) {
        auto id = std::get<sem::ParameterId>(t.data);
        if (std::find(parameters.begin(), parameters.end(), id) != parameters.end()) {
            return true;
        }
        auto base = sem_.types.parameter(id).projection_base;
        return base && mentions_parameter(base, parameters, depth + 1);
    }
    for (const auto& argument : t.arguments) {
        if (argument.type && mentions_parameter(argument.type, parameters, depth + 1)) {
            return true;
        }
        if (argument.size.parameter && std::find(parameters.begin(), parameters.end(),
                                                 argument.size.parameter) != parameters.end()) {
            return true;
        }
    }
    switch (t.kind) {
    case sem::TypeKind::Array:
        return mentions_parameter(sem_.types.array(type).element, parameters, depth + 1);
    case sem::TypeKind::Span:
        return mentions_parameter(sem_.types.span(type).element, parameters, depth + 1);
    case sem::TypeKind::Pointer:
    case sem::TypeKind::Reference:
        return mentions_parameter(sem_.types.pointer(type).element, parameters, depth + 1);
    case sem::TypeKind::Tuple: {
        const auto& fields = sem_.types.record(type).fields;
        return std::any_of(fields.begin(), fields.end(), [&](const auto& field) {
            return mentions_parameter(field.type, parameters, depth + 1);
        });
    }
    default:
        return false;
    }
}

bool Collector::same_requirement(sem::FunctionId first, sem::FunctionId second, sem::TypeId self,
                                 bool free_witness) {
    const auto& a = sem_.functions[first.value];
    const auto& b = sem_.functions[second.value];
    auto substitution = [&](const sem::Function& function) {
        sem::Substitution result;
        if (function.requirement) {
            result.emplace(std::get<sem::ParameterId>(sem_.types[function.owner].data).value,
                           sem::Argument{self, {}});
        } else if (function.owner) {
            result = owner_substitution(function, self);
        }
        return result;
    };
    if (a.disjoint_result && a.requirement) {
        sem_.functions[second.value].disjoint_result = true;
        sem_.functions[second.value].iterator_next |= a.iterator_next;
    }
    if (b.disjoint_result && b.requirement) {
        sem_.functions[first.value].disjoint_result = true;
        sem_.functions[first.value].iterator_next |= b.iterator_next;
    }
    auto left = substitution(a), right = substitution(b);
    // Witness generics correspond by position and may relax bounds, never strengthen them.
    // Merged requirements must have equivalent bounds and where clauses.
    bool generic =
        a.declared_generics() > owner_generics(a) || b.declared_generics() > owner_generics(b);
    if (free_witness) {
        if (generic) {
            return false;
        }
    } else if (generic) {
        bool swapped = !a.requirement && b.requirement;
        const auto& target = swapped ? b : a;
        const auto& source = swapped ? a : b;
        auto& target_scope = swapped ? right : left;
        auto& mapped = swapped ? left : right;
        if (target.requirement) {
            target_scope = requirement_instance(swapped ? second : first, self);
        }
        if (!map_method_generics(source, target, target_scope, mapped) ||
            !method_bounds_implied(source, mapped)) {
            return false;
        }
        if (source.requirement) {
            auto source_scope = requirement_instance(swapped ? first : second, self);
            sem::Substitution reverse{{target.generics.front().value, {self, {}}}};
            if (!map_method_generics(target, source, source_scope, reverse) ||
                !method_bounds_implied(target, reverse)) {
                return false;
            }
            for (const auto& constraint : source.constraints) {
                if (!sem_.types.holds(constraint, mapped)) {
                    return false;
                }
            }
            for (const auto& constraint : target.constraints) {
                if (!sem_.types.holds(constraint, reverse)) {
                    return false;
                }
            }
        }
    }
    // A witness may declare a dependency its requirement lacks when its result holds
    // views only through view-only `?Owned` parameters: owned instantiations make the
    // contract vacuous, and view instantiations do not conform (Types::conforms).
    auto contracts_match = [&] {
        auto x = sem::effective_borrow_contract(sem_.types, a, left);
        auto y = sem::effective_borrow_contract(sem_.types, b, right);
        if (x == y) {
            return true;
        }
        // A stronger witness may satisfy a lending requirement. The reverse
        // would promise referent independence that the body never established.
        const auto& expected = a.requirement ? x : y;
        const auto& provided = a.requirement ? y : x;
        if (provided.satisfies(expected)) {
            return true;
        }
        if (!sem_.types.scoped(sem_.types.substitute(a.result, left)) &&
            !sem_.types.scoped(sem_.types.substitute(b.result, right))) {
            return true; // A dependent scoped contract is vacuous for an owned result.
        }
        const auto& requirement = a.requirement ? a : b;
        const auto& witness = a.requirement ? b : a;
        return requirement.requirement && !requirement.borrow_contract.declared() &&
               !scoped_beyond_view_parameters(
                   sem_.types.substitute(witness.result, a.requirement ? right : left));
    };
    bool effects = a.requirement && !b.requirement   ? witness_effects_match(a, b, self)
                   : b.requirement && !a.requirement ? witness_effects_match(b, a, self)
                                                     : same_effects(a, b);
    // The answering loop immediately awaits an async witness, ending its handler borrow
    // before resuming the requesting frame.
    auto suspends = [&](const sem::Function& function) {
        return function.requirement && (node(function.syntax).modifiers & Suspend);
    };
    bool async_answer = (suspends(a) && b.async) || (suspends(b) && a.async);
    auto result_of = [&](const sem::Function& function) {
        return async_answer && function.async ? function.output : function.result;
    };
    if (a.unsafe != b.unsafe || (!async_answer && !contracts_match()) || !effects ||
        a.parameters.size() != b.parameters.size() ||
        (!free_witness &&
         bool(node(a.syntax).modifiers & Static) != bool(node(b.syntax).modifiers & Static)) ||
        sem_.types.substitute(result_of(a), left) != sem_.types.substitute(result_of(b), right)) {
        return false;
    }
    for (size_t p = 0; p < a.parameters.size(); ++p) {
        const auto& x = a.parameters[p];
        const auto& y = b.parameters[p];
        if (x.label != y.label || x.convention != y.convention ||
            sem_.types.substitute(x.type, left) != sem_.types.substitute(y.type, right)) {
            return false;
        }
    }
    return true;
}

void Collector::collect_protocol_requirements() {
    for (uint32_t i = 1; i < sem_.protocols.size(); ++i) {
        auto& protocol = sem_.protocols[i];
        std::unordered_set<uint32_t> seen;
        std::unordered_map<uint32_t, sem::FunctionId> names;
        for (auto ancestor : protocol.closure) {
            for (auto requirement : sem_.protocols[ancestor.value].requirements) {
                if (!seen.insert(requirement.value).second) {
                    continue;
                }
                if (++inherited_entries_ > 65536) {
                    error(protocol.syntax, "E0252",
                          "cached protocol entries exceed the limit (65536)");
                    return;
                }
                protocol.inherited_requirements.push_back(requirement);
                const auto& function = sem_.functions[requirement.value];
                if (protocol.scoped &&
                    ((node(function.syntax).modifiers & (Static | Mutating | Consuming)) ||
                     (sem_.types.scoped(function.result) &&
                      !cfg::readonly_view_shape(sem_.types, function.result)))) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0251",
                         "a '?Owned' protocol supports borrowing instance requirements and "
                         "readonly results",
                         function.span,
                         {{node(protocol.syntax).span, "scoped protocol declared here"}},
                         {"mutating, consuming and static requirements are not supported by this "
                          "scoped protocol contract"},
                         {}});
                    protocol.poisoned = true;
                }
                auto [previous, inserted] = names.emplace(function.name.value, requirement);
                if (!inserted && !same_requirement(previous->second, requirement, protocol.self)) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0251",
                         "incompatible inherited signatures for '" + name(function.name) + "'",
                         node(protocol.syntax).span,
                         {{sem_.functions[previous->second.value].span, "first requirement"},
                          {function.span, "conflicting requirement"}},
                         {"protocol composition does not overload method names"},
                         {}});
                }
            }
        }
    }
}

void Collector::check_protocol_constraints() {
    for (auto id : declared_parameters_) {
        const auto parameter = sem_.types.parameter(id);
        for (auto protocol : parameter.protocols) {
            for (auto member : sem_.types.protocol_associated[protocol.value]) {
                auto atom = sem_.types.associated_types[member.value].name;
                sem_.types.projection(parameter.type, atom, name(atom));
            }
        }
        std::unordered_map<uint32_t, sem::FunctionId> names;
        for (auto protocol : parameter.protocols) {
            for (auto requirement : sem_.protocols[protocol.value].inherited_requirements) {
                const auto& method = sem_.functions[requirement.value];
                auto [previous, inserted] = names.emplace(method.name.value, requirement);
                if (!inserted && previous->second != requirement &&
                    !same_requirement(previous->second, requirement, parameter.type)) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0251",
                         "generic constraints require incompatible signatures for '" +
                             name(method.name) + "'",
                         node(parameter.syntax).span,
                         {{sem_.functions[previous->second.value].span, "first requirement"},
                          {method.span, "conflicting requirement"}},
                         {"use protocols with matching method contracts"},
                         {}});
                }
            }
        }
    }
}

sem::FunctionId Collector::protocol_method(sem::TypeId owner, Atom method, NodeId where) {
    const auto protocols = sem_.types[owner].kind == sem::TypeKind::Dynamic
                               ? std::vector<sem::ProtocolId>{sem_.types.dynamic(owner).protocol}
                               : sem_.types.protocols_of(owner);
    sem::FunctionId result;
    for (auto protocol : protocols) {
        for (auto requirement : sem_.protocols[protocol.value].inherited_requirements) {
            const auto& candidate = sem_.functions[requirement.value];
            if (candidate.name != method || result == requirement) {
                continue;
            }
            if (result && !same_requirement(result, requirement, owner)) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0251",
                                     "method name has incompatible protocol signatures",
                                     node(where).span,
                                     {{sem_.functions[result.value].span, "first requirement"},
                                      {candidate.span, "conflicting requirement"}},
                                     {},
                                     {}});
                return {};
            }
            if (!result ||
                (candidate.const_function && !sem_.functions[result.value].const_function) ||
                (candidate.const_function == sem_.functions[result.value].const_function &&
                 !accessible(sem_.protocols[sem_.functions[result.value].requirement.value].syntax,
                             where) &&
                 accessible(sem_.protocols[candidate.requirement.value].syntax, where))) {
                result = requirement;
            }
        }
    }
    if (result && sem_.types[owner].kind != sem::TypeKind::Parameter) {
        visible(sem_.protocols[sem_.functions[result.value].requirement.value].syntax, where);
    }
    return result;
}

void Collector::inherit_allocation() {
    for (const auto& [type, requirements] : sem_.conformances) {
        for (const auto& [requirement, implementation] : requirements) {
            if (sem_.functions[requirement].allocates && implementation) {
                sem_.functions[implementation.value].allocates = true;
            }
        }
    }
}

void Collector::check_conformances() {
    // Visit declarations in source order for deterministic diagnostics.
    for (auto declaration : declarations_) {
        auto named = type_names_.find(qualified_name(declaration));
        if (named == type_names_.end() || sem_.types[named->second].declaration != declaration) {
            continue;
        }
        auto type = named->second;
        std::unordered_set<uint32_t> reported;
        auto protocols = sem_.types[type].protocols;
        check_conformance_scope(declaration, type, self_application(type), protocols, nullptr,
                                reported);
        if (auto found = type_extensions_.find(type.value); found != type_extensions_.end()) {
            for (auto index : found->second) {
                const auto& extension = extensions_[index];
                if (!node(extension.syntax).constraints.count || extension.failed) {
                    continue;
                }
                bool available = true;
                for (const auto& condition : extension.condition) {
                    if (condition.predicate && !sem_.types.holds(condition)) {
                        available = false;
                    }
                }
                if (!available) {
                    continue; // A ground-false predicate cannot introduce a conformance.
                }
                std::vector<sem::ProtocolId> conditional;
                for (const auto& site : conditional_sites_[type.value]) {
                    if (site.extension == index) {
                        conditional.push_back(site.protocol);
                    }
                }
                if (!conditional.empty()) {
                    check_conformance_scope(declaration, type, extension.self, conditional,
                                            &extension, reported);
                }
            }
        }
    }
    // Freeze ordinary functions at their declaration's bounds. A later concrete
    // instantiation must not strengthen a helper declared with only Iterator.
    for (auto& function : sem_.functions) {
        // Coroutine frames also borrow trailing effect evidence. Those input
        // indices follow the declared parameters, but live in a separate table.
        auto source_type = [&](const cfg::BorrowSource& input) {
            auto type = input.input < function.parameters.size()
                            ? function.parameters[input.input].type
                            : function.evidence.at(input.input - function.parameters.size()).type;
            return cfg::borrow_source_type(sem_.types, type, input);
        };
        for (auto input : function.borrow_contract.sources) {
            if (!function.borrow_contract.referents_only(input) &&
                sem_.types.view_iterator(source_type(input))) {
                auto& referents = function.borrow_contract.referent_sources;
                referents.insert(std::lower_bound(referents.begin(), referents.end(), input),
                                 input);
                std::erase(function.borrow_contract.lending_sources, input);
            } else if (!function.borrow_contract.referents_only(input) &&
                       !function.borrow_contract.lends_storage(input) &&
                       sem_.types.scoped_protocol_parameter(source_type(input))) {
                auto& lending = function.borrow_contract.lending_sources;
                lending.insert(std::lower_bound(lending.begin(), lending.end(), input), input);
            }
        }
        for (auto input : function.borrow_contract.referent_sources) {
            if (!cfg::readonly_view_shape(sem_.types, source_type(input)) ||
                (function.borrow_contract.sources == function.borrow_contract.referent_sources &&
                 !cfg::readonly_view_shape(sem_.types, function.result))) {
                error(function.syntax, "E0217",
                      "a ViewIterator source requires readonly result dependencies");
                break;
            }
        }
    }
}

void Collector::check_conformance_scope(NodeId declaration, sem::TypeId type, sem::TypeId self,
                                        const std::vector<sem::ProtocolId>& protocols,
                                        const Extension* extension,
                                        std::unordered_set<uint32_t>& reported) {
    const auto definition = sem_.types[type];
    auto site = extension ? extension->syntax : declaration;
    std::unordered_set<uint32_t> seen;
    std::vector<std::vector<sem::FunctionId>> groups;
    std::unordered_map<uint32_t, size_t> names;
    std::vector<sem::ProtocolId> derived;
    std::vector<std::string> derived_methods;
    unsigned exported_conformance = 0;
    bool view_conformance = false;
    // Only the marker effect's module may grant its capability by declaring a handler.
    for (auto declared : protocols) {
        auto marker = std::find_if(sem_.protocols[declared.value].closure.begin(),
                                   sem_.protocols[declared.value].closure.end(),
                                   [&](sem::ProtocolId p) { return marker_effect(p); });
        if (marker == sem_.protocols[declared.value].closure.end()) {
            continue;
        }
        auto protocol = *marker;
        if (source_module(site) != source_module(sem_.protocols[protocol.value].syntax)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0702",
                 "only the module that declares a marker effect may give it handlers",
                 node(site).span,
                 {{node(sem_.protocols[protocol.value].syntax).span,
                   "marker effect '" + sem_.protocols[protocol.value].name + "' declared here"}},
                 {"use a handler its module provides"},
                 {}});
        }
    }
    for (auto protocol_id : protocols) {
        const auto& protocol = sem_.protocols[protocol_id.value];
        if (protocol.poisoned) {
            continue;
        }
        if (protocol.scoped && sem_.types.scoped(self) &&
            (!cfg::descriptor_shape(sem_.types, self) ||
             !cfg::readonly_view_shape(sem_.types, self))) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0251",
                 "a scoped implementation of a '?Owned' protocol requires readonly view storage",
                 node(site).span,
                 {{node(protocol.syntax).span, "scoped protocol declared here"}},
                 {"exclusive views and resource guards are not supported"},
                 {}});
            continue;
        }
        view_conformance |= sem_.types.readonly_views_parameter(protocol.self) &&
                            sem_.types.iterator_parameter(protocol.self);
        auto parameter = std::get<sem::ParameterId>(sem_.types[protocol.self].data);
        check_constraints(parameter, {self, {}}, site, true);
        if (auto conformance = std::min(access_rank(node(declaration).modifiers),
                                        access_rank(node(protocol.syntax).modifiers));
            conformance >= 2) {
            exported_conformance = std::max(exported_conformance, conformance);
        }
        for (auto requirement : protocol.inherited_requirements) {
            if (!seen.insert(requirement.value).second) {
                continue;
            }
            auto atom = sem_.functions[requirement.value].name;
            auto [entry, inserted] = names.emplace(atom.value, groups.size());
            if (inserted) {
                groups.emplace_back();
            }
            groups[entry->second].push_back(requirement);
        }
    }
    if (view_conformance) {
        auto element = sem_.types.projection(self, c_.atoms.intern("Element"), "Element");
        if (!cfg::readonly_view_shape(sem_.types, self) || !element ||
            !cfg::readonly_view_shape(sem_.types, element)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0251",
                 "ViewIterator requires readonly dependencies in its state and Element",
                 node(site).span,
                 {},
                 {"remove mutable captures or yield a readonly view; use Iterator "
                  "for lending mutable results"},
                 {}});
        }
    }
    for (const auto& group : groups) {
        auto first = group.front();
        const auto& requirement = sem_.functions[first.value];
        auto spelling = name(requirement.name);
        bool valid = true;
        bool requires_const = false;
        std::vector<Label> labels;
        std::vector<sem::FunctionId> defaults;
        for (auto member : group) {
            const auto& method = sem_.functions[member.value];
            requires_const |= method.const_function;
            valid &= same_requirement(first, member, self);
            if (labels.size() < 14) {
                labels.push_back({method.span, "required method signature"});
            }
            if (method.default_implementation) {
                defaults.push_back(method.default_implementation);
            }
        }
        sem::FunctionId implementation;
        bool unimplied = false;
        std::string generic_mismatch;
        auto method_generics_label = [&](const sem::Function& required,
                                         const sem::Function& method) {
            auto describe = [&](const sem::Function& function) {
                std::string text;
                for (size_t i = owner_generics(function); i < function.declared_generics(); ++i) {
                    const auto& parameter = sem_.types.parameter(function.generics[i]);
                    text += (text.empty() ? "" : ", ") +
                            std::string(parameter.size ? "const " : "") + parameter.display_name;
                }
                return text.empty() ? std::string("none") : "<" + text + ">";
            };
            return "own generic parameters " + describe(method) + "; the requirement declares " +
                   describe(required) +
                   " (same count and kinds in order; bounds may be weaker, never stronger)";
        };
        auto found = methods_.find(definition.name + "." + spelling);
        if (found != methods_.end()) {
            implementation = found->second;
            const auto& method = sem_.functions[implementation.value];
            if (!witness_effects_match(requirement, method, self)) {
                if (reported.insert(first.value).second) {
                    report_witness_effects(first, implementation, self);
                }
                continue;
            }
            auto own = requirement.declared_generics() - owner_generics(requirement);
            bool arity = method.declared_generics() == definition.parameters.size() + own &&
                         owner_generics(method) == definition.parameters.size();
            valid &= arity && same_requirement(first, implementation, self);
            auto mapping = owner_substitution(method, self);
            bool mapped =
                arity && (!own || map_method_generics(method, requirement,
                                                      requirement_instance(first, self), mapping));
            if (!arity || (own && !mapped)) {
                generic_mismatch = method_generics_label(requirement, method);
            } else if (own && !valid) {
                for (size_t i = 0; i < own; ++i) {
                    auto witness_parameter = method.generics[owner_generics(method) + i];
                    const auto parameter = sem_.types.parameter(witness_parameter);
                    if (parameter.size ||
                        sem_.types.holds({parameter.syntax, parameter.type, {}, witness_parameter},
                                         mapping)) {
                        continue;
                    }
                    const auto& required = sem_.types.parameter(requirement.generics[1 + i]);
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0254",
                         "the implementation of '" + spelling + "' requires a stronger bound on '" +
                             parameter.display_name + "' than the requirement declares for '" +
                             required.display_name + "'",
                         node(parameter.syntax).span,
                         {{node(required.syntax).span, "the requirement's parameter"},
                          {requirement.span, "required method signature"}},
                         {"a witness accepts every argument the requirement allows: remove the "
                          "extra bound, or add it to the requirement"},
                         {}});
                    reported.insert(first.value);
                    break;
                }
            }
            // The implementation's where clauses (including its extension's condition)
            // must follow from this scope: a conditional conformance's own condition
            // holds on its copies. Its own generics are read as the requirement's.
            const auto& substitution = mapping;
            for (const auto& constraint : method.constraints) {
                if (!sem_.types.holds(constraint, substitution)) {
                    std::vector<Label> where_labels{
                        {node(constraint.syntax).span, "required here"}};
                    if (extension) {
                        where_labels.push_back(
                            {node(extension->syntax).span, "this conformance's condition"});
                    }
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0254",
                         extension
                             ? "the implementation of '" + spelling +
                                   "' requires a constraint that this conformance's "
                                   "condition does not imply"
                             : std::string("a protocol implementation cannot require stronger "
                                           "where constraints"),
                         node(method.syntax).span,
                         std::move(where_labels),
                         {"add the constraint to the conformance's where clause, or remove it "
                          "from the implementation"},
                         {}});
                    valid = false;
                    unimplied = true;
                }
            }
            unsigned requirement_access = 0;
            for (auto id : group) {
                requirement_access = std::max(
                    requirement_access,
                    access_rank(
                        node(sem_.protocols[sem_.functions[id.value].requirement.value].syntax)
                            .modifiers));
            }
            auto needed = std::min(exported_conformance, requirement_access);
            valid &= needed < 2 || access_rank(node(method.syntax).modifiers) >= needed;
            labels.push_back(
                {method.span, generic_mismatch.empty()
                                  ? std::string("concrete implementation")
                                  : "concrete implementation with " + generic_mismatch});
        } else if (defaults.size() == 1) {
            implementation = defaults.front();
            auto owner = sem_.functions[implementation.value].default_owner;
            if (derivable_protocol(owner)) {
                derived_methods.push_back(spelling);
                if (std::find(derived.begin(), derived.end(), owner) == derived.end()) {
                    derived.push_back(owner);
                }
            }
        }
        if (implementation && requires_const &&
            !sem_.functions[implementation.value].const_function) {
            valid = false;
            labels.push_back({sem_.functions[implementation.value].span,
                              "this implementation must be declared const"});
        }
        if (valid && !implementation && incomplete(type)) {
            continue;
        }
        if (!valid || !implementation) {
            if (!reported.insert(first.value).second || (unimplied && extension)) {
                continue;
            }
            auto message = !valid ? "incompatible signatures for protocol method '" + spelling + "'"
                           : defaults.size() > 1
                               ? "competing defaults for protocol method '" + spelling + "'"
                               : "'" + definition.name + "' does not implement protocol method '" +
                                     spelling + "'";
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0251",
                 std::move(message),
                 node(site).span,
                 std::move(labels),
                 {defaults.size() > 1
                      ? "declare a matching concrete method to resolve the defaults"
                      : "labels, types, ownership, result, unsafe status, from sources, "
                        "mutability and generic parameters must match"},
                 {}});
            continue;
        }
        if (!sem_.functions[implementation.value].cpu_features.empty()) {
            // Generic and dynamic calls reach a witness through the requirement, which
            // carries no CPU features (E0831 could not check them).
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0830",
                 "the implementation of protocol method '" + spelling +
                     "' cannot require CPU features",
                 node(site).span,
                 {{sem_.functions[implementation.value].span, "declared with @target_features"}},
                 {"call a separate @target_features function from the implementation inside "
                  "unsafe, after checking arm64.is_supported"},
                 {}});
        }
        for (auto member : group) {
            sem_.conformances[type.value][member.value] = implementation;
        }
        if (view_conformance && sem_.functions[implementation.value].iterator_next) {
            const auto& witness = sem_.functions[implementation.value];
            auto substitution =
                witness.default_owner && !witness.generics.empty()
                    ? sem::Substitution{{witness.generics.front().value, sem::Argument{self, {}}}}
                    : owner_substitution(witness, self);
            if (std::none_of(sem_.view_refinements.begin(), sem_.view_refinements.end(),
                             [&](const auto& entry) {
                                 return entry.function == implementation &&
                                        entry.substitution == substitution;
                             })) {
                sem_.view_refinements.push_back(
                    {implementation, std::move(substitution), node(site).span});
            }
        }
    }
    check_derived(declaration, self, derived, derived_methods,
                  extension ? extension->syntax : NodeId{});
}
}
