#ifndef YUGO_CFG_SCOPED_H
#define YUGO_CFG_SCOPED_H
#include "yugo/cfg.h"
#include <optional>
#include <unordered_map>

namespace yugo::cfg {
// Source paths name only record/tuple fields. Invalid metadata is never repaired
// by the borrow checker, including when that optional checker is disabled.
template <class Types, class TypeId>
TypeId borrow_source_type(Types& types, TypeId type, const BorrowSource& source) {
    using Kind = decltype(types[type].kind);
    if (source.path.size() > 256) {
        return {};
    }
    for (auto field : source.path) {
        if (!types.valid(type) ||
            (types[type].kind != Kind::Record && types[type].kind != Kind::Tuple) ||
            types.record(type).union_layout || field >= types.record(type).fields.size()) {
            return {};
        }
        type = types.record(type).fields[field].type;
    }
    return type;
}
template <class Types, class TypeId> bool addressable_views(Types& types, TypeId id);
template <class Types, class TypeId> bool scoped_owner(Types& types, TypeId id);
template <class Types, class TypeId>
bool readonly_view_shape(Types& types, TypeId id, unsigned depth = 0);
template <class Types, class TypeId> bool readonly_views_parameter(Types& types, TypeId id) {
    if constexpr (requires { types.readonly_views_parameter(id); }) {
        return types.readonly_views_parameter(id);
    }
    return false;
}
// Heap owners that may hold views (their payload is part of the owner's storage or,
// for Shared, immutable); Weak, Kutu, Mutex, Thread, cells and allocators may not.
inline bool heap_view_owner(OwnerKind kind) {
    return kind == OwnerKind::Storage || kind == OwnerKind::Unique || shared_family(kind);
}
template <class Types, class TypeId> bool view_only_parameter(Types& types, TypeId id) {
    if constexpr (requires { types.view_only_parameter(id); }) {
        return types.view_only_parameter(id);
    } else {
        return false;
    }
}
template <class Types, class TypeId> bool closure_environment(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    return types.valid(id) && types[id].kind == Kind::Record && bool(types.record(id).closure);
}
// Only the compiler can construct core.ColumnsWrite: its spans refer to distinct
// columns, so the borrow checker can treat the result leaves as disjoint.
template <class Types, class TypeId> bool disjoint_columns(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    return types.valid(id) && types[id].kind == Kind::Record && types.record(id).column_view == 2;
}
template <class Types, class TypeId> bool iterator_state(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id)) {
        return false;
    }
    if constexpr (requires { types.iterator_parameter(id); }) {
        if (types.iterator_parameter(id)) {
            return true;
        }
    }
    return types[id].kind == Kind::Record && types.record(id).iterator_state;
}
template <class Types, class TypeId>
bool contract_children(Types& types, TypeId id, std::vector<TypeId>& children) {
    using Kind = decltype(types[id].kind);
    children.clear();
    auto kind = types[id].kind;
    if constexpr (requires { Kind::Coroutine; }) {
        if (kind == Kind::Coroutine) {
            children = types.coroutine(id).inputs;
            return true;
        }
    }
    if (kind == Kind::Record || kind == Kind::Tuple) {
        for (const auto& field : types.record(id).fields) {
            children.push_back(field.type);
        }
        return true;
    }
    if (kind == Kind::Enum) {
        for (const auto& variant : types.enumeration(id).variants) {
            children.push_back(variant.payload);
        }
        return true;
    }
    return false;
}
struct ContractShape {
    enum class State { Unscoped, Uniform, Mixed, Uncovered } state = State::Unscoped;
    std::vector<BorrowSource> sources = {};
};
template <class Types, class TypeId>
ContractShape contract_shape(Types& types, TypeId type, std::vector<uint32_t>& path,
                             const BorrowContract& contract, unsigned depth = 0) {
    using State = ContractShape::State;
    if (!types.valid(type) || !types.scoped(type)) {
        return {};
    }
    for (const auto& component : contract.components) {
        if (component.path.size() <= path.size() &&
            std::equal(component.path.begin(), component.path.end(), path.begin())) {
            return {State::Uniform, component.sources};
        }
    }
    std::vector<TypeId> children;
    if (depth > 256 || !contract_children(types, type, children)) {
        return {State::Uncovered};
    }
    ContractShape result;
    for (uint32_t i = 0; i < children.size(); ++i) {
        path.push_back(i);
        auto child = contract_shape(types, children[i], path, contract, depth + 1);
        path.pop_back();
        if (child.state == State::Uncovered) {
            return child;
        }
        if (child.state == State::Unscoped) {
            continue;
        }
        if (result.state == State::Unscoped) {
            result = std::move(child);
        } else if (child.state == State::Mixed || result.state == State::Mixed ||
                   child.sources != result.sources) {
            result = {State::Mixed};
        }
    }
    return result;
}
template <class Types, class TypeId>
void emit_contract(Types& types, TypeId type, std::vector<uint32_t>& path,
                   const BorrowContract& contract, std::vector<BorrowComponent>& out) {
    auto shape = contract_shape(types, type, path, contract);
    if (shape.state == ContractShape::State::Uniform) {
        out.push_back({path, std::move(shape.sources)});
        return;
    }
    if (shape.state != ContractShape::State::Mixed) {
        return;
    }
    std::vector<TypeId> children;
    contract_children(types, type, children);
    for (uint32_t i = 0; i < children.size(); ++i) {
        path.push_back(i);
        emit_contract(types, children[i], path, contract, out);
        path.pop_back();
    }
}
// The canonical form of a labelled contract for `result`: every component names
// existing scoped structure, components are prefix-free, every scoped leaf is
// covered, siblings with equal sources collapse into their parent and a collapsed
// root becomes a uniform contract. `drop_unscoped` forgets components whose subtree
// owns no views, as after substituting a type argument. Invalid contracts yield none.
template <class Types, class TypeId>
std::optional<BorrowContract> canonical_contract(Types& types, TypeId result,
                                                 const BorrowContract& contract,
                                                 bool drop_unscoped = false) {
    if (contract.components.empty()) {
        return contract;
    }
    if (contract.independent || !types.valid(result)) {
        return std::nullopt;
    }
    BorrowContract labelled;
    std::vector<TypeId> children;
    for (const auto& component : contract.components) {
        const auto& sources = component.sources;
        if (!std::is_sorted(sources.begin(), sources.end()) ||
            std::adjacent_find(sources.begin(), sources.end()) != sources.end()) {
            return std::nullopt;
        }
        auto type = result;
        for (auto index : component.path) {
            if (!contract_children(types, type, children) || index >= children.size()) {
                return std::nullopt;
            }
            type = children[index];
        }
        if (!types.scoped(type)) {
            if (drop_unscoped) {
                continue;
            }
            return std::nullopt;
        }
        labelled.components.push_back(component);
    }
    std::sort(labelled.components.begin(), labelled.components.end());
    for (size_t i = 1; i < labelled.components.size(); ++i) {
        const auto& before = labelled.components[i - 1].path;
        const auto& after = labelled.components[i].path;
        if (before.size() <= after.size() &&
            std::equal(before.begin(), before.end(), after.begin())) {
            return std::nullopt; // Overlapping components; sorting puts a prefix first.
        }
    }
    std::vector<uint32_t> path;
    auto shape = contract_shape(types, result, path, labelled);
    if (shape.state == ContractShape::State::Uncovered) {
        return std::nullopt;
    }
    BorrowContract canonical;
    if (shape.state == ContractShape::State::Unscoped) {
        return canonical;
    }
    if (shape.state == ContractShape::State::Uniform) {
        canonical.sources = std::move(shape.sources);
        for (auto source : contract.referent_sources) {
            if (canonical.contains(source)) {
                canonical.referent_sources.push_back(source);
            }
        }
        for (auto source : contract.lending_sources) {
            if (canonical.contains(source)) {
                canonical.lending_sources.push_back(source);
            }
        }
        return canonical;
    }
    emit_contract(types, result, path, labelled, canonical.components);
    for (const auto& component : canonical.components) {
        canonical.sources.insert(canonical.sources.end(), component.sources.begin(),
                                 component.sources.end());
    }
    std::sort(canonical.sources.begin(), canonical.sources.end());
    canonical.sources.erase(std::unique(canonical.sources.begin(), canonical.sources.end()),
                            canonical.sources.end());
    for (auto source : contract.referent_sources) {
        if (canonical.contains(source)) {
            canonical.referent_sources.push_back(source);
        }
    }
    for (auto source : contract.lending_sources) {
        if (canonical.contains(source)) {
            canonical.lending_sources.push_back(source);
        }
    }
    return canonical;
}
// Structural validity of labelled components (uniform contracts are always valid
// here). A component may name no input only when the environment covers it.
template <class Types, class TypeId>
bool contract_components_valid(Types& types, TypeId result, const BorrowContract& contract,
                               bool environment = false) {
    if (!std::is_sorted(contract.lending_sources.begin(), contract.lending_sources.end()) ||
        std::adjacent_find(contract.lending_sources.begin(), contract.lending_sources.end()) !=
            contract.lending_sources.end() ||
        std::any_of(contract.lending_sources.begin(), contract.lending_sources.end(),
                    [&](auto source) {
                        return !contract.contains(source) || contract.referents_only(source);
                    })) {
        return false;
    }
    if (!std::is_sorted(contract.referent_sources.begin(), contract.referent_sources.end()) ||
        std::adjacent_find(contract.referent_sources.begin(), contract.referent_sources.end()) !=
            contract.referent_sources.end() ||
        std::any_of(contract.referent_sources.begin(), contract.referent_sources.end(),
                    [&](auto source) { return !contract.contains(source); })) {
        return false;
    }
    if (contract.components.empty()) {
        return !contract.independent || contract.sources.empty();
    }
    for (const auto& component : contract.components) {
        if (component.sources.empty() && !environment) {
            return false;
        }
        for (auto source : component.sources) {
            if (!contract.contains(source)) {
                return false;
            }
        }
    }
    auto canonical = canonical_contract(types, result, contract);
    return canonical && *canonical == contract;
}
// Normalize a previously checked generic signature after type substitution. This
// is not a verifier repair: explicit signatures and externally supplied MIR must
// still pass function_contract_valid without normalization.
template <class Types, class TypeId>
void specialize_function_contract(Types& types, FunctionType<TypeId>& signature) {
    using Kind = decltype(types[signature.result].kind);
    auto& contract = signature.borrow_contract;
    if (!types.valid(signature.result)) {
        return;
    }
    if (!types.scoped(signature.result)) {
        contract = {};
        signature.borrows_environment = false;
        return;
    }
    bool declared = contract.declared() || signature.borrows_environment;
    auto ineligible = [&](const BorrowSource& source) {
        if (source.input >= signature.parameters.size()) {
            return false; // Preserve malformed metadata for verification.
        }
        auto type = signature.parameters[source.input];
        return signature.convention(source.input) == Convention::Owned && types.valid(type) &&
               !types.scoped(type) && !(signature.unsafe && types[type].kind == Kind::Pointer);
    };
    std::erase_if(contract.sources, ineligible);
    std::erase_if(contract.referent_sources, ineligible);
    std::erase_if(contract.lending_sources, ineligible);
    for (auto& component : contract.components) {
        std::erase_if(component.sources, ineligible);
    }
    if (auto canonical = canonical_contract(types, signature.result, contract, true)) {
        contract = std::move(*canonical);
    }
    // A mixed labelled contract cannot spell an independent component. A uniform
    // superset is conservative when specialization makes only some parts independent.
    if (!signature.borrows_environment &&
        std::any_of(contract.components.begin(), contract.components.end(),
                    [](const auto& part) { return part.sources.empty(); })) {
        contract.components.clear();
    }
    if (declared && contract.sources.empty() && contract.components.empty() &&
        !signature.borrows_environment) {
        contract.independent = true;
    }
}

// Body signatures store names beside parameter types; coroutine callers use the
// frame type as `result`, rather than the body's output type.
template <class Types, class Function, class TypeId>
void specialize_body_contract(Types& types, Function& function, TypeId result) {
    if (!function.borrow_contract.declared()) {
        return;
    }
    if (!types.scoped(result)) {
        function.borrow_contract = {};
        return;
    }
    FunctionType<TypeId> signature;
    signature.result = result;
    signature.unsafe = function.unsafe;
    signature.borrow_contract = function.borrow_contract;
    for (const auto& parameter : function.parameters) {
        signature.parameters.push_back(parameter.type);
        signature.conventions.push_back(parameter.convention);
    }
    specialize_function_contract(types, signature);
    function.borrow_contract = std::move(signature.borrow_contract);
}

// Shared shape checks, independent of optional lifetime validation. An internal
// callable signature may additionally name its hidden environment as a source.
template <class Types, class TypeId>
bool function_contract_valid(Types& types, const FunctionType<TypeId>& signature,
                             bool environment = false) {
    using Kind = decltype(types[signature.result].kind);
    if (!types.valid(signature.result) ||
        (types[signature.result].kind != Kind::Never && !types.sized(signature.result)) ||
        (!signature.conventions.empty() &&
         signature.conventions.size() != signature.parameters.size()) ||
        (signature.borrows_environment && !environment)) {
        return false;
    }
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        auto parameter = signature.parameters[i];
        auto mode = signature.convention(i);
        if (!types.valid(parameter) || parameter.value == 1 ||
            types[parameter].kind == Kind::Never || mode < Convention::Owned ||
            mode > Convention::Out || (mode == Convention::Owned && !types.sized(parameter))) {
            return false;
        }
        if (mode != Convention::Owned && types.scoped(parameter) &&
            !closure_environment(types, parameter) && !addressable_views(types, parameter) &&
            !scoped_owner(types, parameter) &&
            !(mode == Convention::Borrowing && types[parameter].kind == Kind::Guard)) {
            if constexpr (requires { types.callable(parameter); }) {
                if (!types.callable(parameter)) {
                    return false;
                }
            } else {
                return false;
            }
        }
    }
    auto& sources = signature.borrow_contract.sources;
    if (!std::is_sorted(sources.begin(), sources.end()) ||
        std::adjacent_find(sources.begin(), sources.end()) != sources.end() ||
        types.scoped(signature.result) !=
            (signature.borrow_contract.declared() || signature.borrows_environment) ||
        (signature.borrow_contract.independent && signature.borrows_environment) ||
        !contract_components_valid(types, signature.result, signature.borrow_contract,
                                   signature.borrows_environment)) {
        return false;
    }
    for (auto source : sources) {
        if (source.input >= signature.parameters.size()) {
            return false;
        }
        auto type = signature.parameters[source.input];
        auto selected = borrow_source_type(types, type, source);
        if (!selected) {
            return false;
        }
        if (signature.borrow_contract.referents_only(source) &&
            (!readonly_view_shape(types, selected) ||
             (!signature.borrows_environment &&
              sources == signature.borrow_contract.referent_sources &&
              !readonly_view_shape(types, signature.result)))) {
            return false;
        }
        if (signature.convention(source.input) == Convention::Owned && !types.scoped(type) &&
            !(signature.unsafe && types[type].kind == Kind::Pointer)) {
            return false;
        }
    }
    return true;
}
// Storage policy, not lifetime proof: both checking modes enforce this shape.
// Query by type graph, never by array extent. Owned metadata must be Copyable;
// resource guards have cleanup dependencies and are deliberately excluded. Fields
// may be mutable: the optional checker tracks strong and weak descriptor updates.
template <class Types, class TypeId>
bool descriptor_shape(Types& types, TypeId id, std::unordered_map<uint32_t, bool>& memo,
                      unsigned depth = 0) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || depth > 256) {
        return false;
    }
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = false;
    auto kind = types[id].kind;
    bool valid = true;
    if (kind == Kind::Reference || kind == Kind::Span) {
        valid = true;
    } else if (kind == Kind::Guard) {
        valid = false;
    } else if (!types.scoped(id)) {
        // Owned fields, Copyable or not: their cleanup never sees the views beside them.
        valid = true;
    } else if (view_only_parameter(types, id)) {
        valid = true;
    } else if (kind == Kind::Owner) {
        auto owner = types.owner(id);
        valid =
            heap_view_owner(owner.kind) && descriptor_shape(types, owner.element, memo, depth + 1);
    } else if (kind == Kind::ManualStorage) {
        // An Uninit slot of a container of views; Manual storage never holds views.
        auto storage = types.manual_storage(id);
        valid = !storage.initialized && descriptor_shape(types, storage.element, memo, depth + 1);
    } else if (kind == Kind::Record || kind == Kind::Tuple) {
        // A container of views may have a destructor, and so may core's scoped SubRegion
        // (Collect allows it nowhere else): its drop keeps every dependency until cleanup.
        const auto record = types.record(id);
        for (auto field : record.fields) {
            valid &= descriptor_shape(types, field.type, memo, depth + 1);
        }
    } else if (kind == Kind::Enum) {
        for (auto variant : types.enumeration(id).variants) {
            valid &= descriptor_shape(types, variant.payload, memo, depth + 1);
        }
    } else if (kind == Kind::Array) {
        valid = descriptor_shape(types, types.array(id).element, memo, depth + 1);
    } else {
        valid = false;
    }
    memo[id.value] = valid;
    return valid;
}
template <class Types, class TypeId> bool descriptor_shape(Types& types, TypeId id) {
    std::unordered_map<uint32_t, bool> memo;
    return descriptor_shape(types, id, memo);
}
template <class Types, class TypeId> bool coroutine_frame(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id)) {
        return false;
    }
    if constexpr (requires { Kind::Coroutine; }) {
        if (types[id].kind == Kind::Coroutine) {
            return true;
        }
    }
    if constexpr (requires { types.record(id).coroutine; }) {
        if (types[id].kind == Kind::Record) {
            auto definition = types[id].definition ? types[id].definition : id;
            return bool(types.record(definition).coroutine);
        }
    }
    return false;
}
// Inline iterator state/results may combine owned values with scoped descriptors.
// This is deliberately separate from descriptor_shape and heap_view_shape: admitting
// a moved value beside a Ref must not admit exclusive views into heap containers.
template <class Types, class TypeId>
bool iterator_value_shape(Types& types, TypeId id, std::unordered_map<uint32_t, bool>& memo,
                          unsigned depth = 0) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || id.value == 1 || depth > 256) {
        return false;
    }
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = false;
    const auto kind = types[id].kind;
    bool valid = true;
    if (kind == Kind::Guard) {
        valid = false;
    } else if (!types.scoped(id) || kind == Kind::Reference || kind == Kind::Span ||
               closure_environment(types, id) || coroutine_frame(types, id)) {
        valid = true;
    } else if (kind == Kind::Record || kind == Kind::Tuple) {
        const auto data = types.record(id);
        valid = (kind == Kind::Tuple || data.iterator_state || descriptor_shape(types, id)) &&
                !data.destructor;
        for (auto field : data.fields) {
            valid &= iterator_value_shape(types, field.type, memo, depth + 1);
        }
    } else if (kind == Kind::Enum) {
        const auto data = types.enumeration(id);
        valid = data.family != decltype(data.family)::User;
        for (auto variant : data.variants) {
            valid &= iterator_value_shape(types, variant.payload, memo, depth + 1);
        }
    } else if (kind == Kind::Array) {
        valid = iterator_value_shape(types, types.array(id).element, memo, depth + 1);
    } else if constexpr (requires { types.maybe_scoped_parameter(id); }) {
        valid = types.maybe_scoped_parameter(id) || descriptor_shape(types, id);
    } else {
        valid = descriptor_shape(types, id);
    }
    memo[id.value] = valid;
    return valid;
}
template <class Types, class TypeId> bool iterator_value_shape(Types& types, TypeId id) {
    std::unordered_map<uint32_t, bool> memo;
    return iterator_value_shape(types, id, memo);
}
// A result borrowing such storage retains its storage and captured dependencies.
// References still carry separate nested loans, so writes into borrowed storage
// obey the ordinary escape and alias rules. Pure descriptor aggregates lend referents.
// A scoped value that owns storage of its own besides its views: an iterator state, or a
// scoped record with a destructor (only core's SubRegion, whose memory ends with its deinit).
// Borrowing one lends its storage as well as what its views reach.
template <class Types, class TypeId> bool scoped_owner(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || !types.scoped(id)) {
        return false;
    }
    if ((types[id].kind == Kind::Record || types[id].kind == Kind::Tuple) &&
        types.record(id).destructor) {
        return true;
    }
    return iterator_state(types, id) ||
           (!descriptor_shape(types, id) && iterator_value_shape(types, id));
}
// Prove that every captured dependency is readonly. This is independent of
// Copyable and cleanup: an abstract iterator may still own resources and pin loans.
// Unknown shapes and bounded-out traversals never establish the guarantee.
template <class Types, class TypeId>
bool readonly_view_shape_impl(Types& types, TypeId id, std::unordered_map<uint32_t, bool>& memo,
                              size_t& work, unsigned depth) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || depth > 256 || ++work > 65536) {
        return false;
    }
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = false;
    if (!types.scoped(id) || view_only_parameter(types, id) ||
        readonly_views_parameter(types, id)) {
        return memo[id.value] = true;
    }
    auto child = [&](TypeId type) {
        return readonly_view_shape_impl(types, type, memo, work, depth + 1);
    };
    bool valid = false;
    switch (types[id].kind) {
    case Kind::Reference:
        valid = !types.pointer(id).writable && child(types.pointer(id).element);
        break;
    case Kind::Span:
        valid = !types.span(id).writable && child(types.span(id).element);
        break;
    case Kind::Record:
    case Kind::Tuple:
        valid = !closure_environment(types, id) && !coroutine_frame(types, id);
        for (auto field : types.record(id).fields) {
            if (!valid || !child(field.type)) {
                valid = false;
                break;
            }
        }
        break;
    case Kind::Enum:
        valid = true;
        for (auto variant : types.enumeration(id).variants) {
            if (!child(variant.payload)) {
                valid = false;
                break;
            }
        }
        break;
    case Kind::Array:
        valid = child(types.array(id).element);
        break;
    case Kind::Owner:
        valid = child(types.owner(id).element);
        break;
    case Kind::ManualStorage:
        valid = child(types.manual_storage(id).element);
        break;
    default:
        break;
    }
    return memo[id.value] = valid;
}
template <class Types, class TypeId>
bool readonly_view_shape(Types& types, TypeId id, unsigned depth) {
    std::unordered_map<uint32_t, bool> memo;
    size_t work = 0;
    return readonly_view_shape_impl(types, id, memo, work, depth);
}
// Frames are polled in place, so their bindings may be mutable like closures.
// A maybe-scoped generic parameter is a callback or future; its scoped
// instantiations are closure environments and frames, both rebindable.
template <class Types, class TypeId> bool rebindable_view(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    if constexpr (requires { types.maybe_scoped_parameter(id); }) {
        if (types.maybe_scoped_parameter(id)) {
            return true;
        }
    }
    return types[id].kind == Kind::Reference || types[id].kind == Kind::Span ||
           closure_environment(types, id) || coroutine_frame(types, id) || scoped_owner(types, id);
}
template <class Types, class TypeId> bool addressable_views(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || !types.scoped(id) || closure_environment(types, id) ||
        coroutine_frame(types, id) || types[id].kind == Kind::Guard) {
        return false;
    }
    if constexpr (requires { types.maybe_scoped_parameter(id); }) {
        if (types.maybe_scoped_parameter(id)) {
            // A `?Storable` value may be any view or aggregate of views.
            return types.view_only_parameter(id) || iterator_state(types, id) ||
                   types.any_scoped_parameter(id);
        }
    }
    return descriptor_shape(types, id) || scoped_owner(types, id);
}
template <class Types, class TypeId>
bool exclusive_views(Types& types, TypeId id, unsigned depth = 0) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || !types.scoped(id) || depth > 256) {
        return false;
    }
    auto kind = types[id].kind;
    if (kind == Kind::Reference) {
        return types.pointer(id).writable ||
               exclusive_views(types, types.pointer(id).element, depth + 1);
    }
    if (kind == Kind::Span) {
        return types.span(id).writable || exclusive_views(types, types.span(id).element, depth + 1);
    }
    if (kind == Kind::Record || kind == Kind::Tuple) {
        for (const auto& field : types.record(id).fields) {
            if (exclusive_views(types, field.type, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (kind == Kind::Enum) {
        for (const auto& variant : types.enumeration(id).variants) {
            if (exclusive_views(types, variant.payload, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (kind == Kind::Array) {
        return exclusive_views(types, types.array(id).element, depth + 1);
    }
    if (kind == Kind::Owner) {
        return exclusive_views(types, types.owner(id).element, depth + 1);
    }
    if (kind == Kind::ManualStorage) {
        return exclusive_views(types, types.manual_storage(id).element, depth + 1);
    }
    return false;
}
// What a view-only `?Owned` parameter or a heap container may hold: an owned value,
// or a value whose views are all read-only (views, aggregates and containers of them).
template <class Types, class TypeId> bool heap_view_shape(Types& types, TypeId id) {
    if (!types.valid(id)) {
        return false;
    }
    if (!types.scoped(id) || view_only_parameter(types, id)) {
        return true;
    }
    return addressable_views(types, id) && !exclusive_views(types, id);
}
// A bare descriptor, as opposed to an aggregate holding descriptors.
template <class Types, class TypeId> bool bare_view(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    return types.valid(id) && (types[id].kind == Kind::Reference || types[id].kind == Kind::Span);
}
template <class Types, class TypeId>
bool inline_views(Types& types, TypeId id, unsigned depth = 0) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || !types.scoped(id) || depth > 256) {
        return false;
    }
    auto kind = types[id].kind;
    if (kind == Kind::Owner || kind == Kind::ManualStorage) {
        return false;
    }
    if (kind == Kind::Record || kind == Kind::Tuple) {
        if (types.record(id).scoped || closure_environment(types, id) ||
            coroutine_frame(types, id)) {
            return true;
        }
        for (const auto& field : types.record(id).fields) {
            if (inline_views(types, field.type, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (kind == Kind::Enum) {
        for (const auto& variant : types.enumeration(id).variants) {
            if (inline_views(types, variant.payload, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (kind == Kind::Array) {
        return inline_views(types, types.array(id).element, depth + 1);
    }
    return true;
}
} // namespace yugo::cfg
#endif
