#include "engine.h"
#include <algorithm>

namespace yugo::proof {
// External storage uses positive identities. The first binding_limit negative
// identities address typed locals. The remaining identities are fresh byte stores.
TermId Generator::raw_owned(TermId id) {
    return compare("<", id, op("-", number(0), number(binding_limit)));
}
TermId Generator::raw_alive(RawPointer pointer, const State& state) {
    if (!active_ || !state.values.contains(active_)) {
        unsupported(function().span, "raw memory requires executable storage");
    }
    auto active =
        logic_.app("select", logic::Context::boolean, {state.values.at(active_).term, pointer.id});
    return logic_.both(pointer.live, logic_.either(compare(">", pointer.id, number(0)), active));
}
void Generator::raw_mark(uint32_t root, TermId index, TermId flag, State& state) {
    auto& mask = state.values.at(root);
    mask.term = logic_.app("store", sort(mask.type), {mask.term, index, flag});
}
void Generator::raw_local_only(SourceSpan span) {
    if (view_depth_ || !p_.bodies.at(function().executable.value).loops.empty()) {
        unsupported(
            span, "raw lifetime changes need a straight-line or branching function without loops");
    }
}
Value Generator::raw_allocate(TypeId type, TermId size, TermId alignment, TermId success,
                              State& state, SourceSpan span, bool manual) {
    raw_local_only(span);
    if (allocations_.size() >= binding_limit) {
        throw std::length_error("verification raw allocation budget exceeded");
    }
    auto id = op("-", number(0), number(binding_limit + allocations_.size() + 1));
    auto address = fresh(math_type, "allocation");
    auto aligned = logic_.equal(op("mod", address, alignment), number(0));
    state.path = logic_.both(
        state.path,
        logic_.implies(success, logic_.both(compare(">", address, number(0)), aligned)));
    RawPointer p{id, number(0), number(0), size, address, truth(true), truth(true)};
    raw_mark(active_, id, success, state);
    // Each allocation uses a fresh key interval. Its bytes start uninitialized.
    auto i = fresh(math_type, "empty_byte", true);
    auto inside =
        logic_.both(compare("<=", raw_key(p), i), compare("<", i, op("+", raw_key(p), size)));
    auto flag =
        logic_.app("select", logic::Context::boolean, {state.values.at(initialized_).term, i});
    state.path = logic_.both(
        state.path,
        logic_.implies(success,
                       logic_.quantify(true, i, logic_.implies(inside, logic_.negate(flag)))));
    allocations_.push_back({id, size, alignment, manual, span});
    return pack_pointer(type, p);
}
void Generator::raw_storage_call(const cfg::Instruction& in, Value& result, State& state,
                                 bool bytes, bool release) {
    raw_local_only(in.span);
    auto operand = [&](size_t i) { return state.values.at(in.operands.at(i).value); };
    auto& types = c_.semantics.types;
    if (!system_allocator_ || operand(in.operands.size() - 1).term != system_allocator_) {
        unsupported(in.span, "raw allocation requires the system allocator");
    }
    assumptions_.insert("The system allocator returns fresh aligned storage or reports failure and "
                        "releases matching allocations.");
    auto pointer =
        release
            ? operand(0).type
            : native(
                  types.record(types.enumeration(native_type(result.type)).variants.at(1).payload)
                      .fields.at(0)
                      .type);
    auto element = types.pointer(native_type(pointer)).element;
    if (!types.integer(element)) {
        unsupported(in.span, "raw allocations require integer elements");
    }
    auto width = types.numeric(element).bits;
    auto size = op("*", integer_term(operand(release)), number(width / 8));
    auto alignment = bytes ? integer_term(operand(release + 1))
                           : number(c_.module.target.layout.integer(width).alignment);
    if (bytes) {
        auto a = region_constant(alignment);
        if (!a || !*a || (*a & (*a - 1))) {
            unsupported(in.span, "raw byte allocations require a constant power-of-two alignment");
        }
    }
    auto fits = logic_.both(compare("<=", number(0), size),
                            compare("<=", size, number(c_.module.target.layout.max_object_size)));
    if (!release) {
        auto success = logic_.both(fits, fresh(bool_type, "allocation_success"));
        auto value = raw_allocate(pointer, size, alignment, success, state, in.span, false);
        auto some = construct(result.type, {value}, 1, &state, in.span);
        auto none = construct(result.type, {}, 0, &state, in.span);
        result = merge_value(success, some, none);
        return;
    }
    auto p = unpack_pointer(operand(0));
    auto same = truth(false);
    for (const auto& allocation : allocations_) {
        if (!allocation.manual) {
            auto matches = logic_.both(logic_.equal(size, allocation.size),
                                       logic_.equal(alignment, allocation.alignment));
            same = logic_.either(same, logic_.both(matches, logic_.equal(p.id, allocation.id)));
        }
    }
    auto ok = logic_.both(raw_alive(p, state), logic_.both(same, logic_.equal(p.at, number(0))));
    require(state, logic_.either(logic_.equal(p.id, number(0)), ok), "lifetime", in.span,
            "release requires the live allocation base and its original size and alignment");
    raw_mark(active_, p.id, truth(false), state);
}
void Generator::raw_drop(uint32_t root, State& state) {
    for (size_t i = 0; i < bindings_.size(); ++i) {
        if (bindings_[i].location.root == root) {
            raw_mark(active_, op("-", number(0), number(i + 1)), truth(false), state);
        }
    }
    auto slot = state.values.find(root);
    if (slot != state.values.end()) {
        auto t = native_type(slot->second.type);
        if (t && c_.semantics.types[t].kind == sem::TypeKind::ManualStorage && slot->second.term) {
            auto pointer = slot->second;
            pointer.type = native(
                c_.semantics.types.pointer(c_.semantics.types.manual_storage(t).element, true));
            auto id = unpack_pointer(pointer).id;
            auto moved = state.consumed.find(root);
            auto active =
                logic_.app("select", logic::Context::boolean, {state.values.at(active_).term, id});
            raw_mark(active_, id,
                     moved == state.consumed.end() ? truth(false)
                                                   : logic_.both(moved->second, active),
                     state);
        }
    }
}
// Recheck the public value domain, including nested record and enum fields,
// with private origins excluded just as they are at function entry.
void Generator::raw_public(const Value& value, TermId guard, State& state, SourceSpan span) {
    TraversalDepth depth(value_depth_);
    for (const auto& child : value.components) {
        raw_public(child, guard, state, span);
    }
    if (!value.term || !native_type(value.type) || value.type == void_type) {
        return;
    }
    auto type = native_type(value.type);
    if (c_.semantics.types[type].kind == sem::TypeKind::ManualStorage) {
        unsupported(span, "a local manual storage slot cannot escape");
    }
    if (c_.semantics.types.integer(type) || value.type == bool_type) {
        return;
    }
    auto saved = entered_;
    entered_ = false;
    auto safe = valid(value);
    entered_ = saved;
    require(state, logic_.implies(guard, safe), "provenance", span,
            "private storage cannot escape through a result or mutable argument");
}
void Generator::raw_return(const Value& result, State& state, SourceSpan span) {
    for (auto& allocation : allocations_) {
        if (!allocation.manual) {
            auto live = logic_.app("select", logic::Context::boolean,
                                   {state.values.at(active_).term, allocation.id});
            require(state, logic_.negate(live), "lifetime", allocation.span,
                    "each successful raw allocation must be released on every return path");
        }
    }
    if (bindings_.empty() && allocations_.empty()) {
        return;
    }
    raw_public(result, truth(true), state, span);
    const auto& parameters = c_.semantics.functions[function().executable.value].parameters;
    for (size_t i = 0; i < parameters.size(); ++i) {
        if (parameters[i].convention == cfg::Convention::Inout && state.values.contains(i + 1)) {
            raw_public(state.values.at(i + 1), truth(true), state, span);
        }
    }
}
} // namespace yugo::proof
