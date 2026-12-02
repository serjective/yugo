#include "collect/column_view.h"
#include "engine.h"
#include "yugo/cfg/layout.h"

namespace yugo::proof {
namespace {
constexpr uint64_t vector_byte_limit = (uint64_t{1} << 62) - 1;
}

sem::TypeId Generator::local_vector_element(sem::TypeId type) const {
    const auto& types = c_.semantics.types;
    if (!type || types[type].kind != sem::TypeKind::Record) {
        return {};
    }
    const auto& record = types[type];
    if (record.definition && types[record.definition].name == "core.LocalColumns" &&
        record.arguments.size() == 1) {
        return record.arguments.front().type;
    }
    if (record.definition && types[record.definition].name == "core.LocalVector" &&
        record.arguments.size() == 1) {
        return record.arguments.front().type;
    }
    return {};
}

Value Generator::LocalVector::pack() const {
    Value result;
    result.type = void_type;
    result.components = {data};
    for (auto term : {count, capacity, end, chunk}) {
        result.components.push_back({math_type, term, {}, {}, {}, {}});
    }
    return result;
}
Generator::LocalVector Generator::LocalVector::unpack(const Value& value) {
    const auto& parts = value.components;
    return {parts.at(0), parts.at(1).term, parts.at(2).term, parts.at(3).term, parts.at(4).term};
}
TermId Generator::region_le(TermId a, TermId b) {
    if (a == b) {
        return truth(true);
    }
    auto first = region_constant(a), second = region_constant(b);
    return first && second ? truth(*first <= *second) : compare("<=", a, b);
}
TermId Generator::region_equal(TermId a, TermId b) {
    if (a == b) {
        return truth(true);
    }
    auto first = region_constant(a), second = region_constant(b);
    return first && second ? truth(*first == *second) : logic_.equal(a, b);
}
TermId Generator::vector_bytes(TermId count, uint64_t stride) {
    if (stride == 0 || stride == 1) {
        return stride == 0 ? number(0) : count;
    }
    auto known = region_constant(count);
    return known && *known <= UINT64_MAX / stride ? number(*known * stride)
                                                  : op("*", count, number(stride));
}
TypeLayout Generator::local_vector_layout(sem::TypeId element, SourceSpan span) {
    auto& types = c_.semantics.types;
    cfg::LayoutQuery<sem::Types, sem::TypeId> layouts(types, c_.module.target.layout);
    if (auto layout = layouts.layout(element);
        layout && !types.scoped(element) && !stored_views(element) && !observable_drop(element)) {
        (void)sort(native(element));
        return *layout;
    }
    unsupported(span,
                "LocalVector needs concrete elements without views or observable destruction");
}

std::pair<TermId, TermId> Generator::local_column_bytes(sem::TypeId row, TermId capacity,
                                                        SourceSpan span) {
    auto& types = c_.semantics.types;
    cfg::LayoutQuery<sem::Types, sem::TypeId> layouts(types, c_.module.target.layout);
    const auto alignment = std::max(64u, local_vector_layout(row, span).alignment);
    auto bytes = number(0);
    auto valid = compare("<=", number(0), capacity);
    for (const auto& field : types.record(row).fields) {
        auto layout = layouts.layout(field.type);
        if (!layout) {
            unsupported(span, "LocalColumns requires a concrete field layout");
        }
        auto column = vector_bytes(capacity, layout->size);
        auto rounded = region_add(column, number(alignment - 1));
        auto total = region_add(bytes, rounded);
        valid = logic_.both(valid, region_le(total, number(INT64_MAX)));
        auto known = region_constant(total);
        bytes = known ? number(*known / alignment * alignment)
                      : op("*", op("div", total, number(alignment)), number(alignment));
    }
    return {region_max(number(alignment), bytes), valid};
}

TermId Generator::reserve_local_columns(uint32_t owner, LocalVector& vector, sem::TypeId row,
                                        TermId minimum, TermId guard, State& state, SourceSpan span,
                                        bool initial) {
    auto fits = initial ? truth(false) : region_le(minimum, vector.capacity);
    if (fits == truth(true) || guard == truth(false)) {
        return fits;
    }
    auto doubled = vector_bytes(vector.capacity, 2);
    auto capacity = region_max(minimum, doubled);
    auto [bytes, valid] = local_column_bytes(row, capacity, span);
    valid = logic_.both(valid, region_le(doubled, number(INT64_MAX)));
    auto attempt = logic_.both(guard, logic_.both(logic_.negate(fits), valid));
    auto current = RegionChunk::unpack(state.values.at(owner));
    require(state, logic_.implies(attempt, logic_.negate(current.frozen)), "region", span,
            "LocalColumns cannot grow while its parent region is frozen");
    const auto alignment = std::max(64u, local_vector_layout(row, span).alignment);
    auto [after, allocated] = advance_region(current, bytes, alignment, attempt);
    write(state, {{owner, {}, truth(true)}}, after.pack(), span);
    vector.capacity = logic_.choose(allocated, capacity, vector.capacity);
    vector.end = logic_.choose(allocated, after.cursor, vector.end);
    vector.chunk = logic_.choose(allocated, after.identity, vector.chunk);
    return logic_.either(fits, allocated);
}

TermId Generator::reserve_local_vector(uint32_t owner, LocalVector& vector, TermId minimum,
                                       TypeLayout element, TermId guard, State& state,
                                       SourceSpan span, bool single_append) {
    auto fits = region_le(minimum, vector.capacity);
    if (fits == truth(true) || guard == truth(false)) {
        return fits;
    }
    auto doubled = vector_bytes(vector.capacity, 2);
    if (!element.size) {
        doubled = logic_.choose(region_le(vector.capacity, number(INT64_MAX / 2)), doubled,
                                number(INT64_MAX));
    }
    // Nonempty buffers already fit the byte limit. A single append needs at
    // most capacity + 1 elements, so max(4, 2 * capacity) covers the request.
    auto grown = region_max(number(4), single_append ? doubled : region_max(minimum, doubled));
    auto valid =
        element.size ? region_le(grown, number(vector_byte_limit / element.size)) : truth(true);
    auto needs_growth = logic_.both(logic_.negate(fits), valid);
    auto attempt = logic_.both(guard, needs_growth);
    if (attempt == truth(false)) {
        return fits;
    }
    auto current = RegionChunk::unpack(state.values.at(owner));
    if (current.frozen != truth(false)) {
        require(state, logic_.implies(attempt, logic_.negate(current.frozen)), "region", span,
                "LocalVector cannot grow while its parent region is frozen");
    }
    if (element.size && !current.next_capacity &&
        region_equal(current.cursor, current.capacity) == truth(true)) {
        return fits;
    }

    // A vector can extend in place only at the cursor of its own chunk. Another
    // allocation can move the cursor, even when the next chunk uses the same offset.
    auto capacity = region_constant(vector.capacity), requested = region_constant(grown);
    auto extra =
        capacity && requested ? number(*requested - *capacity) : op("-", grown, vector.capacity);
    auto end = region_add(current.cursor, vector_bytes(extra, element.size));
    auto at_cursor = logic_.both(
        logic_.both(logic_.negate(region_equal(vector.capacity, number(0))),
                    region_equal(vector.chunk, current.identity)),
        logic_.both(region_equal(vector.end, current.cursor), region_le(end, current.capacity)));
    auto extends = logic_.both(attempt, at_cursor);
    const bool record = carries_vector_growth_ && options_.lean.certify &&
                        options_.proof.backend == Backend::Hol4 && !bits();
    std::array<TermId, 2> relocation;
    auto [after, relocates] = advance_region(
        current, vector_bytes(grown, element.size), element.alignment,
        logic_.both(attempt, logic_.negate(at_cursor)), record ? &relocation : nullptr);
    if (record) {
        allocation_cases_.push_back({fits, extends, relocation[0], relocation[1]});
    }
    after.cursor = logic_.choose(extends, end, after.cursor);
    // Only relocation can move the region to a new chunk. Failed growth keeps
    // both the region fields and the vector layout at their incoming values.
    write(state, {{owner, {}, truth(true)}}, after.pack(), span);
    auto grew = logic_.either(extends, relocates);
    vector.capacity = logic_.choose(grew, grown, vector.capacity);
    vector.end = logic_.choose(grew, after.cursor, vector.end);
    vector.chunk = logic_.choose(grew, after.identity, vector.chunk);
    return logic_.either(fits, grew);
}

void Generator::replace_local_vector_data(uint32_t owner, LocalVector& vector, Value elements,
                                          TermId guard, State& state) {
    // A structural mutation ends the previous element borrows. Keep their symbolic
    // storage for old snapshots and for paths where the mutation failed.
    for (const auto& target : vector.data.targets) {
        auto& present = state.region_presence.at(target.root);
        present = logic_.both(present, logic_.negate(logic_.both(guard, target.guard)));
    }
    auto root = region_root(std::move(elements), guard, state);
    region_payloads_.emplace(root, owner);
    vector.data.targets = {{root, {}, truth(true)}};
}

Generator::LocalVector Generator::observe_local_vector(const Value& handle, State& state,
                                                       SourceSpan span) {
    if (!handle.term) {
        unsupported(span, "LocalVector must be created in this verified body");
    }
    auto element = native(local_vector_element(native_type(handle.type)));
    auto connected = truth(false);
    std::optional<Value> result;
    for (auto root : local_vectors_) {
        auto present = state.region_presence.find(root);
        if (present == state.region_presence.end()) {
            continue;
        }
        auto selected = region_selected(handle.term, root);
        if (selected == truth(false)) {
            continue;
        }
        const auto& storage = state.values.at(root);
        if (element_type(LocalVector::unpack(storage).data.type) != element) {
            continue;
        }
        auto guard = region_guard(state, present->second, selected);
        result = result ? merge_value(guard, storage, *result) : storage;
        connected = logic_.either(connected, guard);
    }
    if (!result) {
        unsupported(span, "LocalVector must be created in this verified body");
    }
    require(state, connected, "region", span, "LocalVector must refer to live region storage");
    return LocalVector::unpack(*result);
}

void Generator::select_loop_local_vectors(const std::set<TermId>& observed,
                                          const std::set<TermId>& capacities, LoopRegions& summary,
                                          const State& state) {
    if (observed.empty()) {
        return;
    }
    for (auto root : local_vectors_) {
        auto live = state.region_presence.find(root);
        if (live == state.region_presence.end()) {
            continue;
        }
        auto selected = truth(false);
        for (auto token : observed) {
            selected = logic_.either(selected, region_selected(token, root));
        }
        auto varying = region_guard(state, live->second, selected);
        if (varying == truth(false)) {
            continue;
        }
        summary.varying_vectors.emplace(root, varying);
        auto owner = region_payloads_.at(root);
        if (regions_.at(owner).kind == RegionKind::Growable) {
            auto grows = truth(false);
            for (auto token : capacities) {
                grows = logic_.either(grows, region_selected(token, root));
            }
            grows = region_guard(state, live->second, grows);
            if (grows != truth(false)) {
                summary.growing_vectors.emplace(root, grows);
                carries_vector_growth_ = true;
            }
        }
    }
}

std::array<TermId, 3> Generator::loop_vector_bounds(const LocalVector& entry,
                                                    const LocalVector& current,
                                                    const RegionChunk& parent, uint64_t stride) {
    auto capacity = logic_.both(
        region_le(entry.capacity, current.capacity),
        region_le(current.capacity, number(stride ? vector_byte_limit / stride : INT64_MAX)));
    auto in_chunk = logic_.implies(region_equal(current.chunk, parent.identity),
                                   region_le(current.end, parent.cursor));
    auto same =
        logic_.both(region_equal(entry.end, current.end), region_equal(entry.chunk, current.chunk));
    return {capacity, in_chunk,
            logic_.implies(region_equal(entry.capacity, current.capacity), same)};
}

void Generator::abstract_loop_local_vectors(LoopRegions& summary, State& state, SourceSpan span) {
    for (const auto& [root, varying] : summary.varying_vectors) {
        if (local_columns_.contains(root)) {
            unsupported(span,
                        "loop-carried LocalColumns mutation requires a column-region loop model");
        }
        auto& storage = state.values.at(root);
        auto entry = LocalVector::unpack(storage);
        auto vector = entry;
        vector.count = fresh(math_type, "loop_vector_count");
        auto owner = region_payloads_.at(root);
        if (auto growth = summary.growing_vectors.find(root);
            growth != summary.growing_vectors.end()) {
            auto parent = RegionChunk::unpack(state.values.at(owner));
            auto stride = local_vector_layout(
                              c_.semantics.types.array(native_type(vector.data.type)).element, span)
                              .size;
            auto capacity = fresh(math_type, "loop_vector_capacity");
            // Only a capacity increase can move the buffer or change its end.
            auto reallocated =
                logic_.both(growth->second, logic_.negate(region_equal(capacity, entry.capacity)));
            // A buffer in an older chunk can never be extended in place. Its identity
            // is distinct from the current chunk and from every later allocation.
            auto historical = op("-", number(0), number(++next_chunk_));
            auto chunk = logic_.choose(fresh(bool_type, "loop_vector_current_chunk"),
                                       parent.identity, historical);
            vector.capacity = logic_.choose(growth->second, capacity, entry.capacity);
            vector.end = logic_.choose(reallocated, fresh(math_type, "loop_vector_end"), entry.end);
            vector.chunk = logic_.choose(reallocated, chunk, entry.chunk);
            for (auto bound : loop_vector_bounds(entry, vector, parent, stride)) {
                state.path = logic_.both(state.path, logic_.implies(growth->second, bound));
            }
        }
        auto bounds = logic_.both(region_le(number(0), vector.count),
                                  region_le(vector.count, vector.capacity));
        state.path = logic_.both(state.path, logic_.implies(varying, bounds));

        // A summarized buffer has no incoming element borrows. A saved logical
        // snapshot is still a value, while a saved runtime view needs its old buffer.
        for (const auto& target : vector.data.targets) {
            auto replaced = logic_.both(varying, target.guard);
            auto [it, inserted] = summary.replaced_vector_buffers.emplace(target.root, replaced);
            if (!inserted) {
                it->second = logic_.either(it->second, replaced);
            }
        }
        auto array = vector.data.type;
        replace_local_vector_data(owner, vector,
                                  {array, fresh(array, "loop_vector_elements"), {}, {}, {}, {}},
                                  varying, state);
        storage = merge_value(varying, vector.pack(), storage);
    }
}

void Generator::loop_local_vector_step(uint32_t root, const Value& before, const Value& after,
                                       const LoopRegions& summary, State& state, SourceSpan span) {
    auto varying = summary.varying_vectors.at(root);
    auto entry = LocalVector::unpack(before);
    auto current = LocalVector::unpack(after);
    auto bounds = logic_.both(region_le(number(0), current.count),
                              region_le(current.count, current.capacity));
    auto same_buffer = logic_.both(region_equal(entry.capacity, current.capacity),
                                   region_equal(entry.end, current.end));
    same_buffer = logic_.both(same_buffer, region_equal(entry.chunk, current.chunk));
    if (auto growth = summary.growing_vectors.find(root); growth != summary.growing_vectors.end()) {
        auto owner = region_payloads_.at(root);
        auto parent = RegionChunk::unpack(state.values.at(owner));
        auto stride = local_vector_layout(
                          c_.semantics.types.array(native_type(current.data.type)).element, span)
                          .size;
        for (auto bound : loop_vector_bounds(entry, current, parent, stride)) {
            require(state, logic_.implies(growth->second, bound), "region-loop", span,
                    "a loop-carried LocalVector must preserve its capacity and buffer bounds");
        }
        same_buffer = logic_.implies(logic_.negate(growth->second), same_buffer);
    }
    auto connected = truth(false);
    for (const auto& target : current.data.targets) {
        auto present = state.region_presence.find(target.root);
        if (present != state.region_presence.end()) {
            connected = logic_.either(connected, logic_.both(target.guard, present->second));
        }
    }
    auto same_targets = [&](const std::vector<Target>& from, const std::vector<Target>& to) {
        auto equal = truth(true);
        for (const auto& target : from) {
            auto matches = truth(false);
            for (const auto& other : to) {
                if (target.root == other.root && target.path == other.path) {
                    matches = logic_.either(matches, other.guard);
                }
            }
            equal = logic_.both(equal, logic_.implies(target.guard, matches));
        }
        return equal;
    };
    auto unchanged =
        logic_.both(region_equal(entry.count, current.count),
                    logic_.both(same_targets(entry.data.targets, current.data.targets),
                                same_targets(current.data.targets, entry.data.targets)));
    auto live = summary.incoming.region_presence.at(root);
    auto preserved =
        logic_.both(same_buffer, logic_.choose(varying, logic_.both(connected, bounds), unchanged));
    require(state, logic_.implies(live, preserved), "region-loop", span,
            "a loop-carried LocalVector must preserve its live elements and storage");
}

Value Generator::open_local_vector(TypeId result, sem::TypeId element, const Value& receiver,
                                   RegionKind kind, TermId capacity, bool fallible, State& state,
                                   SourceSpan span, bool columns) {
    auto layout = local_vector_layout(element, span);
    auto array = native(c_.semantics.types.array(element, 0));
    auto zero = number(0);
    auto connected = truth(false), created = truth(false);
    auto token = zero;
    std::vector<std::pair<uint32_t, TermId>> receivers;
    for (const auto& [owner, region] : regions_) {
        auto present = state.region_presence.find(owner);
        if (region.kind != kind || present == state.region_presence.end()) {
            continue;
        }
        auto selected = region_selected(receiver.term, owner);
        if (selected == truth(false)) {
            continue;
        }
        auto guard = region_guard(state, present->second, selected);
        connected = logic_.either(connected, guard);
        if (guard != truth(false)) {
            receivers.emplace_back(owner, guard);
        }
    }
    require(state, connected, "region", span, "LocalVector needs a live parent region");
    for (auto [owner, guard] : receivers) {
        if (guard == connected) {
            guard = truth(true);
        }
        auto current = RegionChunk::unpack(state.values.at(owner));
        if (current.frozen != truth(false)) {
            require(state, logic_.implies(guard, logic_.negate(current.frozen)), "region", span,
                    "LocalVector header cannot be allocated while its parent region is frozen");
        }
        // LocalVectorStorage<T> is four eight-byte words on the core layout.
        uint64_t header = 32;
        if (columns) {
            header = 8 * (c_.semantics.types.record(element).fields.size() + 3);
            guard = logic_.both(guard, compare("<=", zero, capacity));
        }
        auto [chunk, reserved] = advance_region(current, number(header), 8, guard);
        write(state, {{owner, {}, truth(true)}}, chunk.pack(), span);
        forget_region_backing(owner, reserved, state, span);
        LocalVector vector{{array, {}, {}, {}, {}, {}}, zero, zero, zero, zero};
        auto fits = columns ? reserve_local_columns(owner, vector, element, capacity, reserved,
                                                    state, span, true)
                            : reserve_local_vector(owner, vector, region_max(capacity, zero),
                                                   layout, reserved, state, span);
        auto success = logic_.both(reserved, fits);
        replace_local_vector_data(
            owner, vector, {array, fresh(array, "local_elements"), {}, {}, {}, {}}, success, state);
        auto root = region_root(vector.pack(), success, state);
        local_vectors_.insert(root);
        if (columns) {
            local_columns_.emplace(root, element);
        }
        region_payloads_.emplace(root, owner);
        created = logic_.either(created, success);
        token = logic_.choose(guard, number(root), token);
    }
    if (!fallible) {
        require(state, created, "allocation", span, "LocalVector must have room for its storage");
        return {result, token, {}, {}, {}, {}};
    }
    auto& types = c_.semantics.types;
    const auto variants = types.enumeration(native_type(result)).variants;
    auto vector_type = native(types.record(variants.at(1).payload).fields.at(0).type);
    auto some = construct(result, {{vector_type, token, {}, {}, {}, {}}}, 1, &state, span);
    return merge_value(created, some, construct(result, {}, 0, &state, span));
}

std::optional<Value> Generator::local_vector_call(const sem::Function& target,
                                                  const cfg::Instruction& in, State& state,
                                                  const cfg::Function<sem::TypeId>& body) {
    const auto& name = target.qualified_name;
    auto kind = region_kind(target.owner);
    const bool columns = name.starts_with("core.LocalColumns.") ||
                         (kind && (name.ends_with(".columns") || name.ends_with(".try_columns")));
    const bool try_open = kind && name.ends_with(columns ? ".try_columns" : ".try_vector");
    const bool open = try_open || (kind && name.ends_with(columns ? ".columns" : ".vector"));
    if (!open && !name.starts_with("core.LocalVector.") && !columns) {
        return std::nullopt;
    }
    enum class Operation {
        Count,
        Empty,
        At,
        Span,
        Pop,
        Append,
        TryAppend,
        AppendAll,
        TryAppendAll,
        Capacity,
        Reserve,
        TryReserve,
        Truncate,
        Clear
    };
    using enum Operation;
    static const std::map<std::string_view, Operation> operations{
        {"core.LocalVector.count", Count},
        {"core.LocalVector.is_empty", Empty},
        {"core.LocalVector.at", At},
        {"core.LocalVector.at_mut", At},
        {"core.LocalVector.span", Span},
        {"core.LocalVector.pop", Pop},
        {"core.LocalVector.append", Append},
        {"core.LocalVector.try_append", TryAppend},
        {"core.LocalVector.append_all", AppendAll},
        {"core.LocalVector.try_append_all", TryAppendAll},
        {"core.LocalColumns.count", Count},
        {"core.LocalColumns.capacity", Capacity},
        {"core.LocalColumns.is_empty", Empty},
        {"core.LocalColumns.pop", Pop},
        {"core.LocalColumns.append", Append},
        {"core.LocalColumns.try_append", TryAppend},
        {"core.LocalColumns.reserve", Reserve},
        {"core.LocalColumns.try_reserve", TryReserve},
        {"core.LocalColumns.truncate", Truncate},
        {"core.LocalColumns.clear", Clear}};
    auto operation = operations.find(name);
    if (!open && operation == operations.end()) {
        return std::nullopt;
    }
    check_region_context(in.span);
    auto result_type = in.result ? native(body.locals.at(in.result.value).type) : void_type;
    auto& types = c_.semantics.types;
    const auto operand = [&](size_t index) { return state.values.at(in.operands.at(index).value); };
    auto reference = operand(0);
    if (reference.targets.empty()) {
        unsupported(in.span, "LocalVector needs known storage provenance");
    }
    auto receiver = read(state, reference.targets, in.span);
    if (!receiver.term) {
        unsupported(in.span, "LocalVector needs a modeled region or vector handle");
    }
    if (open) {
        auto type = native_type(result_type);
        if (try_open) {
            const auto variants = types.enumeration(type).variants;
            type = types.record(variants.at(1).payload).fields.at(0).type;
        }
        return open_local_vector(result_type, local_vector_element(type), receiver, *kind,
                                 integer_term(operand(1)), try_open, state, in.span, columns);
    }
    auto element = local_vector_element(native_type(receiver.type));
    auto layout = local_vector_layout(element, in.span);
    auto zero = number(0), one = number(1);
    auto connected = truth(false);
    std::optional<Value> result;
    const auto variant = [&](uint32_t tag, std::vector<Value> values = {}) {
        return construct(result_type, values, tag, &state, in.span);
    };
    auto element_type = native(element);
    for (auto root : local_vectors_) {
        auto present = state.region_presence.find(root);
        if (present == state.region_presence.end()) {
            continue;
        }
        auto selected = region_selected(receiver.term, root);
        if (selected == truth(false)) {
            continue;
        }
        auto vector = LocalVector::unpack(state.values.at(root));
        if (this->element_type(vector.data.type) != element_type ||
            local_columns_.contains(root) != columns) {
            continue;
        }
        auto guard = region_guard(state, present->second, selected);
        connected = logic_.either(connected, guard);
        auto owner = region_payloads_.at(root);
        Value value;
        value.type = result_type;
        auto empty = region_equal(vector.count, zero);
        switch (operation->second) {
        case Capacity:
            value.term = vector.capacity;
            break;
        case TryReserve:
        case Reserve: {
            auto before = vector.capacity;
            auto success = reserve_local_columns(owner, vector, element, integer_term(operand(1)),
                                                 guard, state, in.span);
            if (operation->second == Reserve) {
                require(state, logic_.implies(guard, success), "allocation", in.span,
                        "LocalColumns reserve must have enough space");
            } else {
                value.term = success;
            }
            auto changed = logic_.both(guard, logic_.negate(region_equal(before, vector.capacity)));
            if (changed != truth(false)) {
                auto previous = vector.data;
                replace_local_vector_data(owner, vector, read(state, previous.targets, in.span),
                                          changed, state);
                vector.data = merge_value(changed, vector.data, previous);
                forget_region_backing(owner, changed, state, in.span);
            }
            state.values.at(root) = vector.pack();
            break;
        }
        case Clear:
        case Truncate: {
            auto keep = operation->second == Clear ? zero : integer_term(operand(1));
            require(state, logic_.implies(guard, compare("<=", zero, keep)), "bounds", in.span,
                    "LocalColumns truncate count must not be negative");
            auto changed = logic_.both(guard, compare("<", keep, vector.count));
            vector.count = logic_.choose(changed, keep, vector.count);
            state.values.at(root) = vector.pack();
            break;
        }
        case Count:
            value.term = vector.count;
            break;
        case Empty:
            value.term = empty;
            break;
        case At: {
            auto index = integer_term(operand(1));
            auto bounds =
                logic_.both(region_le(zero, index), logic_.negate(region_le(vector.count, index)));
            require(state, logic_.implies(guard, bounds), "bounds", in.span,
                    "LocalVector index must be within its count");
            for (auto target : vector.data.targets) {
                value.targets.push_back(indexed(std::move(target), index));
            }
            break;
        }
        case Span:
            value.targets = vector.data.targets;
            value.offset = zero;
            value.count = vector.count;
            break;
        case Pop: {
            auto count = region_constant(vector.count);
            auto last = count && *count ? number(*count - 1) : op("-", vector.count, one);
            auto data = read(state, vector.data.targets, in.span);
            auto term = logic_.app("select", sort(element_type), {data.term, last});
            value =
                merge_value(empty, variant(0), variant(1, {{element_type, term, {}, {}, {}, {}}}));
            auto changed = logic_.both(guard, logic_.negate(empty));
            if (changed != truth(false)) {
                vector.count = last;
                replace_local_vector_data(owner, vector, std::move(data), changed, state);
                write(state, {{root, {}, changed}}, vector.pack(), in.span);
            }
            break;
        }
        case Append:
        case TryAppend:
        case AppendAll:
        case TryAppendAll: {
            bool bulk = operation->second == AppendAll || operation->second == TryAppendAll;
            auto item = operand(1);
            if (bulk && (!item.count || !item.offset)) {
                unsupported(in.span, "LocalVector bulk append needs a modeled read span");
            }
            auto count = bulk ? item.count : one;
            auto minimum = region_add(vector.count, count);
            auto valid = region_le(minimum, number(INT64_MAX));
            auto resized =
                columns ? reserve_local_columns(owner, vector, element, minimum,
                                                logic_.both(guard, valid), state, in.span)
                        : reserve_local_vector(owner, vector, minimum, layout,
                                               logic_.both(guard, valid), state, in.span, !bulk);
            auto success = logic_.both(valid, resized);
            const bool trapping = operation->second == Append || operation->second == AppendAll;
            if (trapping) {
                require(state, logic_.implies(guard, success), "allocation", in.span,
                        "LocalVector append must have enough space");
            } else if (bulk) {
                value.term = success;
            } else {
                auto unit = construct(native(types.tuple({})), {});
                value = merge_value(success, variant(0, {unit}), variant(1, {item}));
            }
            auto changed = logic_.both(trapping ? guard : logic_.both(guard, success),
                                       logic_.negate(region_equal(count, zero)));
            if (changed != truth(false)) {
                auto data = read(state, vector.data.targets, in.span);
                if (bulk) {
                    check_region_targets(item.targets, state, in.span);
                    auto source = read(state, item.targets, in.span);
                    if (auto length = region_constant(count); length && *length <= 16) {
                        // A short concrete copy needs no quantified array axiom.
                        for (uint64_t i = 0; i < *length; ++i) {
                            auto from = region_add(item.offset, number(i));
                            auto to = region_add(vector.count, number(i));
                            auto value =
                                logic_.app("select", sort(element_type), {source.term, from});
                            data.term =
                                logic_.app("store", sort(data.type), {data.term, to, value});
                        }
                    } else {
                        data.term = copied_elements(element_type, data.term, vector.count,
                                                    source.term, item.offset, count);
                    }
                } else {
                    if (has_invariants(element)) {
                        require(state, logic_.implies(changed, invariants(item, in.span)),
                                "type-invariant", in.span,
                                "the appended item must satisfy its type invariant");
                    }
                    auto term = bits() ? coerce(item, sort(element_type)) : item.term;
                    data.term =
                        logic_.app("store", sort(data.type), {data.term, vector.count, term});
                }
                vector.count = logic_.choose(changed, minimum, vector.count);
                auto previous = vector.data;
                replace_local_vector_data(owner, vector, std::move(data), changed, state);
                vector.data = merge_value(changed, vector.data, previous);
                // Reservation already guards its layout updates. Only the logical
                // element write and its effect on backing bytes need this guard.
                state.values.at(root) = vector.pack();
                forget_region_backing(owner, changed, state, in.span);
            }
            break;
        }
        }
        result = result ? merge_value(guard, value, *result) : std::move(value);
    }
    if (!result) {
        unsupported(in.span, "LocalVector must be created in this verified body");
    }
    require(state, connected, "region", in.span, "LocalVector must refer to live region storage");
    return result;
}
} // namespace yugo::proof
