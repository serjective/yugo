#include "engine.h"
#include "yugo/cfg/layout.h"
#include <algorithm>
#include <charconv>

namespace yugo::proof {
namespace {
constexpr uint64_t region_state_bytes = 64;
constexpr uint64_t region_chunk_header = 32;
constexpr uint64_t region_chunk_alignment = 16;
constexpr uint64_t region_maximum_step = 1048576;
constexpr uint64_t region_growth_size_limit = uint64_t{1} << 62;

} // namespace

std::optional<uint64_t> Generator::region_constant(TermId value) const {
    const auto& term = logic_.terms.at(value.value);
    if (term.atom && term.sort == logic::Context::integer) {
        const auto& digits = term.operation;
        uint64_t number = 0;
        auto parsed = std::from_chars(digits.data(), digits.data() + digits.size(), number);
        if (parsed.ec == std::errc{} && parsed.ptr == digits.data() + digits.size()) {
            return number;
        }
    }
    return std::nullopt;
}

bool Generator::region_local(sem::TypeId type) const {
    const auto& types = c_.semantics.types;
    return type && types[type].kind == sem::TypeKind::Reference && types.pointer(type).owning;
}
std::optional<Generator::RegionKind> Generator::region_kind(sem::TypeId type) const {
    const auto& types = c_.semantics.types;
    if (!type || types[type].kind != sem::TypeKind::Record) {
        return std::nullopt;
    }
    const auto& name = types[type].name;
    if (name == "core.FixedRegion") {
        return RegionKind::Fixed;
    }
    if (name == "core.Region") {
        return RegionKind::Growable;
    }
    if (name == "core.SubRegion") {
        return RegionKind::Sub;
    }
    return std::nullopt;
}
uint32_t Generator::region_root(Value value, TermId presence, State& state) {
    if (next_root_ >= options_.limits.terms) {
        throw std::length_error("region storage budget exceeded");
    }
    auto root = ++next_root_;
    state.values.emplace(root, std::move(value));
    state.region_presence.emplace(root, presence);
    return root;
}
TermId Generator::region_selected(TermId token, uint32_t root) {
    if (auto known = region_constant(token)) {
        return truth(*known == root);
    }
    return logic_.equal(token, number(root));
}
TermId Generator::region_guard(const State& state, TermId present, TermId selected) {
    auto live = logic_.both(present, selected);
    if (live == truth(true) || live == truth(false)) {
        return live;
    }
    std::vector<TermId> pending{state.path};
    for (unsigned budget = 128; budget && !pending.empty(); --budget) {
        auto fact = pending.back();
        pending.pop_back();
        if (fact == live) {
            return truth(true);
        }
        const auto& node = logic_.terms[fact.value];
        if (node.operation == "and") {
            pending.insert(pending.end(), node.arguments.begin(), node.arguments.end());
        }
    }
    return live;
}
TermId Generator::region_max(TermId first, TermId second) {
    auto a = region_constant(first);
    auto b = region_constant(second);
    if (a && b) {
        return number(std::max(*a, *b));
    }
    return logic_.choose(compare("<", first, second), second, first);
}
TermId Generator::region_add(TermId a, TermId b) {
    auto first = region_constant(a);
    auto second = region_constant(b);
    if (first && second && *second <= UINT64_MAX - *first) {
        return number(*first + *second);
    }
    return op("+", a, b);
}
std::pair<TermId, TermId> Generator::region_fit(const RegionChunk& chunk, TermId size,
                                                uint32_t alignment) {
    auto aligned = region_constant(chunk.alignment);
    if (aligned && alignment > *aligned) {
        return {number(0), truth(false)};
    }
    auto offset = region_constant(chunk.cursor);
    auto capacity = region_constant(chunk.capacity);
    auto bytes = region_constant(size);
    auto can_align = aligned ? truth(true) : compare("<=", number(alignment), chunk.alignment);
    TermId start;
    if (offset) {
        auto rounded = (*offset + alignment - 1) / alignment * alignment;
        if (capacity && bytes) {
            if (rounded <= *capacity && *bytes <= *capacity - rounded) {
                return {number(rounded + *bytes), can_align};
            }
            return {number(0), truth(false)};
        }
        start = number(rounded);
    } else if (alignment == 1) {
        start = chunk.cursor;
    } else {
        auto align = number(alignment);
        auto padded = region_add(chunk.cursor, number(alignment - 1));
        start = op("*", op("div", padded, align), align);
    }
    auto end = region_add(start, size);
    return {end, logic_.both(can_align, compare("<=", end, chunk.capacity))};
}
Value Generator::RegionChunk::pack() const {
    Value result;
    result.type = void_type;
    for (auto part : {cursor, capacity, alignment, next_capacity}) {
        result.components.push_back({math_type, part, {}, {}, {}, {}});
    }
    for (auto flag : {enabled, frozen}) {
        result.components.push_back({bool_type, flag, {}, {}, {}, {}});
    }
    result.components.push_back({math_type, identity, {}, {}, {}, {}});
    return result;
}
Generator::RegionChunk Generator::RegionChunk::unpack(const Value& chunk) {
    return {chunk.components.at(0).term, chunk.components.at(1).term, chunk.components.at(2).term,
            chunk.components.at(3).term, chunk.components.at(4).term, chunk.components.at(5).term,
            chunk.components.at(6).term};
}
std::pair<Generator::RegionChunk, TermId>
Generator::advance_region(RegionChunk chunk, TermId size, uint32_t requested_alignment,
                          TermId guard, std::array<TermId, 2>* outcomes) {
    if (outcomes) {
        outcomes->fill(truth(false));
    }
    auto active = guard ? logic_.both(guard, chunk.enabled) : chunk.enabled;
    if (active == truth(false)) {
        return {chunk, truth(false)};
    }
    auto [end, fits] = region_fit(chunk, size, requested_alignment);
    auto fast = logic_.both(active, fits);
    if (outcomes) {
        (*outcomes)[0] = fast;
    }
    auto within_chunk = chunk;
    within_chunk.cursor = logic_.choose(fast, end, chunk.cursor);
    auto bytes = region_constant(size);
    if (!chunk.next_capacity || fast == truth(true) ||
        (bytes && *bytes > region_growth_size_limit)) {
        return {within_chunk, fast};
    }

    auto capacity = region_max(size, chunk.next_capacity);
    auto alignment = std::max<uint64_t>(region_chunk_alignment, requested_alignment);
    auto ceiling = INT64_MAX - std::max(region_chunk_header, alignment);
    auto known = region_constant(capacity);
    auto admissible = known ? truth(*known <= ceiling) : compare("<=", capacity, number(ceiling));
    if (!bytes) {
        admissible = logic_.both(admissible, compare("<=", size, number(region_growth_size_limit)));
    }
    if (admissible == truth(false)) {
        return {within_chunk, fast};
    }
    auto grew = logic_.both(logic_.both(active, logic_.negate(fits)),
                            logic_.both(admissible, fresh(bool_type, "region_grow")));
    if (outcomes) {
        (*outcomes)[1] = grew;
    }
    auto next = chunk.next_capacity;
    auto grown = RegionChunk{size,          capacity,     number(alignment),    next,
                             chunk.enabled, chunk.frozen, number(++next_chunk_)};
    auto after = RegionChunk::unpack(merge_value(grew, grown.pack(), within_chunk.pack()));
    auto step = region_constant(next);
    if (!step || *step < region_maximum_step) {
        auto doubles =
            step ? grew : logic_.both(grew, compare("<", next, number(region_maximum_step)));
        auto doubled = step ? number(*step * 2) : op("*", next, number(2));
        after.next_capacity = logic_.choose(doubles, doubled, next);
    }
    return {after, logic_.either(fast, grew)};
}
Value Generator::open_growable_region(TypeId result, bool fallible, const Value& capacity,
                                      State& state, SourceSpan span) {
    auto requested = integer_term(capacity);
    auto first = region_max(requested, number(region_state_bytes));
    auto limit = number(INT64_MAX / 2);
    auto known = region_constant(first);
    auto admissible = known ? truth(*known <= INT64_MAX / 2) : compare("<=", first, limit);
    auto success = admissible == truth(false)
                       ? admissible
                       : logic_.both(admissible, fresh(bool_type, "region_open"));
    auto next = known && *known <= INT64_MAX / 2 ? number(*known * 2) : op("*", first, number(2));
    RegionChunk chunk{number(0),    first,    number(region_chunk_alignment), next, truth(true),
                      truth(false), number(0)};
    auto root = region_root(chunk.pack(), success, state);
    regions_.emplace(root, Region{RegionKind::Growable, first, 0, 0, {}});
    if (!fallible) {
        require(state, success, "region", span, "the allocator must supply the first region chunk");
        return {result, number(root), {}, {}, {}, {}};
    }
    auto& types = c_.semantics.types;
    const auto variants = types.enumeration(native_type(result)).variants;
    auto payload = native(types.record(variants.at(1).payload).fields.at(0).type);
    auto some = construct(result, {{payload, number(root), {}, {}, {}, {}}}, 1, &state, span);
    auto none = construct(result, {}, 0, &state, span);
    return merge_value(success, some, none);
}
uint32_t Generator::open_sub_region(uint32_t parent, RegionChunk chunk, TermId guard, State& state,
                                    SourceSpan span) {
    // If reserving the scratch header grows the parent, closing restores its old
    // cursor, limit and alignment, which the frozen chunk retains. It keeps the new
    // growth request and holds the chunk until the parent resets or is released.
    auto [scratch, fits] = advance_region(chunk, number(region_state_bytes), 8);
    scratch.enabled = fits;
    scratch.frozen = truth(false);
    if (chunk.next_capacity) {
        chunk.next_capacity = logic_.choose(fits, scratch.next_capacity, chunk.next_capacity);
    }
    chunk.frozen = chunk.enabled;
    write(state, {{parent, {}, guard}}, chunk.pack(), span);
    forget_region_backing(parent, logic_.both(guard, chunk.enabled), state, span);
    auto child = region_root(scratch.pack(), guard, state);
    auto backing = regions_.at(parent).backing_root;
    regions_.emplace(child, Region{RegionKind::Sub, {}, parent, backing, {}});
    return child;
}
void Generator::thaw_region(uint32_t parent, TermId guard, State& state, SourceSpan span) {
    auto chunk = RegionChunk::unpack(state.values.at(parent));
    chunk.frozen = truth(false);
    write(state, {{parent, {}, guard}}, chunk.pack(), span);
    forget_region_backing(parent, logic_.both(guard, chunk.enabled), state, span);
}
void Generator::check_region_targets(const std::vector<Target>& targets, State& state,
                                     SourceSpan span) {
    if (region_payloads_.empty()) {
        return;
    }
    for (const auto& target : targets) {
        auto payload = region_payloads_.find(target.root);
        if (payload == region_payloads_.end()) {
            continue;
        }
        auto present = state.region_presence.find(target.root);
        auto live = present == state.region_presence.end() ? truth(false) : present->second;
        if (live != target.guard && live != truth(true)) {
            require(state, logic_.implies(target.guard, live), "region", span,
                    "view must refer to a live region payload");
        }
    }
}
std::vector<Target> Generator::referents(const Value& value, State& state, SourceSpan span) {
    if (!value.targets.empty()) {
        check_region_targets(value.targets, state, span);
        return value.targets;
    }
    auto type = native_type(value.type);
    if (!region_local(type) || !value.term) {
        unsupported(span, "dereferencing this value requires a storage provenance model");
    }
    auto payload_type = c_.semantics.types.pointer(type).element;
    std::vector<Target> targets;
    auto allocated = truth(false);
    for (const auto& [payload, _] : region_payloads_) {
        auto present = state.region_presence.find(payload);
        if (present == state.region_presence.end() ||
            native_type(state.values.at(payload).type) != payload_type) {
            continue;
        }
        auto selected = region_selected(value.term, payload);
        if (selected == truth(false)) {
            continue;
        }
        auto guard = logic_.both(selected, present->second);
        allocated = logic_.either(allocated, guard);
        targets.push_back({payload, {}, guard});
    }
    if (targets.empty()) {
        unsupported(span, "a Local must refer to a payload allocated in this verified body");
    }
    require(state, allocated, "region", span,
            "Local must refer to a successfully allocated payload");
    return targets;
}
void Generator::forget_region_backing(uint32_t region, TermId guard, State& state,
                                      SourceSpan span) {
    auto backing_root = regions_.at(region).backing_root;
    if (guard == truth(false) || !backing_root) {
        return;
    }
    // Typed accesses use the disjoint payload locations. Storage can also be observed
    // after the region ends. Any write can change its raw bytes, including the cursor.
    auto backing = regions_.at(backing_root).backing;
    auto type = get(state, backing.front(), span).type;
    for (auto& target : backing) {
        target.guard = logic_.both(guard, target.guard);
    }
    auto replacement = arbitrary(type, state, "region_backing");
    write(state, backing, replacement, span);
}
void Generator::reset_region(uint32_t root, TermId guard, State& state, SourceSpan span) {
    auto chunk = RegionChunk::unpack(state.values.at(root));
    chunk.cursor = number(0);
    chunk.capacity = regions_.at(root).first_capacity;
    chunk.alignment = number(region_chunk_alignment);
    chunk.identity = number(0);
    write(state, {{root, {}, guard}}, chunk.pack(), span);
    // Borrow checking enforces the exclusive reset. Forget the old payload addresses
    // on this path while retaining their storage for other incoming paths and old().
    forget_region_payloads(root, guard, state);
}
void Generator::forget_region_payloads(uint32_t root, TermId guard, State& state) {
    for (const auto& [payload, owner] : region_payloads_) {
        if (owner == root) {
            if (auto present = state.region_presence.find(payload);
                present != state.region_presence.end()) {
                present->second = logic_.both(present->second, logic_.negate(guard));
            }
        }
    }
}
void Generator::release_regions(const Value& value, sem::TypeId type, TermId guard, State& state,
                                SourceSpan span) {
    if (guard == truth(false) || !observable_drop(type) ||
        storage_model(value.type) != value.type) {
        return;
    }
    TraversalDepth depth(value_depth_);
    if (auto kind = region_kind(type)) {
        for (const auto& [root, region] : regions_) {
            auto present = state.region_presence.find(root);
            if (region.kind != kind || present == state.region_presence.end()) {
                continue;
            }
            auto released =
                logic_.both(logic_.both(guard, present->second), region_selected(value.term, root));
            if (released != truth(false)) {
                auto chunk = RegionChunk::unpack(state.values.at(root));
                if (chunk.frozen != truth(false)) {
                    require(state, logic_.implies(released, logic_.negate(chunk.frozen)), "region",
                            span, "a region can only be released after its sub-region closes");
                }
                present->second = logic_.both(present->second, logic_.negate(released));
                forget_region_payloads(root, released, state);
                if (region.parent) {
                    thaw_region(region.parent, released, state, span);
                }
            }
        }
        return;
    }
    auto& types = c_.semantics.types;
    auto kind = types[type].kind;
    if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
        const auto fields = types.record(type).fields;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            if (observable_drop(fields[i].type)) {
                release_regions(field(value, i, span), fields[i].type, guard, state, span);
            }
        }
    } else if (kind == sem::TypeKind::Enum) {
        const auto variants = types.enumeration(type).variants;
        for (uint32_t v = 0; v < variants.size(); ++v) {
            auto active = logic_.app("(_ is " + constructor(value.type, v) + ")",
                                     logic::Context::boolean, {value.term});
            auto selected = logic_.both(guard, active);
            if (selected == truth(false)) {
                continue;
            }
            const auto fields = types.record(variants[v].payload).fields;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                if (observable_drop(fields[i].type)) {
                    auto logical = native(fields[i].type);
                    auto term = logic_.app(selector(value.type, i, v), sort(logical), {value.term});
                    release_regions({logical, term, {}, {}, {}, {}}, fields[i].type, selected,
                                    state, span);
                }
            }
        }
    }
}

void Generator::check_region_context(SourceSpan span) {
    if (view_depth_) {
        unsupported(span, "region operations have no view summary model");
    }
    const auto target_layout = c_.module.target.layout;
    // Both core headers use eight-byte fields. Match the layout before deriving offsets.
    if (target_layout.data_pointer != PointerLayout{} ||
        target_layout.function_pointer != PointerLayout{} ||
        target_layout.integers.default_bits != 64 || target_layout.integer(64).alignment != 8) {
        unsupported(span, "region verification requires the 64-bit core layout");
    }
}

void Generator::havoc_loop_region_backing(State& state, SourceSpan span) {
    // The bytes of fixed storage are observable outside the arena abstraction.
    // An iteration may write them even when it returns all its scratch space.
    for (const auto& [root, region] : regions_) {
        auto present = state.region_presence.find(root);
        if (region.kind != RegionKind::Fixed || present == state.region_presence.end()) {
            continue;
        }
        auto chunk = RegionChunk::unpack(state.values.at(root));
        auto live = logic_.both(present->second, chunk.enabled);
        if (live == truth(false)) {
            continue;
        }
        for (auto target : region.backing) {
            if (!state.values.contains(target.root)) {
                continue;
            }
            target.guard = logic_.both(live, target.guard);
            auto replacement = arbitrary(get(state, target, span).type, state, "loop_backing");
            // Each actual write still checks the declared frame.
            write(state, {std::move(target)}, std::move(replacement), span, false);
        }
    }
}

TermId Generator::region_remaining(const Value& value, State& state, SourceSpan span) {
    auto kind = region_kind(native_type(value.type));
    if (!value.term || !kind || *kind == RegionKind::Sub) {
        unsupported(span, "remaining requires a region opened in this verified body");
    }
    auto connected = truth(false);
    auto bytes = number(0);
    for (const auto& [root, region] : regions_) {
        auto present = state.region_presence.find(root);
        if (region.kind != *kind || present == state.region_presence.end()) {
            continue;
        }
        auto selected = region_selected(value.term, root);
        if (selected == truth(false)) {
            continue;
        }
        auto guard = region_guard(state, present->second, selected);
        connected = logic_.either(connected, guard);
        auto chunk = RegionChunk::unpack(state.values.at(root));
        auto offset = region_constant(chunk.cursor), size = region_constant(chunk.capacity);
        auto free =
            offset && size ? number(*size - *offset) : op("-", chunk.capacity, chunk.cursor);
        bytes = logic_.choose(guard, logic_.choose(chunk.frozen, number(0), free), bytes);
    }
    require(state, connected, "region", span, "receiver must refer to an open region");
    return bytes;
}

std::array<TermId, 4> Generator::loop_chunk_bounds(const RegionChunk& entry,
                                                   const RegionChunk& current, RegionKind kind) {
    auto bounded = region_le(current.cursor, current.capacity);
    if (kind == RegionKind::Fixed) {
        return {bounded, region_le(entry.cursor, current.cursor), truth(true), truth(true)};
    }
    auto same_chunk = logic_.both(region_equal(current.capacity, entry.capacity),
                                  region_equal(current.alignment, entry.alignment));
    same_chunk = logic_.both(same_chunk, region_le(entry.cursor, current.cursor));
    auto shape = logic_.both(region_le(number(0), current.cursor),
                             region_le(number(region_state_bytes), current.capacity));
    shape = logic_.both(shape, region_le(current.capacity, number(INT64_MAX)));
    shape = logic_.both(shape, region_le(number(region_chunk_alignment), current.alignment));
    auto next =
        logic_.both(region_le(entry.next_capacity, current.next_capacity),
                    region_le(current.next_capacity,
                              region_max(entry.next_capacity, number(2 * region_maximum_step))));
    return {bounded, shape, next,
            logic_.implies(region_equal(current.identity, entry.identity), same_chunk)};
}

void Generator::abstract_loop_regions(const Loop& loop, LoopRegions& summary, State& state) {
    if (state.region_presence.empty() || loop.invariants.empty()) {
        return;
    }
    std::set<TermId> observed_regions, observed_vectors, observed_capacities;
    std::set<uint32_t> visited;
    auto pending = loop.invariants;
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        if (!visited.insert(id.value).second) {
            continue;
        }
        const auto& expression = p_.expressions.at(id.value);
        if (expression.kind == ExprKind::RegionRemaining || expression.kind == ExprKind::Count ||
            expression.kind == ExprKind::Snapshot || expression.kind == ExprKind::Capacity) {
            const auto& receiver = p_.expressions.at(expression.arguments.front().value);
            if (receiver.kind == ExprKind::Local) {
                if (auto value = state.values.find(receiver.index);
                    value != state.values.end() && value->second.term) {
                    auto type = native_type(value->second.type);
                    if (expression.kind == ExprKind::RegionRemaining && region_kind(type)) {
                        observed_regions.insert(value->second.term);
                    } else if (local_vector_element(type)) {
                        observed_vectors.insert(value->second.term);
                        if (expression.kind == ExprKind::Capacity) {
                            observed_capacities.insert(value->second.term);
                        }
                    }
                }
            }
        }
        pending.insert(pending.end(), expression.arguments.begin(), expression.arguments.end());
    }
    select_loop_local_vectors(observed_vectors, observed_capacities, summary, state);
    std::map<uint32_t, TermId> vector_owners;
    for (const auto& [vector, grows] : summary.growing_vectors) {
        auto [owner, inserted] = vector_owners.emplace(region_payloads_.at(vector), grows);
        if (!inserted) {
            owner->second = logic_.either(owner->second, grows);
        }
    }
    for (const auto& [root, region] : regions_) {
        auto present = state.region_presence.find(root);
        auto owner = vector_owners.find(root);
        if (region.kind == RegionKind::Sub || present == state.region_presence.end() ||
            (observed_regions.empty() && owner == vector_owners.end())) {
            continue;
        }
        auto selected = truth(false);
        for (auto token : observed_regions) {
            selected = logic_.either(selected, region_selected(token, root));
        }
        auto chunk = RegionChunk::unpack(state.values.at(root));
        auto active = logic_.both(chunk.enabled, logic_.negate(chunk.frozen));
        auto observed = region_guard(state, present->second, selected);
        if (owner != vector_owners.end()) {
            observed = logic_.either(observed, owner->second);
        }
        auto varying = logic_.both(observed, active);
        if (varying == truth(false)) {
            continue;
        }
        auto current = chunk;
        current.cursor = fresh(math_type, "loop_cursor");
        if (region.kind == RegionKind::Growable) {
            // A later chunk has a fresh identity. Use a negative representative,
            // distinct from entry-time buffers and from future allocation IDs.
            auto same = fresh(bool_type, "loop_entry_chunk");
            auto later = op("-", number(0), number(++next_chunk_));
            current.identity = logic_.choose(same, chunk.identity, later);
            current.capacity =
                logic_.choose(same, chunk.capacity, fresh(math_type, "loop_chunk_capacity"));
            current.alignment =
                logic_.choose(same, chunk.alignment, fresh(math_type, "loop_chunk_alignment"));
            current.next_capacity = fresh(math_type, "loop_next_capacity");
        }
        for (auto bound : loop_chunk_bounds(chunk, current, region.kind)) {
            state.path = logic_.both(state.path, logic_.implies(varying, bound));
        }
        state.values.at(root) = merge_value(varying, current.pack(), chunk.pack());
        summary.varying_cursors.emplace(root, varying);
    }
    abstract_loop_local_vectors(summary, state, loop.span);
}

TermId Generator::region_loop_equal(const Value& before, const Value& after) {
    TraversalDepth depth(value_depth_);
    if (before.type != after.type || before.components.size() != after.components.size() ||
        before.targets.size() != after.targets.size()) {
        return truth(false);
    }
    auto equal = [&](TermId a, TermId b) {
        if (a == b) {
            return truth(true);
        }
        if (!a || !b || logic_.terms[a.value].sort != logic_.terms[b.value].sort) {
            return truth(false);
        }
        return logic_.equal(a, b);
    };
    auto same = logic_.both(equal(before.term, after.term), equal(before.count, after.count));
    same = logic_.both(same, equal(before.offset, after.offset));
    for (size_t i = 0; i < before.targets.size(); ++i) {
        const auto& a = before.targets[i];
        const auto& b = after.targets[i];
        if (a.root != b.root || a.path != b.path) {
            return truth(false);
        }
        same = logic_.both(same, equal(a.guard, b.guard));
    }
    for (size_t i = 0; i < before.components.size(); ++i) {
        same = logic_.both(same, region_loop_equal(before.components[i], after.components[i]));
    }
    return same;
}

void Generator::region_loop_step(const LoopRegions& summary, State& outgoing, SourceSpan span) {
    const auto& header = summary.incoming;
    for (const auto& [root, value] : header.values) {
        auto found = outgoing.values.find(root);
        auto same = truth(false);
        if (found != outgoing.values.end()) {
            if (auto varying = summary.varying_cursors.find(root);
                varying != summary.varying_cursors.end()) {
                auto before = RegionChunk::unpack(value);
                auto after = RegionChunk::unpack(found->second);
                auto kind = regions_.at(root).kind;
                for (auto bound : loop_chunk_bounds(before, after, kind)) {
                    if (bound != truth(true)) {
                        require(outgoing, logic_.implies(varying->second, bound), "region-loop",
                                span,
                                "a loop iteration must preserve region cursor and chunk bounds");
                    }
                }
                auto stable = before;
                stable.enabled = after.enabled;
                stable.frozen = after.frozen;
                if (kind == RegionKind::Fixed) {
                    stable = after;
                    stable.cursor = before.cursor;
                } else {
                    for (const auto& [vector, live] : header.region_presence) {
                        if (!local_vectors_.contains(vector) ||
                            region_payloads_.at(vector) != root) {
                            continue;
                        }
                        auto buffer = LocalVector::unpack(header.values.at(vector)).chunk;
                        auto matches = logic_.both(live, region_equal(after.identity, buffer));
                        require(outgoing,
                                logic_.implies(logic_.both(varying->second, matches),
                                               region_equal(before.identity, buffer)),
                                "region-loop", span,
                                "a loop iteration must preserve each live vector's region chunk");
                    }
                }
                same = logic_.choose(varying->second, region_loop_equal(value, stable.pack()),
                                     region_loop_equal(value, found->second));
            } else if (summary.varying_vectors.contains(root)) {
                loop_local_vector_step(root, value, found->second, summary, outgoing, span);
                same = truth(true);
            } else {
                same = region_loop_equal(value, found->second);
            }
        }
        if (auto live = header.region_presence.find(root); live != header.region_presence.end()) {
            auto after = outgoing.region_presence.find(root);
            auto same_lifetime = after == outgoing.region_presence.end() ? truth(false)
                                 : after->second == live->second
                                     ? truth(true)
                                     : logic_.equal(live->second, after->second);
            same = logic_.both(same_lifetime, logic_.implies(live->second, same));
        }
        if (auto replaced = summary.replaced_vector_buffers.find(root);
            replaced != summary.replaced_vector_buffers.end()) {
            same = logic_.implies(logic_.negate(replaced->second), same);
        }
        require(outgoing, same, "region-loop", span,
                "a loop iteration must preserve its incoming region state and storage bounds");
    }
    for (const auto& [root, live] : outgoing.region_presence) {
        if (header.region_presence.contains(root)) {
            continue;
        }
        auto region = regions_.find(root);
        if (region != regions_.end() && region->second.kind != RegionKind::Fixed) {
            require(outgoing, logic_.negate(live), "region-loop", span,
                    "a region opened in a loop iteration must close before the next iteration");
        }
    }
}

std::optional<Value> Generator::region_call(const sem::Function& target, const cfg::Instruction& in,
                                            State& state, const cfg::Function<sem::TypeId>& body) {
    const auto& name = target.qualified_name;
    const bool open_fixed = name == "core.fixed_region";
    const bool try_open = name == "core.try_region";
    const bool open_growable = name == "core.region" || try_open;
    const auto kind = region_kind(target.owner);
    const bool open_sub = kind && name.ends_with(".sub_region");
    const bool fallible = kind && name.ends_with(".try_new");
    const bool allocate = (kind && name.ends_with(".new")) || fallible;
    const bool remaining = name == "core.FixedRegion.remaining";
    const bool share = kind && name.ends_with(".share");
    const bool reset = name == "core.Region.reset";
    if (!open_fixed && !open_growable && !open_sub && !allocate && !remaining && !share && !reset) {
        return std::nullopt;
    }
    check_region_context(in.span);
    if ((!reset && !in.result) || in.operands.size() != (allocate || share || try_open ? 2 : 1)) {
        unsupported(in.span, "invalid region primitive signature");
    }
    auto& types = c_.semantics.types;
    auto output =
        in.result ? body.locals.at(in.result.value).type : sem::builtin(mir::Builtin::Void);
    auto result = native(output);
    auto receiver = state.values.at(in.operands.front().value);
    auto target_layout = c_.module.target.layout;
    if (open_growable) {
        return open_growable_region(result, try_open, receiver, state, in.span);
    }
    auto pointer = native_type(receiver.type);
    if (!pointer || types[pointer].kind != sem::TypeKind::Reference || receiver.targets.empty()) {
        unsupported(in.span, "region storage must have known provenance");
    }
    auto receiver_type = types.pointer(pointer).element;
    cfg::LayoutQuery<sem::Types, sem::TypeId> layouts(types, target_layout);
    if (open_fixed) {
        constexpr uint64_t header = 32;
        if (region_kind(output) != RegionKind::Fixed || !types.any_bits_valid(receiver_type) ||
            has_invariants(receiver_type) || stored_views(receiver_type) ||
            observable_drop(receiver_type) || !types.pointer(pointer).writable ||
            std::any_of(receiver.targets.begin(), receiver.targets.end(), [&](const auto& backing) {
                return region_payloads_.contains(backing.root);
            })) {
            unsupported(in.span,
                        "fixed-region backing must be writable AnyBitsValid storage without "
                        "invariants, views or destruction, outside a region");
        }
        auto layout = layouts.layout(receiver_type);
        if (!layout) {
            unsupported(in.span, "fixed-region backing must have a concrete layout");
        }
        bool enabled = layout->size >= header && layout->alignment >= 8;
        RegionChunk chunk{number(enabled ? header : 0),
                          number(enabled ? layout->size : 0),
                          number(enabled ? layout->alignment : 0),
                          {},
                          truth(enabled),
                          truth(false),
                          number(0)};
        auto root = region_root(chunk.pack(), truth(true), state);
        regions_.emplace(root, Region{RegionKind::Fixed, {}, 0, root, std::move(receiver.targets)});
        if (enabled) {
            forget_region_backing(root, truth(true), state, in.span);
        }
        return Value{result, number(root), {}, {}, {}, {}};
    }
    auto region = read(state, receiver.targets, in.span);
    if (!kind || region_kind(receiver_type) != kind || !region.term) {
        unsupported(in.span, "region methods require a region opened in this verified body");
    }
    if (remaining) {
        return Value{result, region_remaining(region, state, in.span), {}, {}, {}, {}};
    }
    auto connected = truth(false);
    auto fits = truth(false);
    auto scratch = number(0);
    struct Allocation {
        Target destination;
        Value chunk;
        TermId selected;
    };
    std::vector<Allocation> updates;
    std::optional<cfg::Layout> payload_layout;
    Value payload;
    if (allocate || share) {
        payload = state.values.at(in.operands[1].value);
    }
    if (allocate) {
        const auto type = native_type(payload.type);
        payload_layout = layouts.layout(type);
        if (!payload_layout || !payload.term || !payload.components.empty() ||
            !payload.targets.empty() || types.scoped(type) || stored_views(type) ||
            observable_drop(type)) {
            unsupported(in.span, "region allocation needs a concrete value without views or "
                                 "observable destruction");
        }
    }
    // Sub-regions opened by this instruction are never receiver alternatives here.
    const auto last_receiver = next_root_;
    for (const auto& [root, info] : regions_) {
        if (root > last_receiver) {
            break;
        }
        auto present = state.region_presence.find(root);
        if (present == state.region_presence.end() || info.kind != kind) {
            continue;
        }
        auto selected = region_selected(region.term, root);
        if (selected == truth(false)) {
            continue;
        }
        auto guard = region_guard(state, present->second, selected);
        connected = logic_.either(connected, guard);
        auto current = RegionChunk::unpack(state.values.at(root));
        if ((allocate || reset || open_sub) && current.frozen != truth(false)) {
            require(state, logic_.implies(guard, logic_.negate(current.frozen)), "region", in.span,
                    "parent region is frozen while its sub-region is open");
        }
        if (open_sub) {
            auto child = open_sub_region(root, current, guard, state, in.span);
            scratch = logic_.choose(guard, number(child), scratch);
            continue;
        }
        if (reset) {
            reset_region(root, guard, state, in.span);
            continue;
        }
        if (allocate) {
            auto [chunk, available] =
                advance_region(current, number(payload_layout->size), payload_layout->alignment);
            auto success = logic_.both(guard, available);
            fits = logic_.either(fits, success);
            updates.push_back({{root, {}, success}, chunk.pack(), guard});
        }
    }
    require(state, connected, "region", in.span, "receiver must refer to an open region");
    if (open_sub) {
        return Value{result, scratch, {}, {}, {}, {}};
    }
    if (reset) {
        return Value{void_type, {}, {}, {}, {}, {}};
    }
    if (share) {
        return Value{result, {}, referents(payload, state, in.span), {}, {}, {}};
    }
    if (!fallible) {
        require(state, fits, "region", in.span,
                kind == RegionKind::Fixed ? "fixed region must have room for the allocation"
                                          : "region allocation must fit or obtain another chunk");
    }
    // The token is a logical address. A fallible allocation packages it only on
    // success. Branch-specific payload locations retain their own backing array.
    auto token = number(0);
    for (const auto& [location, chunk, selected] : updates) {
        auto root = region_root(payload, location.guard, state);
        region_payloads_.emplace(root, location.root);
        token = logic_.choose(selected, number(root), token);
        write(state, {{location.root, {}, selected}}, chunk, in.span);
        forget_region_backing(location.root, location.guard, state, in.span);
    }
    if (!fallible) {
        return Value{result, token, {}, {}, {}, {}};
    }
    const auto variants = types.enumeration(output).variants;
    auto local_type = types.record(variants.at(0).payload).fields.at(0).type;
    auto ok = construct(result, {{native(local_type), token, {}, {}, {}, {}}}, 0, &state, in.span);
    auto err = construct(result, {payload}, 1, &state, in.span);
    return merge_value(fits, ok, err);
}
} // namespace yugo::proof
