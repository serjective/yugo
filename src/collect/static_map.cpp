#include "collect.h"
#include "yugo/cfg/scalar_evaluation.h"
#include <bit>

namespace yugo::detail {
namespace {
// Match core.static_map_hash_key: tuples concatenate their components, enums
// prefix the declaration-order case index (u32), nested strings prefix a u64
// byte count. Top-level string keys retain the same hash as borrowed byte views.
uint64_t key_hash(meta::State& state, sem::Types& types, meta::ConstantId key, SourceSpan span,
                  uint64_t hash = 14695981039346656037ULL, unsigned depth = 0) {
    if (depth >= state.limits.depth) {
        throw meta::Failure(span, "static map key exceeds the compile-time depth limit");
    }
    state.step(span);
    const auto& value = state[key];
    auto add = [&](uint8_t byte) {
        state.step(span);
        hash = (hash ^ byte) * 1099511628211ULL;
    };
    auto integer = [&](uint64_t bits, unsigned width) {
        for (unsigned shift = 0; shift < width; shift += 8) {
            add(static_cast<uint8_t>(bits >> shift));
        }
    };
    if (value.type == sem::builtin(mir::Builtin::String)) {
        const auto& text = state.text(value);
        if (depth) {
            integer(text.size(), 64);
        }
        for (unsigned char byte : text) {
            add(byte);
        }
    } else if (types.integer(value.type)) {
        integer(value.integer, types.numeric(value.type).bits);
    } else {
        if (types[value.type].kind == sem::TypeKind::Enum) {
            integer(value.integer, 32);
        }
        for (auto field : value.elements) {
            hash = key_hash(state, types, field, span, hash, depth + 1);
        }
    }
    return hash;
}
uint32_t bucket_entry(std::string_view buckets, size_t slot) {
    uint32_t value = 0;
    for (unsigned i = 0; i != 4; ++i) {
        value |= uint32_t(static_cast<unsigned char>(buckets[slot * 4 + i])) << (i * 8);
    }
    return value;
}
bool keys_equal(meta::State& state, sem::Types& types, meta::ConstantId stored,
                meta::ConstantId key, SourceSpan span, unsigned depth = 0) {
    if (depth >= state.limits.depth) {
        throw meta::Failure(span, "static map key exceeds the compile-time depth limit");
    }
    state.step(span);
    if (stored == key) {
        return true;
    }
    const auto& candidate = state[stored];
    const auto& query = state[key];
    if (types.integer(query.type)) {
        auto mask = cfg::scalar_mask(types.numeric(query.type).bits);
        return (candidate.integer & mask) == (query.integer & mask);
    }
    if (query.type != sem::builtin(mir::Builtin::String)) {
        if (candidate.integer != query.integer ||
            candidate.elements.size() != query.elements.size()) {
            return false;
        }
        for (size_t i = 0; i < query.elements.size(); ++i) {
            if (!keys_equal(state, types, candidate.elements[i], query.elements[i], span,
                            depth + 1)) {
                return false;
            }
        }
        return true;
    }
    const auto& left = state.text(candidate);
    const auto& right = state.text(query);
    if (left.size() != right.size()) {
        return false;
    }
    for (size_t i = 0; i < left.size(); ++i) {
        state.step(span);
        if (left[i] != right[i]) {
            return false;
        }
    }
    return true;
}
// Both insertion and lookup stop at the first empty bucket or equal canonical key.
size_t probe(meta::State& state, sem::Types& types, const meta::Value& entries,
             std::string_view buckets, meta::ConstantId key, SourceSpan span) {
    auto count = buckets.size() / 4;
    auto slot = key_hash(state, types, key, span) & (count - 1);
    for (size_t n = 0; n != count; ++n) {
        state.step(span);
        auto index = bucket_entry(buckets, slot);
        if (!index) {
            return slot;
        }
        auto stored = state[entries.elements[index - 1]].elements[0];
        if (keys_equal(state, types, stored, key, span)) {
            return slot;
        }
        slot = (slot + 1) & (count - 1);
    }
    throw meta::Failure(span, "invalid static map probe chain");
}
} // namespace

sem::TypeId Collector::build_static_map(NodeId id, sem::FunctionId target, sem::TypeId expected) {
    auto arguments = c_.ast.children(id);
    if (arguments.size() != 1 || node(arguments.front()).name) {
        error(id, "E0364",
              "static_map takes one unlabeled fixed array of key-value pairs; "
              "use a StaticMap<K, V> annotation to specify the types");
        return {};
    }
    auto operand = node(arguments.front()).operand();
    auto shape = node(operand).kind;
    sem::TypeId input;
    if (node(node(id).callee()).generics.count) {
        auto applied = apply_signature(target, {}, node(id).callee(), id);
        if (!applied || applied->parameters.size() != 1) {
            return {};
        }
        input = applied->parameters.front().type;
    } else if (meta::static_map_type(sem_.types, expected) && shape == NodeKind::Array) {
        const auto& parameters = sem_.types[expected].arguments;
        auto pair = sem_.types.tuple({parameters[0].type, parameters[1].type});
        input = sem_.types.array(pair, c_.ast.children(operand).size());
    }
    auto& state = c_.metaprogramming;
    meta::Request request(state);
    auto array = evaluate_constant(operand, input);
    if (!array) {
        return {};
    }
    auto& entries = state[array];
    auto pair = sem_.types[entries.type].kind == sem::TypeKind::Array
                    ? sem_.types.array(entries.type).element
                    : sem::TypeId{};
    if (!pair || sem_.types[pair].kind != sem::TypeKind::Tuple ||
        sem_.types.record(pair).fields.size() != 2) {
        error(operand, "E0364", "static_map needs a fixed array of (key, value) pairs");
        return {};
    }
    const auto& fields = sem_.types.record(pair).fields;
    auto key = fields[0].type, value = fields[1].type;
    auto definition = sem_.types.named("core.StaticMap");
    if (!definition || sem_.types[definition].kind != sem::TypeKind::Record ||
        sem_.types[definition].parameters.size() != 2) {
        error(id, "E0901", "core.static_map requires the core.StaticMap<K, V> declaration");
        return {};
    }
    auto type = sem_.types.apply(definition, {{key, {}}, {value, {}}});
    if (!sem_.types.const_value(type)) {
        error(operand, "E0364",
              "static_map keys must be integers, StaticString, or enums and tuples composed of "
              "these types. Values must satisfy ConstValue");
        return {};
    }
    auto& layout = sem_.types.record(type);
    if (layout.fields.size() != 4 ||
        layout.fields[0].type != sem_.types.pointer(pair, false, false) ||
        layout.fields[1].type != sem_.types.pointer(builtin(mir::Builtin::U32), false) ||
        layout.fields[3].type != sem_.types.named("Int") ||
        layout.fields[2].type != sem_.types.named("Int") || layout.noncopyable ||
        layout.destructor || layout.declared_destructor || layout.union_layout || layout.scoped) {
        error(id, "E0901", "core.StaticMap storage differs from its compiler contract");
        return {};
    }
    if (entries.elements.size() > UINT32_MAX / 2) {
        throw meta::Failure(node(id).span, "static map exceeds the entry limit");
    }
    auto capacity = entries.elements.empty() ? 0 : std::bit_ceil(entries.elements.size() * 2);
    if (capacity > state.limits.bytes / 4) {
        throw meta::Failure(node(id).span, "static map exceeds the compile-time memory limit");
    }
    meta::Value buckets;
    buckets.type = builtin(mir::Builtin::Bytes);
    buckets.text.resize(capacity * 4);
    auto source = operand;
    if (shape == NodeKind::Name || shape == NodeKind::Member) {
        auto binding = shape == NodeKind::Name ? constant_binding(node(operand).name) : NodeId{};
        if (!binding) {
            if (auto* declaration = constant_declaration(type_spelling(operand), operand)) {
                binding = declaration->syntax;
            }
        }
        if (binding && node(binding).initializer()) {
            source = node(binding).initializer();
        }
    }
    auto key_span = [&](size_t index) {
        if (node(source).kind == NodeKind::Array &&
            c_.ast.children(source).size() == entries.elements.size()) {
            auto row = c_.ast.children(source)[index];
            if (node(row).kind == NodeKind::Tuple) {
                return node(c_.ast.children(row)[0]).span;
            }
            return node(row).span;
        }
        return node(operand).span;
    };
    for (size_t i = 0; i < entries.elements.size(); ++i) {
        auto span = key_span(i);
        auto slot = probe(state, sem_.types, entries, buckets.text,
                          state[entries.elements[i]].elements[0], span);
        if (auto previous = bucket_entry(buckets.text, slot)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0365",
                 "duplicate static map key at entry " + std::to_string(i),
                 span,
                 {{key_span(previous - 1), "first used at entry " + std::to_string(previous - 1)}},
                 {"choose a distinct key or remove the duplicate entry"},
                 {}});
            return {};
        }
        for (unsigned j = 0; j < 4; ++j) {
            buckets.text[slot * 4 + j] = static_cast<char>((i + 1) >> (j * 8));
        }
    }
    auto span = node(id).span;
    meta::Value count;
    count.type = sem_.types.named("Int");
    count.integer = entries.elements.size();
    meta::Value map;
    map.type = type;
    map.elements = {array, state.intern(std::move(buckets), span), state.intern(count, span)};
    auto result = state.intern(std::move(map), span);
    state.static_maps.try_emplace(result.value, span);
    state.resolved[id.value] = result;
    return info(id).type = type;
}

meta::ConstantId Collector::lookup_static_map(NodeId id,
                                              const std::vector<meta::ConstantId>& inputs) {
    auto& state = c_.metaprogramming;
    auto query = state.map_queries.at(id.value);
    auto span = node(id).span;
    if (inputs.size() != (query == meta::MapQuery::Count ? 1 : 2) ||
        !state.static_maps.contains(inputs[0].value)) {
        throw meta::Failure(span, "invalid constant static map lookup");
    }
    const auto& map = state[inputs[0]];
    if (query == meta::MapQuery::Count) {
        return map.elements[2];
    }
    if (state[inputs[1]].type != sem_.types[map.type].arguments[0].type) {
        throw meta::Failure(span, "constant lookup requires the map's declared key type");
    }
    const auto& entries = state[map.elements[0]];
    const auto& buckets = state.text(state[map.elements[1]]);
    auto index =
        buckets.empty()
            ? 0
            : bucket_entry(buckets, probe(state, sem_.types, entries, buckets, inputs[1], span));
    meta::Value result;
    result.type = query == meta::MapQuery::Contains
                      ? builtin(mir::Builtin::Bool)
                      : sem_.types.optional(sem_.types[map.type].arguments[1].type);
    result.integer = index != 0;
    if (index && query == meta::MapQuery::GetCopy) {
        result.elements.push_back(state[entries.elements[index - 1]].elements[1]);
    }
    return state.intern(std::move(result), span);
}
} // namespace yugo::detail
