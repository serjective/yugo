#include "../mir/interpreter_memory.h"
#include "instances.h"

namespace yugo::detail {
mir::GlobalId Instances::static_map_storage(meta::ConstantId map) {
    if (auto found = static_entries_.find(map.value); found != static_entries_.end()) {
        return found->second;
    }
    auto& state = c_.metaprogramming;
    const auto span = state.static_maps.at(map.value);
    auto& module = c_.module;
    if (module.globals.size() >= 65536) {
        throw meta::Failure(span, "static map exceeds the global storage limit");
    }
    auto rows = state[map].elements[0];
    auto array = type(state[rows].type);
    const auto& buckets = state.text(state[state[map].elements[1]]);
    auto indices = module.types.array(mir::builtin(mir::Builtin::U32), buckets.size() / 4);
    auto backing = module.types.tuple({array, indices});
    // Use the interpreter's target layout, including enum niches, C field layout,
    // padding, and the target's descriptor widths. The image contains no host addresses.
    using namespace mir::interpreter_detail;
    Memory memory(module);
    meta::Request request(state);
    std::function<Value(meta::ConstantId)> convert = [&](meta::ConstantId id) {
        state.step(span);
        const auto& value = state[id];
        Value result;
        auto t = type(value.type);
        if (module.types[t].kind == mir::TypeKind::String) {
            const auto& bytes = state.text(value);
            result.text = bytes;
            result.integer = bytes.size();
            result.address = memory.string(bytes);
        } else if (meta::static_map_type(c_.semantics.types, value.type)) {
            auto target = static_map_storage(id);
            auto target_type = module.globals[target.value].type;
            auto base = memory.address_only_storage(target_type, target.value);
            for (uint32_t field = 0; field != 2; ++field) {
                Value pointer;
                pointer.address =
                    memory.region_address(base.region, memory.offset_of(target_type, field),
                                          module.types.record(target_type).fields[field].type);
                result.elements.push_back(pointer);
            }
            Value capacity;
            capacity.integer = state.text(state[value.elements[1]]).size() / 4;
            result.elements.push_back(capacity);
            result.elements.push_back(convert(value.elements[2]));
        } else {
            result.integer = value.integer;
            result.floating = value.floating;
            for (auto child : value.elements) {
                result.elements.push_back(convert(child));
            }
            if (module.types[t].kind == mir::TypeKind::Enum) {
                Value payload;
                payload.elements = std::move(result.elements);
                result.elements.push_back(std::move(payload));
            } else if (module.types[t].kind == mir::TypeKind::Record &&
                       module.types.record(t).c_layout.explicit_layout) {
                return memory.c_record_value(t, 0, result.elements);
            }
        }
        return result;
    };
    mir::StaticData data;
    data.present = true;
    try {
        auto bytes = memory.size_of(backing);
        if (bytes > state.limits.bytes) {
            throw meta::Failure(span, "static map backing exceeds the compile-time memory limit");
        }
        state.charge(bytes, span);
        auto address = memory.global_storage(backing);
        // Stream rows and buckets so compiler memory tracks the target image and
        // the largest entry, even for a table containing many small integers.
        auto pair = module.types.array(array).element;
        auto stride = memory.size_of(pair);
        auto row_offset = memory.offset_of(backing, 0);
        for (auto row : state[rows].elements) {
            memory.write(memory.region_address(address.region, row_offset, pair), pair,
                         convert(row));
            row_offset += stride;
        }
        auto index_type = mir::builtin(mir::Builtin::U32);
        auto indices_offset = memory.offset_of(backing, 1);
        for (size_t offset = 0; offset < buckets.size(); offset += 4) {
            Value entry;
            for (unsigned i = 0; i < 4; ++i) {
                entry.integer |= uint64_t(static_cast<unsigned char>(buckets[offset + i]))
                                 << (8 * i);
            }
            memory.write(memory.region_address(address.region, indices_offset + offset, index_type),
                         index_type, entry);
        }
        auto contents = memory.contents(address.region);
        if (contents.split) {
            throw meta::Failure(span, "static map backing contains an incomplete pointer");
        }
        data.bytes = std::move(contents.bytes);
        for (auto [offset, pointer, width] : contents.pointers) {
            auto target = memory.target_of(pointer->address);
            mir::Relocation relocation{offset};
            if (target.kind == Memory::Target::Kind::Global) {
                relocation.kind = mir::Relocation::Kind::Global;
                relocation.target = target.global;
                relocation.addend = target.offset;
            } else if (target.kind == Memory::Target::Kind::Literal) {
                relocation.kind = mir::Relocation::Kind::String;
                auto [it, inserted] = static_strings_.try_emplace(std::string(target.literal),
                                                                  module.static_strings.size());
                if (inserted) {
                    module.static_strings.push_back(it->first);
                }
                relocation.target = it->second;
            } else {
                throw meta::Failure(span, "unsupported pointer in static map backing");
            }
            if (relocation.bytes(module.target.layout) != width) {
                throw meta::Failure(span, "static map pointer width differs from its relocation");
            }
            data.relocations.push_back(relocation);
        }
        for (size_t i = 0; i < contents.defined.size();) {
            auto start = i;
            while (i < contents.defined.size() && !contents.defined[i]) {
                ++i;
            }
            if (i > start) {
                data.undefined.emplace_back(start, i);
            } else {
                ++i;
            }
        }
    } catch (const MemoryError& error) {
        throw meta::Failure(span, error.message);
    }
    auto owner = c_.file_scopes[span.file.value].module.value;
    // The same source expression may be instantiated several times. Symbols depend on
    // typed contents and relocation identities, never on traversal order or host paths.
    Sha256 hash;
    auto part = [&](std::string_view bytes) {
        hash.update(std::to_string(bytes.size()) + ":");
        hash.update(bytes);
    };
    part(identities_.of(state[rows].type));
    part(std::string_view(reinterpret_cast<const char*>(data.bytes.data()), data.bytes.size()));
    for (const auto& [start, end] : data.undefined) {
        part("undefined");
        part(std::to_string(start));
        part(std::to_string(end));
    }
    for (const auto& relocation : data.relocations) {
        part(std::to_string(relocation.offset));
        part(std::to_string(relocation.addend));
        if (relocation.kind == mir::Relocation::Kind::String) {
            part("string");
            part(module.static_strings[relocation.target]);
        } else {
            part("global");
            part(module.globals[relocation.target].name);
        }
    }
    auto name = "$yugo.static_map." + hex_digest(hash.finish()).substr(0, 40);
    auto id = mir::GlobalId{static_cast<uint32_t>(module.globals.size())};
    auto [stored, inserted] = static_backings_.try_emplace(name, id);
    static_entries_.emplace(map.value, stored->second);
    if (!inserted) {
        return stored->second;
    }
    mir::Global global{std::move(name), backing, span};
    global.static_storage = true;
    global.owner = owner;
    module.globals.push_back(std::move(global));
    module.statics.push_back(std::move(data));
    return id;
}
} // namespace yugo::detail
