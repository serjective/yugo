#ifndef YUGO_INTERPRETER_MEMORY_H
#define YUGO_INTERPRETER_MEMORY_H
#include "yugo/cfg/scalar.h"
#include "yugo/mir.h"
#include "yugo/unicode.h"
#include <algorithm>
#include <bit>
#include <map>
#include <memory>
#include <optional>
#include <stdexcept>
#include <unordered_map>

namespace yugo::mir::interpreter_detail {
struct Value;
struct OwnerControl;
struct ByteImage;
struct Activation;
struct Address {
    std::shared_ptr<Value> root;
    std::vector<size_t> path;
    uint64_t region = 0, offset = 0;
    TypeId type{};
    WitnessId witness{};
    Value& get() const;
};
struct Value {
    uint64_t integer = 0, span_offset = 0;
    double floating = 0;
    // Static text borrows immutable module storage or the interpreter's literal table.
    std::string_view text;
    std::vector<Value> elements;
    Address address;
    std::shared_ptr<OwnerControl> owner;
    std::shared_ptr<ByteImage> storage;
    WitnessId witness{};
    // A coroutine frame names its activation; raw copies carry it as provenance.
    std::shared_ptr<Activation> activation;
};
inline Value& Address::get() const {
    Value* value = root.get();
    if (!value) {
        throw std::logic_error("null interpreter storage");
    }
    for (size_t index : path) {
        value = &value->elements.at(index);
    }
    return *value;
}
struct Provenance {
    Value value;
    uint32_t bytes = 0;
    bool raw_pointer = false;
};
struct Byte {
    uint8_t value = 0;
    bool initialized = false;
    uint8_t position = 0;
    std::shared_ptr<Provenance> provenance;
    uint8_t initialized_bits = 0; // Bitfield writes need not initialize neighboring padding.
};
struct ByteImage {
    std::vector<Byte> bytes;
};
struct MemoryError {
    std::string message;
    bool limit = false;
    bool restricted = false;
};
// Pending globals permit only taking their address until their own initializer publishes them.
enum class StaticAccess : uint8_t { Free, ReadOnly, AddressOnly, Pending };
class AccessWatch {
  public:
    enum class Access : uint8_t { Read, Write, Atomic };
    virtual ~AccessWatch() = default;
    virtual void access(uint64_t region, uint64_t offset, uint64_t size, Access access) = 0;
};
// A bounded memory oracle. Addresses carry allocation identity and byte offset;
// pointer representation bytes retain provenance through copies. No Yugo pointer
// is converted to a host address. Interpreter shared_ptrs do not implement ARC.
class Memory {
    struct Region {
        ByteImage image;
        uint64_t size = 0, alignment = 1;
        bool alive = true, allocation = false;
        bool gpu = false;
        // Deferred GPU submissions pin buffers. With borrow checking off, release must
        // wait for the last unpin.
        uint32_t pins = 0;
        bool released = false;
        std::optional<uintptr_t> emulated_origin;
        TypeId root_type;
        uint32_t global = 0;
        bool literal = false;
        StaticAccess access = StaticAccess::Free;
        mutable uint32_t virtual_base = 0;
        bool exposed = false;
        uint32_t generation = 0;
    };
    const Module& module_;
    mutable LayoutTable layouts_;
    std::vector<Region> regions_{Region{}};
    // ILP32 addresses cannot encode a region index in their high half. Allocate
    // disjoint intervals lazily, retaining a byte for one-past pointers. Never
    // reuse an exposed numeric address after its allocation is freed.
    mutable uint64_t next_base_ = 1;
    mutable std::map<uint32_t, uint32_t> intervals_;
    // Freed slots, reused before regions_ grows: the slot limit bounds live regions only.
    std::vector<uint32_t> free_slots_;
    static constexpr size_t slot_limit = 65536;
    struct RootBacking {
        Address address;
        bool independent = true;
    };
    std::unordered_map<const Value*, RootBacking> roots_;
    std::shared_ptr<uint64_t> image_bytes_ = std::make_shared<uint64_t>(0);
    uint64_t bytes_ = 0;
    uint64_t base_bytes_ = 0;
    size_t base_slots_ = 0;
    uint64_t charged() const {
        auto live = bytes_ + *image_bytes_;
        return live > base_bytes_ ? live - base_bytes_ : 0;
    }
    mutable std::string literal_text_;
    AccessWatch* watch_ = nullptr;
    void observe(const Region& region, const Address& address, uint64_t size,
                 AccessWatch::Access access) {
        if (watch_ && region.gpu && size) {
            watch_->access(address.region, address.offset, size, access);
        }
        if (region.access != StaticAccess::Free && size) [[unlikely]] {
            bool write = access != AccessWatch::Access::Read;
            if (write || region.access != StaticAccess::ReadOnly) {
                restricted(region, write);
            }
        }
    }
    [[noreturn]] void restricted(const Region& region, bool write) const {
        const auto& global = module_.globals[region.global];
        std::string name = "'" + global.name + "'";
        if (region.access == StaticAccess::Pending) {
            throw MemoryError{(write ? "writes " : "reads ") + name +
                                  " before its initializer completes",
                              false, true};
        }
        if (write) {
            throw MemoryError{"writes " + name + ", which static data cannot change", false, true};
        }
        throw MemoryError{"reads " + name +
                              (global.external ? ", which C defines"
                               : global.mutable_global
                                   ? ", a var whose value can change at run time"
                                   : ", whose value is not fixed at compile time"),
                          false, true};
    }
    static constexpr uint64_t budget = 4 * 1024 * 1024;
    [[noreturn]] static void fail(std::string message) {
        throw MemoryError{std::move(message)};
    }
    [[noreturn]] static void exhausted(std::string message) {
        throw MemoryError{std::move(message), true};
    }
    Layout layout(TypeId type) const {
        auto result = layouts_.layout(type);
        if (!result) {
            fail("type has no valid target layout");
        }
        return *result;
    }
    std::shared_ptr<ByteImage> new_image(uint64_t size) const {
        if (size > budget - charged()) {
            exhausted("interpreter raw image budget exceeded");
        }
        auto image = std::make_unique<ByteImage>();
        image->bytes.resize(size);
        *image_bytes_ += size;
        return std::shared_ptr<ByteImage>(image.release(),
                                          [counter = image_bytes_, size](ByteImage* image) {
                                              *counter -= size;
                                              delete image;
                                          });
    }
    // Reused slots increment a generation so stale addresses cannot reach a new
    // allocation; otherwise long-running programs would exhaust region IDs.
    static uint32_t slot(uint64_t id) {
        return static_cast<uint32_t>(id);
    }
    uint64_t identity(uint32_t index) const {
        return uint64_t(regions_[index].generation) << 32 | index;
    }
    Region* current(uint64_t id) {
        auto index = slot(id);
        return index && index < regions_.size() && regions_[index].generation == id >> 32
                   ? &regions_[index]
                   : nullptr;
    }
    const Region* current(uint64_t id) const {
        return const_cast<Memory*>(this)->current(id);
    }
    uint32_t take_slot() {
        uint32_t index;
        if (!free_slots_.empty()) {
            index = free_slots_.back();
            free_slots_.pop_back();
        } else if (regions_.size() < slot_limit + base_slots_) {
            index = static_cast<uint32_t>(regions_.size());
            regions_.emplace_back();
        } else {
            return 0;
        }
        auto generation = regions_[index].generation;
        regions_[index] = Region{};
        regions_[index].generation = generation;
        return index;
    }
    // Frees a region: its bytes leave the budget and its slot returns for reuse under the
    // next generation (a slot whose generation would wrap stays dead).
    void retire(uint32_t index) {
        auto& region = regions_[index];
        bytes_ -= region.image.bytes.size();
        auto generation = region.generation;
        if (region.virtual_base) {
            intervals_.erase(region.virtual_base);
        }
        region = Region{};
        region.alive = false;
        region.generation = generation;
        if (generation != UINT32_MAX) {
            region.generation = generation + 1;
            free_slots_.push_back(index);
        }
    }
    uint64_t new_region(uint64_t size, uint64_t alignment, bool allocation) {
        if (size > module_.target.layout.object_size_limit() || size > budget - charged()) {
            return 0;
        }
        auto index = take_slot();
        if (!index) {
            return 0;
        }
        bytes_ += size;
        auto& region = regions_[index];
        region.size = size;
        region.alignment = alignment;
        region.allocation = allocation;
        region.image.bytes.resize(size);
        return identity(index);
    }
    uint64_t field_offset(TypeId type, size_t index) const {
        const auto& offsets = layouts_.field_offsets(type);
        if (index >= offsets.size()) {
            fail("invalid raw field index");
        }
        return offsets[index];
    }
    cfg::EnumShape enum_shape(TypeId type) const {
        return layouts_.enum_shape(type).value();
    }
    uint64_t enum_offset(TypeId type) const {
        return enum_shape(type).payload_offset;
    }
    void store_tag(ByteImage& image, uint64_t offset, TypeId type, uint64_t index) {
        const auto& data = module_.types.enumeration(type);
        if (index >= data.variants.size()) {
            fail("invalid enum representation");
        }
        auto shape = enum_shape(type);
        if (shape.kind == cfg::EnumShape::Kind::Represented) {
            number(image, offset, data.raw_values[index], layout(data.representation).size);
        } else if (shape.kind == cfg::EnumShape::Kind::Niche) {
            if (index == shape.empty) {
                number(image, offset + shape.niche_offset, 0, pointer_bytes(TypeKind::Pointer));
            }
        } else {
            number(image, offset, index, 4);
        }
    }
    uint64_t load_tag(const ByteImage& image, uint64_t offset, TypeId type) const {
        const auto& data = module_.types.enumeration(type);
        auto shape = enum_shape(type);
        if (shape.kind == cfg::EnumShape::Kind::Represented) {
            auto stored = number(image, offset, layout(data.representation).size);
            for (size_t i = 0; i < data.raw_values.size(); ++i) {
                if (data.raw_values[i] == stored) {
                    return i;
                }
            }
            fail("invalid enum representation: " + std::to_string(stored) + " is no case of " +
                 module_.types[type].name);
        }
        if (shape.kind == cfg::EnumShape::Kind::Niche) {
            // Zero bytes, or a pointer whose value is null, are the empty case; the niche of a
            // valid dataful payload is never null.
            auto word =
                pointer(image, offset + shape.niche_offset, pointer_bytes(TypeKind::Pointer));
            bool null = !word.owner && !word.address.root && !word.address.region &&
                        !word.activation && !word.storage;
            return null ? shape.empty : shape.dataful;
        }
        auto tag = number(image, offset, 4);
        if (tag >= data.variants.size()) {
            fail("invalid enum representation");
        }
        return tag;
    }
    void number(ByteImage& image, uint64_t offset, uint64_t value, size_t size) {
        for (size_t i = 0; i < size; ++i) {
            auto position = module_.target.layout.little_endian ? i : size - 1 - i;
            image.bytes.at(offset +
                           i) = {static_cast<uint8_t>(value >> (8 * position)), true, 0, {}};
        }
    }
    uint64_t number(const ByteImage& image, uint64_t offset, size_t size) const {
        uint64_t result = 0;
        for (size_t i = 0; i < size; ++i) {
            const auto& byte = image.bytes.at(offset + i);
            if (!byte.initialized) {
                fail("read of uninitialized raw storage");
            }
            auto position = module_.target.layout.little_endian ? i : size - 1 - i;
            result |= uint64_t(byte.value) << (8 * position);
        }
        return result;
    }
    uint32_t pointer_bytes(TypeKind kind) const {
        const auto& target = module_.target.layout;
        return (kind == TypeKind::Function ? target.function_pointer : target.data_pointer).bytes();
    }
    void pointer(ByteImage& image, uint64_t offset, Value value, uint32_t bytes,
                 bool raw_pointer = false) {
        if (value.address.root) {
            value.address = raw(value.address);
        }
        auto token = std::make_shared<Provenance>(Provenance{std::move(value), bytes, raw_pointer});
        for (size_t i = 0; i < bytes; ++i) {
            // These bytes are opaque. Only provenance-preserving copies can
            // reconstruct the original pointer, including a one-past pointer.
            image.bytes.at(offset + i) = {0, true, static_cast<uint8_t>(i), token};
        }
    }
    Value pointer(const ByteImage& image, uint64_t offset, uint32_t bytes) const {
        auto token = image.bytes.at(offset).provenance;
        if (token && token->bytes != bytes) {
            fail("pointer representation has the wrong width");
        }
        for (size_t i = 0; i < bytes; ++i) {
            const auto& byte = image.bytes.at(offset + i);
            if (!byte.initialized) {
                fail("read of uninitialized pointer representation");
            }
            if (byte.provenance != token || (token && byte.position != i)) {
                fail("pointer representation lost its provenance");
            }
            if (!token && byte.value) {
                fail("integer bytes cannot forge an interpreter pointer");
            }
        }
        return token ? token->value : Value{};
    }
    void encode(ByteImage& image, uint64_t offset, TypeId type, const Value& value) {
        auto kind = module_.types[type].kind;
        auto size = layout(type).size;
        if (kind == TypeKind::ManualStorage ||
            (kind == TypeKind::Record && (module_.types.record(type).union_layout ||
                                          module_.types.record(type).c_layout.explicit_layout))) {
            if (!value.storage || value.storage->bytes.size() != size) {
                fail("invalid manual storage representation");
            }
            std::copy(value.storage->bytes.begin(), value.storage->bytes.end(),
                      image.bytes.begin() + offset);
        } else if (kind == TypeKind::Bool || kind == TypeKind::Integer || kind == TypeKind::Char) {
            number(image, offset, value.integer, size);
        } else if (kind == TypeKind::Float) {
            // Bit-exact: NaN payloads, signalling ones included, survive stores and loads.
            number(image, offset,
                   cfg::float_to_bits(value.floating, cfg::float_format_of(module_.types, type)),
                   size);
        } else if (kind == TypeKind::Pointer || kind == TypeKind::Reference ||
                   kind == TypeKind::Function || kind == TypeKind::Owner ||
                   kind == TypeKind::Guard || kind == TypeKind::Coroutine) {
            pointer(image, offset, value, pointer_bytes(kind), kind == TypeKind::Pointer);
            if (module_.types.dynamic_payload(type)) {
                Value table;
                table.witness = value.witness;
                pointer(image, offset + module_.target.layout.data_pointer.storage().size, table,
                        pointer_bytes(TypeKind::Pointer));
            }
        } else if (kind == TypeKind::String || kind == TypeKind::Span) {
            pointer(image, offset, value, pointer_bytes(TypeKind::Pointer));
            const auto& target = module_.target.layout;
            auto count = type == builtin(Builtin::String) ? value.text.size() : value.integer;
            if (count > target.object_size_limit()) {
                fail("descriptor length exceeds target size range");
            }
            number(image, offset + target.span_count_offset(), count,
                   target.integers.size_bits / 8);
        } else if (kind == TypeKind::Cell) {
            encode(image, offset, module_.types.cell(type).element, value.elements.at(0));
        } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            auto fields = module_.types.record(type).fields;
            for (size_t i = 0; i < fields.size(); ++i) {
                encode(image, offset + field_offset(type, i), fields[i].type, value.elements.at(i));
            }
        } else if (kind == TypeKind::Array) {
            auto array = module_.types.array(type);
            auto stride = layout(array.element).size;
            for (uint64_t i = 0; i < array.count; ++i) {
                encode(image, offset + i * stride, array.element, value.elements.at(i));
            }
        } else if (kind == TypeKind::Enum) {
            store_tag(image, offset, type, value.integer);
            const auto& data = module_.types.enumeration(type);
            encode(image, offset + enum_offset(type), data.variants[value.integer].payload,
                   value.elements.at(0));
        }
    }
    uint64_t value_count(TypeId type, unsigned depth = 0) const {
        constexpr uint64_t past = 1000001;
        if (depth > 64) {
            return past;
        }
        if (!type) {
            return 1;
        }
        auto kind = module_.types[type].kind;
        uint64_t total = 1;
        if (kind == TypeKind::Array) {
            auto array = module_.types.array(type);
            if (array.count >= past) {
                return past;
            }
            total += std::min(past, array.count * value_count(array.element, depth + 1));
        } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            for (const auto& field : module_.types.record(type).fields) {
                total += value_count(field.type, depth + 1);
                if (total >= past) {
                    return past;
                }
            }
        } else if (kind == TypeKind::Enum) {
            uint64_t largest = 0;
            for (const auto& variant : module_.types.enumeration(type).variants) {
                largest = std::max(largest, value_count(variant.payload, depth + 1));
            }
            total += largest;
        } else if (kind == TypeKind::Cell) {
            total += value_count(module_.types.cell(type).element, depth + 1);
        }
        return std::min(total, past);
    }
    // `empty` decodes storage that holds nothing yet (zero bytes): its null owners, frames
    // and witnesses are not representation errors.
    Value decode(const ByteImage& image, uint64_t offset, TypeId type, bool empty = false) const {
        Value value;
        auto kind = module_.types[type].kind;
        auto size = layout(type).size;
        if (kind == TypeKind::ManualStorage ||
            (kind == TypeKind::Record && (module_.types.record(type).union_layout ||
                                          module_.types.record(type).c_layout.explicit_layout))) {
            value.storage = new_image(size);
            value.storage->bytes.assign(image.bytes.begin() + offset,
                                        image.bytes.begin() + offset + size);
        } else if (kind == TypeKind::Bool || kind == TypeKind::Integer || kind == TypeKind::Char) {
            value.integer = number(image, offset, size);
            if (kind == TypeKind::Bool && value.integer > 1) {
                fail("invalid Bool representation");
            }
            if (kind == TypeKind::Char && !is_unicode_scalar(value.integer)) {
                fail("invalid Char representation");
            }
        } else if (kind == TypeKind::Float) {
            value.floating = cfg::float_from_bits(number(image, offset, size),
                                                  cfg::float_format_of(module_.types, type));
        } else if (kind == TypeKind::Pointer || kind == TypeKind::Reference ||
                   kind == TypeKind::Function || kind == TypeKind::Owner ||
                   kind == TypeKind::Guard || kind == TypeKind::Coroutine) {
            value = pointer(image, offset, pointer_bytes(kind));
            if (empty) {
                return value;
            }
            if (kind == TypeKind::Coroutine && !value.activation) {
                fail("invalid coroutine frame representation");
            }
            if (module_.types.dynamic_payload(type)) {
                auto table =
                    pointer(image, offset + module_.target.layout.data_pointer.storage().size,
                            pointer_bytes(TypeKind::Pointer))
                        .witness;
                if (!table || table != value.witness || table.value >= module_.witnesses.size() ||
                    module_.witnesses[table.value].interface !=
                        module_.types.dynamic(module_.types.dynamic_payload(type)).interface) {
                    fail("invalid dynamic witness representation");
                }
            }
            if ((kind == TypeKind::Owner || kind == TypeKind::Guard) && !value.owner) {
                fail("invalid owner representation");
            }
        } else if (kind == TypeKind::String || kind == TypeKind::Span) {
            value = pointer(image, offset, pointer_bytes(TypeKind::Pointer));
            const auto& target = module_.target.layout;
            auto count =
                number(image, offset + target.span_count_offset(), target.integers.size_bits / 8);
            if (type == builtin(Builtin::String) && value.text.size() != count) {
                fail("invalid StaticString representation");
            }
            if (type == builtin(Builtin::Bytes) && value.integer != count) {
                fail("invalid StaticBytes representation");
            }
            if (kind == TypeKind::Span) {
                value.integer = count;
            }
        } else if (kind == TypeKind::Cell) {
            value.elements.push_back(
                decode(image, offset, module_.types.cell(type).element, empty));
        } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            auto fields = module_.types.record(type).fields;
            for (size_t i = 0; i < fields.size(); ++i) {
                value.elements.push_back(
                    decode(image, offset + field_offset(type, i), fields[i].type, empty));
            }
        } else if (kind == TypeKind::Array) {
            auto array = module_.types.array(type);
            auto stride = layout(array.element).size;
            // Nested arrays multiply: count every element the value holds.
            if (array.count > 1000000 || array.count * value_count(array.element) > 1000000) {
                exhausted("interpreter element budget exceeded");
            }
            for (uint64_t i = 0; i < array.count; ++i) {
                value.elements.push_back(decode(image, offset + i * stride, array.element, empty));
            }
        } else if (kind == TypeKind::Enum) {
            value.integer = load_tag(image, offset, type);
            const auto& data = module_.types.enumeration(type);
            value.elements.push_back(decode(image, offset + enum_offset(type),
                                            data.variants[value.integer].payload, empty));
        }
        return value;
    }
    Address projected(Address address) {
        TypeId type = address.type;
        for (size_t index : address.path) {
            auto kind = module_.types[type].kind;
            if (kind == TypeKind::Array) {
                auto array = module_.types.array(type);
                address.offset += index * layout(array.element).size;
                type = array.element;
            } else if (kind == TypeKind::Cell) {
                type = module_.types.cell(type).element;
            } else if (kind == TypeKind::Enum) {
                auto* region = current(address.region);
                if (!region || !region->alive) {
                    fail("raw storage is no longer live");
                }
                if (region->access == StaticAccess::AddressOnly ||
                    region->access == StaticAccess::Pending) {
                    restricted(*region, false);
                }
                auto tag = load_tag(region->image, address.offset, type);
                const auto& data = module_.types.enumeration(type);
                address.offset += enum_offset(type);
                type = data.variants[tag].payload;
            } else {
                address.offset += field_offset(type, index);
                type = module_.types.record(type).fields.at(index).type;
            }
        }
        address.path.clear();
        address.type = type;
        return address;
    }
    Region& check(const Address& address, uint64_t count, uint64_t alignment = 1) {
        if (!address.region || slot(address.region) >= regions_.size()) {
            fail("null raw pointer");
        }
        auto* live = current(address.region);
        if (!live || !live->alive) {
            fail("raw storage is no longer live");
        }
        auto& region = *live;
        if (address.offset > region.size || count > region.size - address.offset) {
            fail("raw access outside its originating allocation");
        }
        if (!aligned_in(region, address, alignment)) {
            fail("misaligned raw access");
        }
        return region;
    }
    // GPU buffers and group memory start at least 16-byte aligned, as Metal's do (buffers on
    // pages, group arrays alignas(16)); other storage at its requested alignment.
    static bool aligned_in(const Region& region, const Address& address, uint64_t alignment) {
        auto base = region.gpu ? std::max<uint64_t>(region.alignment, 16) : region.alignment;
        return region.emulated_origin ? (*region.emulated_origin + address.offset) % alignment == 0
                                      : alignment <= base && address.offset % alignment == 0;
    }

  public:
    explicit Memory(const Module& module) : module_(module), layouts_(module.types, module.target) {
        if (!module.target.layout.valid()) {
            fail("invalid interpreter target data layout");
        }
    }
    AccessWatch* watch(AccessWatch* watch) {
        std::swap(watch, watch_);
        return watch;
    }
    uint64_t size_of(TypeId type) const {
        return layout(type).size;
    }
    uint64_t stride(TypeId type) const {
        auto size = layout(type);
        return (size.size + size.alignment - 1) / size.alignment * size.alignment;
    }
    uint64_t offset_of(TypeId type, uint32_t field) const {
        return field_offset(type, field);
    }
    Address raw(Address address) {
        if (address.region) {
            return projected(address);
        }
        if (!address.root) {
            return {};
        }
        auto found = roots_.find(address.root.get());
        if (found == roots_.end()) {
            if (!module_.types.valid(address.type)) {
                fail("missing interpreter storage type");
            }
            auto size = layout(address.type);
            auto id = new_region(size.size, size.alignment, false);
            if (!id) {
                exhausted("interpreter raw storage budget exceeded");
            }
            roots_[address.root.get()] = {{{}, {}, id, 0, address.type}, true};
            regions_[slot(id)].root_type = address.type;
            // Encoding nested pointers can append regions, so encode into a
            // separate image to keep references stable through vector growth.
            ByteImage image;
            image.bytes.resize(size.size);
            encode(image, 0, address.type, *address.root);
            regions_[slot(id)].image = std::move(image);
            address.region = id;
        } else {
            address.region = found->second.address.region;
            address.offset += found->second.address.offset;
            address.type = found->second.address.type;
        }
        address.root.reset();
        return projected(address);
    }
    bool aligned(Address address, uint64_t alignment) {
        if (!alignment || (!address.root && !address.region)) {
            return false;
        }
        address = raw(std::move(address));
        const auto* region = current(address.region);
        return region && aligned_in(*region, address, alignment);
    }
    bool backed(const Address& address) const {
        return address.region || (address.root && roots_.contains(address.root.get()));
    }
    Value read(Address address, TypeId type, bool unaligned = false) {
        if (!address.root && !address.region) {
            fail("null raw pointer");
        }
        if (!backed(address)) {
            return address.get();
        }
        address = raw(std::move(address));
        auto size = layout(type);
        auto& region = check(address, size.size, unaligned ? 1 : size.alignment);
        observe(region, address, size.size, AccessWatch::Access::Read);
        return decode(region.image, address.offset, type);
    }
    // An unaligned register-sized read. Only an intact raw pointer can carry
    // allocation identity into a register. In particular, do not turn the first
    // word of a span descriptor into an unrestricted pointer to its backing store.
    Value read_asm(const Address& address, unsigned bytes) {
        auto& region = check(address, bytes);
        observe(region, address, bytes, AccessWatch::Access::Read);
        const auto& first = region.image.bytes.at(address.offset);
        if (bytes == pointer_bytes(TypeKind::Pointer) && first.provenance &&
            first.provenance->raw_pointer && !first.position) {
            return pointer(region.image, address.offset, bytes);
        }
        Value result;
        result.integer = number(region.image, address.offset, bytes);
        return result;
    }
    template <class Next> Value update(Address address, TypeId type, Next next) {
        address = raw(std::move(address));
        auto size = layout(type);
        auto& region = check(address, size.size, size.alignment);
        observe(region, address, size.size, AccessWatch::Access::Atomic);
        auto previous = decode(region.image, address.offset, type);
        if (std::optional<Value> stored = next(previous)) {
            ByteImage image;
            image.bytes.resize(size.size);
            encode(image, 0, type, *stored);
            std::copy(image.bytes.begin(), image.bytes.end(),
                      regions_[slot(address.region)].image.bytes.begin() + address.offset);
        }
        return previous;
    }
    void write(Address address, TypeId type, const Value& value, bool unaligned = false) {
        if (!address.root && !address.region) {
            fail("null raw pointer");
        }
        if (!backed(address)) {
            address.get() = value;
            return;
        }
        address = raw(std::move(address));
        auto size = layout(type);
        observe(check(address, size.size, unaligned ? 1 : size.alignment), address, size.size,
                AccessWatch::Access::Write);
        ByteImage image;
        image.bytes.resize(size.size);
        encode(image, 0, type, value);
        std::copy(image.bytes.begin(), image.bytes.end(),
                  regions_[slot(address.region)].image.bytes.begin() + address.offset);
    }
    void attach(const Address& root, Address allocation, TypeId type) {
        allocation = raw(std::move(allocation));
        auto size = layout(type);
        check(allocation, size.size, size.alignment);
        allocation.type = type;
        roots_[root.root.get()] = {allocation, false};
        write(root, type, *root.root);
    }
    // Static evaluation gives each module the whole budget and slot limit: what earlier
    // modules left live (their globals' storage) is not charged to the next one, so a
    // module's static data does not depend on the rest of the program.
    void begin_allowance() {
        base_bytes_ = bytes_ + *image_bytes_;
        base_slots_ = regions_.size() - free_slots_.size();
    }
    void emulate_origin(const Address& address, uintptr_t origin) {
        if (auto* region = current(address.region)) {
            region->emulated_origin = origin;
        }
    }
    void register_root(const Address& address) {
        roots_.erase(address.root.get());
    }
    Address global_storage(TypeId type, uint32_t global = 0, uint64_t alignment = 0) {
        auto size = layout(type);
        auto region = new_region(size.size, std::max<uint64_t>(size.alignment, alignment), false);
        if (!region) {
            exhausted("interpreter global storage budget exceeded");
        }
        regions_[slot(region)].root_type = type;
        regions_[slot(region)].global = global;
        return {{}, {}, region, 0, type};
    }
    Address address_only_storage(TypeId type, uint32_t global, uint64_t alignment = 0) {
        auto index = take_slot();
        if (!index) {
            exhausted("interpreter global storage budget exceeded");
        }
        auto size = layout(type);
        auto& region = regions_[index];
        region.size = size.size;
        region.alignment = std::max<uint64_t>(size.alignment, alignment);
        region.root_type = type;
        region.global = global;
        region.access = StaticAccess::AddressOnly;
        return {{}, {}, identity(index), 0, type};
    }
    void restrict(uint64_t index, StaticAccess access) {
        auto& region = regions_.at(slot(index));
        if (access == StaticAccess::AddressOnly && region.access != StaticAccess::AddressOnly) {
            bytes_ -= region.image.bytes.size();
            region.image = {};
        }
        region.access = access;
    }
    StaticAccess access_of(uint64_t index) const {
        return regions_.at(slot(index)).access;
    }
    struct Contents {
        struct Pointer {
            uint64_t offset;
            const Value* value;
            uint32_t bytes;
        };
        std::vector<uint8_t> bytes;
        std::vector<bool> defined;
        std::vector<Pointer> pointers;
        bool split = false;
    };
    Contents contents(uint64_t index) const {
        const auto& image = regions_.at(slot(index)).image.bytes;
        Contents result;
        result.bytes.resize(image.size());
        result.defined.resize(image.size());
        for (uint64_t i = 0; i < image.size(); ++i) {
            const auto& byte = image[i];
            result.defined[i] = byte.initialized || byte.initialized_bits;
            result.bytes[i] = byte.provenance ? 0 : byte.value;
            if (!byte.provenance) {
                continue;
            }
            auto width = byte.provenance->bytes;
            bool whole =
                byte.position == 0 && byte.initialized && width && width <= image.size() - i;
            for (uint64_t k = 1; whole && k < width; ++k) {
                whole = image[i + k].provenance == byte.provenance && image[i + k].position == k &&
                        image[i + k].initialized;
            }
            if (!whole) {
                result.split = true;
                continue;
            }
            result.pointers.push_back({i, &byte.provenance->value, width});
            for (uint64_t k = 1; k < width; ++k) {
                result.defined[i + k] = true;
            }
            i += width - 1;
        }
        return result;
    }
    struct Target {
        enum class Kind : uint8_t { None, Global, Literal, Other } kind = Kind::None;
        uint32_t global = 0;
        uint64_t offset = 0;
        std::string_view literal;
        bool alive = true;
    };
    Target target_of(const Address& address) const {
        Target result;
        if (!address.region && !address.root) {
            return result;
        }
        if (!address.region || slot(address.region) >= regions_.size() || !address.path.empty()) {
            result.kind = Target::Kind::Other;
            return result;
        }
        const auto* current_region = current(address.region);
        if (!current_region) {
            result.kind = Target::Kind::Other;
            result.alive = false;
            return result;
        }
        const auto& region = *current_region;
        result.offset = address.offset;
        result.alive = region.alive;
        if (region.global) {
            result.kind = Target::Kind::Global;
            result.global = region.global;
        } else if (region.literal && region.alive) {
            result.kind = Target::Kind::Literal;
            literal_text_.assign(region.image.bytes.size() - 1, '\0');
            for (size_t i = 0; i + 1 < region.image.bytes.size(); ++i) {
                literal_text_[i] = static_cast<char>(region.image.bytes[i].value);
            }
            result.literal = literal_text_;
        } else {
            result.kind = Target::Kind::Other;
        }
        return result;
    }
    void lay_out(uint64_t index, const StaticData& data,
                 const std::vector<std::pair<uint64_t, Value>>& pointers) {
        auto& image = regions_.at(slot(index)).image.bytes;
        for (uint64_t i = 0; i < image.size(); ++i) {
            image[i] = {i < data.bytes.size() ? data.bytes[i] : uint8_t{0}, true, 0, {}};
        }
        for (auto [begin, end] : data.undefined) {
            std::fill(image.begin() + begin, image.begin() + end, Byte{});
        }
        for (size_t i = 0; i < pointers.size(); ++i) {
            const auto& [offset, value] = pointers[i];
            auto width = data.relocations.at(i).bytes(module_.target.layout);
            ByteImage slot;
            slot.bytes.resize(width);
            pointer(slot, 0, value, width, value.address.region != 0);
            std::copy(slot.bytes.begin(), slot.bytes.end(), image.begin() + offset);
        }
    }
    Address region_address(uint64_t index, uint64_t offset, TypeId type) const {
        return {{}, {}, index, offset, type};
    }
    void invalidate(const Address& address) {
        auto found = address.root ? roots_.find(address.root.get()) : roots_.end();
        if (found != roots_.end()) {
            // A root may end twice (moved, then its frame ends); once retired, its slot may
            // hold another region. Its entry stays, so later uses report it as no longer live.
            const auto& backing = found->second;
            auto* region = current(backing.address.region);
            if (!region || !region->alive) {
                return;
            }
            if (backing.independent) {
                retire(slot(backing.address.region));
            } else {
                auto size = layout(backing.address.type).size;
                std::fill_n(region->image.bytes.begin() + backing.address.offset, size, Byte{});
            }
        }
    }
    void uninitialize(Address address, TypeId type) {
        address = raw(std::move(address));
        auto size = layout(type);
        auto& region = check(address, size.size, size.alignment);
        observe(region, address, size.size, AccessWatch::Access::Write);
        std::fill_n(region.image.bytes.begin() + address.offset, size.size, Byte{});
    }
    Address allocate(uint64_t size, uint64_t alignment) {
        if (size > INT64_MAX || !alignment || alignment > INT64_MAX ||
            (alignment & (alignment - 1))) {
            return {};
        }
        auto id = new_region(size ? size : 1, alignment, true);
        return {{}, {}, id, 0, {}};
    }
    Address allocate_gpu(uint64_t size, uint64_t alignment) {
        auto address = allocate(size, alignment);
        if (address.region) {
            auto& region = regions_[slot(address.region)];
            region.gpu = true;
            for (auto& byte : region.image.bytes) {
                byte.initialized = true;
            }
        }
        return address;
    }
    Address allocate_group(TypeId element, uint64_t count) {
        auto size = layout(element);
        auto stride = (size.size + size.alignment - 1) / size.alignment * size.alignment;
        auto address = allocate_gpu(stride * count, size.alignment);
        address.type = element;
        return address;
    }
    void release_group(const Address& address, TypeId element, uint64_t count) {
        auto size = layout(element);
        auto stride = (size.size + size.alignment - 1) / size.alignment * size.alignment;
        deallocate_gpu(address, stride * count, size.alignment);
    }
    bool gpu_resident(const Address& address, TypeId element, uint64_t count) {
        const auto* current_region = current(address.region);
        if (!current_region) {
            return false;
        }
        const auto& region = *current_region;
        auto stride = layout(element).size;
        return region.alive && region.gpu && address.offset <= region.size &&
               (stride == 0 || count <= (region.size - address.offset) / stride);
    }
    void deallocate_gpu(Address address, uint64_t size, uint64_t alignment) {
        const auto* buffer = current(address.region);
        if (buffer && !buffer->gpu) {
            fail("raw_gpu_release of memory that raw_gpu_allocate did not return");
        }
        if (buffer && buffer->pins) {
            auto& region = check(raw(address), 0);
            if (!region.allocation || address.offset || region.size != (size ? size : 1) ||
                region.alignment != alignment || region.released) {
                fail("deallocation must match the original base and layout");
            }
            region.released = true;
            return;
        }
        deallocate(std::move(address), size, alignment);
    }
    void copy_gpu(Address from, Address to, uint64_t count) {
        from = raw(std::move(from));
        to = raw(std::move(to));
        check(from, count);
        check(to, count);
        auto& source = regions_[slot(from.region)].image.bytes;
        auto& target = regions_[slot(to.region)].image.bytes;
        std::copy_n(source.begin() + from.offset, count, target.begin() + to.offset);
    }
    uint64_t gpu_handle(const Address& address) {
        auto base = raw(address);
        const auto* region = current(base.region);
        if (!region || !region->gpu || base.offset) {
            fail("raw_gpu_address of memory that raw_gpu_allocate did not return");
        }
        return base.region;
    }
    Address gpu_pointer(uint64_t handle, TypeId element) {
        // A released buffer's handle is accepted: using it reports the buffer as no longer live.
        const auto* region = current(handle);
        if (!handle || slot(handle) >= regions_.size() ||
            (region ? !region->gpu : (handle >> 32) >= regions_[slot(handle)].generation)) {
            fail("raw_gpu_pointer of a handle that raw_gpu_address did not return");
        }
        return {{}, {}, handle, 0, element};
    }
    void pin_gpu(uint64_t index) {
        if (auto* region = current(index); region && region->gpu) {
            ++region->pins;
        }
    }
    void unpin_gpu(uint64_t index) {
        auto* region = current(index);
        if (!region || !region->pins) {
            return;
        }
        if (--region->pins == 0 && region->released) {
            retire(slot(index));
        }
    }
    void deallocate(Address address, uint64_t size, uint64_t alignment) {
        if (!address.root && !address.region) {
            return;
        }
        address = raw(std::move(address));
        auto& region = check(address, 0);
        if (!region.allocation || address.offset || region.size != (size ? size : 1) ||
            region.alignment != alignment) {
            fail("deallocation must match the original base and layout");
        }
        retire(slot(address.region));
    }
    // Skew synthetic addresses to exactly the promised alignment, never a stronger one,
    // so integer address arithmetic agrees with alignment checks.
    uint64_t base_of(uint32_t index) const {
        const auto& region = regions_[index];
        uint64_t skew =
            region.emulated_origin
                ? uint64_t(*region.emulated_origin) & 0xffffffffu
                : (region.gpu ? std::max<uint64_t>(region.alignment, 16) : region.alignment);
        if (module_.target.layout.integers.size_bits == 32) {
            if (!region.virtual_base) {
                uint64_t mask = 2 * std::max<uint64_t>(region.alignment, 1) - 1;
                auto base = next_base_ + ((skew - next_base_) & mask);
                if (base > UINT32_MAX || region.size > UINT32_MAX - base) {
                    fail("interpreter exhausted the target address space");
                }
                region.virtual_base = static_cast<uint32_t>(base);
                intervals_.emplace(region.virtual_base, index);
                next_base_ = base + region.size + 1;
            }
            return region.virtual_base;
        }
        return (uint64_t{index} << 32) + (skew < (uint64_t{1} << 32) ? skew : 0);
    }
    // The synthetic numeric base of a live region, for code that computes with addresses
    // while keeping their provenance (asm blocks).
    uint64_t region_base(uint64_t region) const {
        return base_of(slot(region));
    }
    uint64_t expose(Address address) {
        address = raw(std::move(address));
        if (!address.region) {
            return 0;
        }
        auto& region = check(address, 0);
        region.exposed = true;
        return base_of(slot(address.region)) + address.offset;
    }
    Address from_exposed(uint64_t value, TypeId element) {
        if (!value) {
            return {};
        }
        uint64_t index = value >> 32;
        if (module_.target.layout.integers.size_bits == 32) {
            auto end = intervals_.upper_bound(static_cast<uint32_t>(value));
            index = end == intervals_.begin() ? 0 : std::prev(end)->second;
        }
        if (index && index < regions_.size() && regions_[index].exposed && regions_[index].alive &&
            value >= base_of(uint32_t(index)) &&
            value - base_of(uint32_t(index)) <= regions_[index].size) {
            return {{}, {}, identity(uint32_t(index)), value - base_of(uint32_t(index)), element};
        }
        fail("raw.from_address: no exposed storage at this address (memory-mapped and other "
             "foreign memory exist only natively)");
    }
    Address with_address(Address address, uint64_t value) {
        auto type = address.type;
        address = raw(std::move(address));
        if (!address.region) {
            fail("raw.with_address of a null pointer");
        }
        auto size = check(address, 0).size;
        auto base = base_of(slot(address.region));
        if (value < base || value - base > size) {
            fail("raw.with_address leaves its allocation");
        }
        address.offset = value - base;
        address.type = type;
        return address;
    }
    Address byte_offset(Address address, int64_t delta, const char* operation) {
        auto type = address.type;
        address = raw(std::move(address));
        if (!address.region) {
            fail(std::string(operation) + " of a null pointer");
        }
        auto size = check(address, 0).size;
        auto moved = static_cast<__int128>(address.offset) + delta;
        if (moved < 0 || moved > static_cast<__int128>(size)) {
            fail(std::string(operation) + " leaves its allocation");
        }
        address.offset = static_cast<uint64_t>(moved);
        address.type = type;
        return address;
    }
    int64_t distance(Address to, Address from, TypeId element) {
        to = raw(std::move(to));
        from = raw(std::move(from));
        if (!to.region || to.region != from.region) {
            fail("raw.distance between pointers into different allocations");
        }
        auto bytes = static_cast<int64_t>(to.offset) - static_cast<int64_t>(from.offset);
        auto stride = static_cast<int64_t>(layout(element).size);
        if (bytes % stride) {
            fail("raw.distance is not a whole number of elements");
        }
        return bytes / stride;
    }
    Address offset(Address address, TypeId element, int64_t delta) {
        if (!address.root && !address.region && delta == 0) {
            return {};
        }
        address = raw(std::move(address));
        auto stride = layout(element).size;
        auto displacement = static_cast<__int128>(delta) * stride + address.offset;
        if (displacement < 0 || displacement > INT64_MAX) {
            fail("raw pointer offset overflow");
        }
        address.offset = static_cast<uint64_t>(displacement);
        address.type = element;
        check(address, 0);
        return address;
    }
    bool equal(Address left, Address right) {
        left = raw(std::move(left));
        right = raw(std::move(right));
        return left.region == right.region && left.offset == right.offset;
    }
    void fill(Address address, uint8_t byte, uint64_t count) {
        if (!count) {
            return;
        }
        address = raw(std::move(address));
        auto& region = check(address, count);
        observe(region, address, count, AccessWatch::Access::Write);
        std::fill_n(region.image.bytes.begin() + address.offset, count, Byte{byte, true, 0, {}});
    }
    void copy(Address target, Address source, uint64_t count, bool overlap) {
        if (!count) {
            return;
        }
        target = raw(std::move(target));
        source = raw(std::move(source));
        observe(check(source, count), source, count, AccessWatch::Access::Read);
        observe(check(target, count), target, count, AccessWatch::Access::Write);
        if (!overlap && target.region == source.region && target.offset < source.offset + count &&
            source.offset < target.offset + count) {
            fail("overlapping raw copy requires move_bytes");
        }
        const auto& bytes = regions_[slot(source.region)].image.bytes;
        std::vector<Byte> temporary(bytes.begin() + source.offset,
                                    bytes.begin() + source.offset + count);
        std::copy(temporary.begin(), temporary.end(),
                  regions_[slot(target.region)].image.bytes.begin() + target.offset);
    }
    Value union_value(TypeId type, uint32_t member, const Value& value) {
        Value result;
        auto size = layout(type).size;
        result.storage = new_image(size);
        encode(*result.storage, 0, module_.types.record(type).fields.at(member).type, value);
        return result;
    }
    void bitfield_store(ByteImage& image, uint64_t offset, cfg::CFieldLayout field,
                        uint64_t value) {
        for (unsigned bit = 0; bit < field.bit_width; ++bit) {
            auto index = field.bit_offset + bit;
            auto& byte = image.bytes.at(offset + index / 8);
            auto mask = uint8_t(1u << (index % 8));
            byte.value = (byte.value & ~mask) | ((value >> bit & 1) ? mask : 0);
            byte.initialized_bits |= mask;
            byte.initialized |= byte.initialized_bits == 255;
            byte.provenance.reset();
        }
    }
    Value c_read(Address address, TypeId type, CPlaceAccess access) {
        if (!access.field.bitfield) {
            return read(std::move(address), type, access.alignment < layout(type).alignment);
        }
        address = raw(std::move(address));
        auto field = access.field;
        auto count = (field.bit_offset + field.bit_width + 7) / 8;
        auto& region = check(address, count, 1);
        observe(region, address, count, AccessWatch::Access::Read);
        Value result;
        for (unsigned bit = 0; bit < field.bit_width; ++bit) {
            auto index = field.bit_offset + bit;
            const auto& byte = region.image.bytes.at(address.offset + index / 8);
            auto mask = uint8_t(1u << (index % 8));
            if (!byte.initialized && !(byte.initialized_bits & mask)) {
                fail("read of uninitialized C bitfield");
            }
            result.integer |= uint64_t(bool(byte.value & mask)) << bit;
        }
        auto scalar = module_.types.numeric(type);
        if (scalar.is_signed && field.bit_width < 64 &&
            (result.integer >> (field.bit_width - 1) & 1)) {
            result.integer |= ~((uint64_t(1) << field.bit_width) - 1);
        }
        result.integer &= scalar.bits == 64 ? UINT64_MAX : (uint64_t(1) << scalar.bits) - 1;
        return result;
    }
    void c_write(Address address, TypeId type, const Value& value, CPlaceAccess access) {
        if (!access.field.bitfield) {
            write(std::move(address), type, value, access.alignment < layout(type).alignment);
            return;
        }
        address = raw(std::move(address));
        auto field = access.field;
        auto count = (field.bit_offset + field.bit_width + 7) / 8;
        auto& region = check(address, count, 1);
        observe(region, address, count, AccessWatch::Access::Write);
        bitfield_store(region.image, address.offset, field, value.integer);
    }
    Value c_record_value(TypeId type, uint32_t member, const std::vector<Value>& values) {
        Value result;
        result.storage = new_image(layout(type).size);
        const auto& record = module_.types.record(type);
        for (size_t i = 0; i < values.size(); ++i) {
            const auto& field = record.fields.at(record.union_layout ? member : i);
            if (field.c_layout.bitfield) {
                bitfield_store(*result.storage, field.c_layout.offset, field.c_layout,
                               values[i].integer);
            } else {
                encode(*result.storage, field.c_layout.offset, field.type, values[i]);
            }
        }
        return result;
    }
    Value wrap(TypeId element, const Value* value, bool zeroed = false) {
        auto size = layout(element).size;
        if (size > budget) {
            exhausted("interpreter raw storage budget exceeded");
        }
        Value result;
        result.storage = new_image(size);
        if (value) {
            encode(*result.storage, 0, element, *value);
        } else if (zeroed) {
            std::fill(result.storage->bytes.begin(), result.storage->bytes.end(),
                      Byte{0, true, 0, {}});
        }
        return result;
    }
    Value unwrap(TypeId element, const Value& value) {
        return decode(*value.storage, 0, element);
    }
    Value empty(TypeId type) {
        auto zeroed = wrap(type, nullptr, true);
        return decode(*zeroed.storage, 0, type, true);
    }
    Address string(std::string_view text) {
        auto address = allocate(text.size() + 1, 1);
        if (!address.region) {
            exhausted("interpreter static string budget exceeded");
        }
        auto& region = regions_[slot(address.region)];
        auto& bytes = region.image.bytes;
        for (size_t i = 0; i < text.size(); ++i) {
            bytes[i] = {static_cast<uint8_t>(text[i]), true, 0, {}};
        }
        bytes[text.size()] = {0, true, 0, {}};
        region.allocation = false;
        region.literal = true;
        address.type = builtin(Builtin::U8);
        return address;
    }
};
} // namespace yugo::mir::interpreter_detail
#endif
