#ifndef YUGO_CFG_LAYOUT_H
#define YUGO_CFG_LAYOUT_H
#include "yugo/target_layout.h"
#include <algorithm>
#include <bit>
#include <cstdint>
#include <numeric>
#include <optional>
#include <unordered_map>
#include <vector>
namespace yugo::cfg {
using Layout = TypeLayout;
// Field indexes stay in declaration order; only offsets change. Native layouts sort
// stably by decreasing alignment, while representation contracts preserve order.
struct FieldPlacement {
    std::vector<uint64_t> offsets;
    std::vector<uint32_t> order;
    std::vector<uint32_t> positions;
};
// A two-case enum can reuse a non-null payload pointer: null represents its empty case.
inline constexpr bool pointer_niches = true;
struct EnumShape {
    enum class Kind : uint8_t {
        Tagged,
        Represented,
        Niche,       // The dataful case's payload at offset 0, its word at niche_offset null
                     // exactly for the empty case.
    };
    Kind kind = Kind::Tagged;
    uint64_t payload_offset = 0; // A @repr enum's payloads start at its end.
    uint64_t niche_offset = 0;
    uint32_t empty = 0, dataful = 0;
    bool operator==(const EnumShape&) const = default;
};
// One target-layout algorithm serves semantic reflection and executable MIR.
// A memo entry is installed before descent, rejecting inline cycles.
template <class Types, class TypeId> class LayoutQuery {
    Types& types_;
    const TargetDataLayout target_;
    const bool valid_;
    using Kind = decltype(types_[TypeId{}].kind);
    std::unordered_map<uint32_t, std::optional<Layout>> memo;
    std::unordered_map<uint32_t, std::optional<uint64_t>> niches_;
    // Installed with each record's or tuple's layout; node-based, so references stay valid.
    std::unordered_map<uint32_t, FieldPlacement> placements_;
    std::unordered_map<uint32_t, std::vector<uint64_t>> columns_;

    template <class Record> static bool packed_record(const Record& record) {
        if constexpr (requires { record.packed; }) {
            return record.packed && !record.c_layout.explicit_layout;
        } else {
            return false;
        }
    }
    static FieldPlacement declared_placement(size_t count) {
        FieldPlacement placement;
        placement.offsets.assign(count, 0);
        placement.order.resize(count);
        std::iota(placement.order.begin(), placement.order.end(), 0u);
        placement.positions = placement.order;
        return placement;
    }

  public:
    template <class Record> static bool keeps_declaration_order(const Record& record) {
        return record.declaration_order || record.repr_c || record.union_layout || record.simd ||
               record.transparent || record.c_layout.explicit_layout || packed_record(record);
    }
    LayoutQuery(Types& types, const TargetDataLayout& target)
        : types_(types), target_(target), valid_(target.valid()) {}
    std::optional<Layout> payload(TypeId id, unsigned depth = 0) {
        if (!valid_ || depth > 256 || !types_.valid(id) || types_[id].kind != Kind::Enum) {
            return {};
        }
        Layout result;
        for (const auto& variant : types_.enumeration(id).variants) {
            auto payload = layout(variant.payload, depth + 1);
            if (!payload) {
                return {};
            }
            result.size = std::max(result.size, payload->size);
            result.alignment = std::max(result.alignment, payload->alignment);
        }
        result.size = (result.size + result.alignment - 1) / result.alignment * result.alignment;
        if (result.size > target_.object_size_limit()) {
            return {};
        }
        return result;
    }
    std::optional<Layout> layout(TypeId id, unsigned depth = 0) {
        if (auto found = memo.find(id.value); found != memo.end()) {
            return found->second;
        }
        memo[id.value] = {};
        auto compute = [&]() -> std::optional<Layout> {
            if (!valid_ || !types_.valid(id) || depth > 256) {
                return {};
            }
            const auto& type = types_[id];
            if constexpr (requires { Kind::Coroutine; }) {
                if (type.kind == Kind::Coroutine) {
                    const auto& frame = types_.coroutine(id);
                    return frame.laid_out
                               ? std::optional<Layout>{Layout{frame.size, frame.alignment}}
                               : std::nullopt;
                }
            }
            if constexpr (requires { types_.record(id).coroutine; }) {
                // Semantic frames are opaque; only concrete MIR frames have a layout.
                if ((type.kind == Kind::Record) && types_.record(id).coroutine) {
                    return std::nullopt;
                }
            }
            switch (type.kind) {
            case Kind::Void:
                return Layout{0, 1};
            case Kind::Bool:
                return Layout{1, 1};
            case Kind::Char:
            case Kind::Integer:
            case Kind::Float: {
                auto bits = types_.numeric(id).bits;
                if (!IntegerWidths::supported(bits)) {
                    return {};
                }
                return type.kind == Kind::Float ? target_.floating(bits) : target_.integer(bits);
            }
            case Kind::Dynamic:
                return {};
            case Kind::Reference:
                return types_[types_.pointer(id).element].kind == Kind::Dynamic
                           ? target_.dynamic_reference()
                           : target_.data_pointer.storage();
            case Kind::Owner:
                return types_[types_.owner(id).element].kind == Kind::Dynamic
                           ? target_.dynamic_reference()
                           : target_.data_pointer.storage();
            case Kind::Pointer:
            case Kind::Guard:
                return target_.data_pointer.storage();
            case Kind::Function:
                return target_.function_pointer.storage();
            case Kind::String:
            case Kind::Span:
                return target_.span();
            case Kind::ManualStorage:
                return layout(types_.manual_storage(id).element, depth + 1);
            case Kind::Cell: {
                const auto cell = types_.cell(id);
                auto storage = layout(cell.element, depth + 1);
                // Atomic doublewords need natural alignment even where the C ABI
                // aligns an ordinary i64 to four bytes.
                if (storage && cell.atomic && storage->size == 8) {
                    storage->alignment = std::max(storage->alignment, 8u);
                }
                return storage;
            }
            case Kind::Array: {
                auto data = types_.array(id);
                auto count = [&] {
                    if constexpr (requires { data.count.value; }) {
                        return data.count.value;
                    } else {
                        return data.count;
                    }
                }();
                auto element = layout(data.element, depth + 1);
                if (!element || (element->size && count > INT64_MAX / element->size)) {
                    return {};
                }
                return Layout{element->size * count, element->alignment};
            }
            case Kind::Enum: {
                if (const auto& representation = types_.enumeration(id).representation;
                    representation) {
                    return layout(representation, depth + 1);
                }
                auto shape = enum_shape(id, depth + 1);
                if (!shape) {
                    return {};
                }
                if (shape->kind == EnumShape::Kind::Niche) {
                    return layout(types_.enumeration(id).variants[shape->dataful].payload,
                                  depth + 1);
                }
                auto payload = this->payload(id, depth + 1);
                if (!payload) {
                    return {};
                }
                uint32_t alignment = std::max(target_.integer(32).alignment, payload->alignment);
                uint64_t offset =
                    (4 + payload->alignment - 1) / payload->alignment * payload->alignment;
                if (payload->size > uint64_t(INT64_MAX) - offset - alignment) {
                    return {};
                }
                uint64_t size = offset + payload->size;
                return Layout{(size + alignment - 1) / alignment * alignment, alignment};
            }
            case Kind::Record:
            case Kind::Tuple: {
                const auto& foreign = types_.record(id).c_layout;
                if (foreign.opaque) {
                    return {};
                }
                if (foreign.explicit_layout) {
                    if (!foreign.alignment || !std::has_single_bit(foreign.alignment) ||
                        !foreign.natural_alignment ||
                        !std::has_single_bit(foreign.natural_alignment) ||
                        foreign.alignment > 65536 || foreign.natural_alignment > 65536 ||
                        foreign.size > UINT64_MAX / 8 || foreign.size % foreign.alignment) {
                        return {};
                    }
                    const auto& record = types_.record(id);
                    for (size_t i = 0; i < record.fields.size(); ++i) {
                        const auto& field = record.fields[i];
                        const auto& access = field.c_layout;
                        auto child = layout(field.type, depth + 1);
                        if (!child || access.offset > foreign.size ||
                            (access.flexible && (i + 1 != record.fields.size() ||
                                                 !foreign.flexible || child->size != 0))) {
                            return {};
                        }
                        auto width = access.bitfield
                                         ? (uint64_t(access.bit_offset) + access.bit_width + 7) / 8
                                         : child->size;
                        if (width > foreign.size - access.offset ||
                            (record.union_layout && access.offset != 0) ||
                            (!access.bitfield && (access.bit_offset || access.bit_width)) ||
                            (access.bitfield && (access.bit_offset >= 8 || !access.bit_width ||
                                                 access.bit_width > 64 || access.flexible ||
                                                 access.volatile_access))) {
                            return {};
                        }
                        if (access.bitfield) {
                            auto kind = types_[field.type].kind;
                            if ((kind != Kind::Integer && kind != Kind::Bool) ||
                                access.bit_width >
                                    (kind == Kind::Bool ? 1 : types_.numeric(field.type).bits)) {
                                return {};
                            }
                        }
                        if (!record.union_layout && i) {
                            const auto& previous = record.fields[i - 1];
                            auto prior = previous.c_layout;
                            auto end =
                                prior.offset * 8 +
                                (prior.bitfield ? uint64_t(prior.bit_offset) + prior.bit_width
                                                : layout(previous.type, depth + 1)->size * 8);
                            if (access.offset * 8 + access.bit_offset < end) {
                                return {};
                            }
                        }
                    }
                    auto placed = declared_placement(record.fields.size());
                    for (size_t i = 0; i < record.fields.size(); ++i) {
                        placed.offsets[i] = record.fields[i].c_layout.offset;
                    }
                    placements_[id.value] = std::move(placed);
                    return Layout{foreign.size, foreign.alignment};
                }
                if (type.kind == Kind::Record && types_.record(id).simd) {
                    // Vector size and alignment round the lane count up to a power of two.
                    // Symbolic counts have no layout.
                    const auto& fields = types_.record(id).fields;
                    if (fields.size() != 1 || types_[fields[0].type].kind != Kind::Array) {
                        return {};
                    }
                    auto data = types_.array(fields[0].type);
                    uint64_t count = [&] {
                        if constexpr (requires { data.count.value; }) {
                            return data.count.parameter ? 0 : data.count.value;
                        } else {
                            return data.count;
                        }
                    }();
                    auto lane = layout(data.element, depth + 1);
                    if (!lane || count > 64) {
                        return {};
                    }
                    placements_[id.value] = declared_placement(1);
                    if (count == 0) {
                        return Layout{0, lane->alignment};
                    }
                    auto size = std::bit_ceil(count) * lane->size;
                    return Layout{size, static_cast<uint32_t>(size)};
                }
                if constexpr (requires { types_.record(id).columns; }) {
                    if (types_.record(id).columns) {
                        return columns_layout(id, depth);
                    }
                }
                const auto& record = types_.record(id);
                bool packed = packed_record(record);
                auto count = record.fields.size();
                std::vector<Layout> children(count);
                for (size_t i = 0; i < count; ++i) {
                    auto child = layout(record.fields[i].type, depth + 1);
                    if (!child || child->size > uint64_t(INT64_MAX) - child->alignment) {
                        return {};
                    }
                    children[i] = *child;
                }
                auto placed = declared_placement(count);
                if (!keeps_declaration_order(record)) {
                    std::stable_sort(placed.order.begin(), placed.order.end(),
                                     [&](uint32_t left, uint32_t right) {
                                         return children[left].alignment >
                                                children[right].alignment;
                                     });
                    for (uint32_t position = 0; position < count; ++position) {
                        placed.positions[placed.order[position]] = position;
                    }
                }
                Layout result;
                for (auto i : placed.order) {
                    const auto& child = children[i];
                    if (result.size > uint64_t(INT64_MAX) - child.size - child.alignment) {
                        return {};
                    }
                    auto alignment = packed ? 1u : child.alignment;
                    result.alignment = std::max(result.alignment, alignment);
                    if (record.union_layout) {
                        result.size = std::max(result.size, child.size);
                    } else {
                        result.size = (result.size + alignment - 1) / alignment * alignment;
                        placed.offsets[i] = result.size;
                        result.size += child.size;
                    }
                }
                result.alignment = std::max(result.alignment, record.alignment);
                result.size =
                    (result.size + result.alignment - 1) / result.alignment * result.alignment;
                placements_[id.value] = std::move(placed);
                return result;
            }
            default:
                return {};
            }
        };
        auto result = compute();
        if (result && (result->size > target_.object_size_limit() || !result->alignment ||
                       !std::has_single_bit(result->alignment) || result->alignment > 65536 ||
                       result->size % result->alignment)) {
            result = std::nullopt;
        }
        memo[id.value] = result;
        return result;
    }
    // core.FixedColumns stores one column per field of T, with record alignment,
    // matching the MIR layout. Its semantic rows_ field has no single offset.
    std::optional<Layout> columns_layout(TypeId id, unsigned depth) {
        const auto& record = types_.record(id);
        if (record.fields.size() != 1 || types_[record.fields[0].type].kind != Kind::Array) {
            return {};
        }
        auto rows = types_.array(record.fields[0].type);
        uint64_t count = [&] {
            if constexpr (requires { rows.count.value; }) {
                return rows.count.parameter ? uint64_t(INT64_MAX) : rows.count.value;
            } else {
                return rows.count;
            }
        }();
        if (count == uint64_t(INT64_MAX) || types_[rows.element].kind != Kind::Record) {
            return {};
        }
        const auto& element = types_.record(rows.element);
        auto fields = element.fields.size();
        std::vector<Layout> columns(fields);
        for (size_t k = 0; k < fields; ++k) {
            auto child = layout(element.fields[k].type, depth + 1);
            if (!child || (child->size && count > uint64_t(INT64_MAX) / child->size)) {
                return {};
            }
            columns[k] = Layout{child->size * count, child->alignment};
        }
        std::vector<uint32_t> order(fields);
        std::iota(order.begin(), order.end(), 0u);
        std::stable_sort(order.begin(), order.end(), [&](uint32_t left, uint32_t right) {
            return columns[left].alignment > columns[right].alignment;
        });
        std::vector<uint64_t> offsets(fields, 0);
        Layout result;
        for (auto k : order) {
            const auto& column = columns[k];
            if (result.size > uint64_t(INT64_MAX) - column.size - column.alignment) {
                return {};
            }
            result.alignment = std::max(result.alignment, column.alignment);
            result.size =
                (result.size + column.alignment - 1) / column.alignment * column.alignment;
            offsets[k] = result.size;
            result.size += column.size;
        }
        result.size = (result.size + result.alignment - 1) / result.alignment * result.alignment;
        columns_[id.value] = std::move(offsets);
        placements_[id.value] = declared_placement(1);
        return result;
    }
    const FieldPlacement* placement(TypeId id, unsigned depth = 0) {
        if (!layout(id, depth) ||
            (types_[id].kind != Kind::Record && types_[id].kind != Kind::Tuple)) {
            return nullptr;
        }
        auto found = placements_.find(id.value);
        return found == placements_.end() ? nullptr : &found->second;
    }
    std::optional<uint64_t> field_offset(TypeId id, size_t index, unsigned depth = 0) {
        auto placed = placement(id, depth);
        if (!placed || index >= placed->offsets.size()) {
            return {};
        }
        return placed->offsets[index];
    }
    std::optional<uint64_t> payload_offset(TypeId id, unsigned depth = 0) {
        if (!layout(id, depth) || types_[id].kind != Kind::Enum) {
            return {};
        }
        auto shape = enum_shape(id, depth);
        return shape ? std::optional<uint64_t>{shape->payload_offset} : std::nullopt;
    }
    std::optional<EnumShape> enum_shape(TypeId id, unsigned depth = 0) {
        if (!valid_ || depth > 256 || !types_.valid(id) || types_[id].kind != Kind::Enum) {
            return {};
        }
        const auto& data = types_.enumeration(id);
        if (data.representation) {
            auto integer = layout(data.representation, depth + 1);
            if (!integer) {
                return {};
            }
            return EnumShape{EnumShape::Kind::Represented, integer->size};
        }
        if (pointer_niches && data.variants.size() == 2) {
            for (uint32_t empty = 0; empty < 2; ++empty) {
                auto dataful = 1 - empty;
                auto none = layout(data.variants[empty].payload, depth + 1);
                auto some = layout(data.variants[dataful].payload, depth + 1);
                if (!none || !some || none->size || none->alignment > some->alignment) {
                    continue;
                }
                if (auto offset = niche(data.variants[dataful].payload, depth + 1)) {
                    return EnumShape{EnumShape::Kind::Niche, 0, *offset, empty, dataful};
                }
            }
        }
        auto payload = this->payload(id, depth);
        if (!payload) {
            return {};
        }
        return EnumShape{EnumShape::Kind::Tagged,
                         (4 + payload->alignment - 1) / payload->alignment * payload->alignment};
    }
    std::optional<uint64_t> niche(TypeId id, unsigned depth = 0) {
        if (auto found = niches_.find(id.value); found != niches_.end()) {
            return found->second;
        }
        niches_[id.value] = {};
        auto compute = [&]() -> std::optional<uint64_t> {
            if (!valid_ || depth > 256 || !types_.valid(id) || !layout(id, depth)) {
                return {};
            }
            switch (types_[id].kind) {
            case Kind::Owner:
            case Kind::Reference:
                return 0;
            case Kind::Guard: {
                // A pinning guard (a scoped thread or pending GPU work) is never optional.
                using GuardKind = decltype(types_.guard(id).kind);
                auto kind = types_.guard(id).kind;
                if (kind == GuardKind::ScopedThread || kind == GuardKind::GpuPending) {
                    return {};
                }
                return 0;
            }
            case Kind::Array: {
                auto data = types_.array(id);
                auto count = [&] {
                    if constexpr (requires { data.count.value; }) {
                        return data.count.value;
                    } else {
                        return data.count;
                    }
                }();
                return count ? niche(data.element, depth + 1) : std::nullopt;
            }
            case Kind::Record:
            case Kind::Tuple: {
                const auto& record = types_.record(id);
                if (record.union_layout || record.repr_c || record.simd ||
                    record.c_layout.explicit_layout || packed_record(record)) {
                    return {};
                }
                if constexpr (requires { record.columns; }) {
                    if (record.columns) {
                        auto rows = types_.array(record.fields[0].type);
                        const auto& element = types_.record(rows.element);
                        const auto& offsets = columns_.at(id.value);
                        if (rows.count.value == 0) {
                            return {};
                        }
                        for (size_t k = 0; k < element.fields.size(); ++k) {
                            if (auto inner = niche(element.fields[k].type, depth + 1)) {
                                return offsets[k] + *inner;
                            }
                        }
                        return {};
                    }
                }
                for (size_t i = 0; i < record.fields.size(); ++i) {
                    if (auto inner = niche(record.fields[i].type, depth + 1)) {
                        auto offset = field_offset(id, i, depth);
                        return offset ? std::optional<uint64_t>{*offset + *inner} : std::nullopt;
                    }
                }
                return {};
            }
            default:
                return {};
            }
        };
        auto result = compute();
        niches_[id.value] = result;
        return result;
    }
};
}
#endif
