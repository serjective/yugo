#include "collect.h"
#include "yugo/cfg/layout.h"

namespace yugo::detail {
namespace {
constexpr std::pair<std::string_view, mir::Builtin> integer_representations[] = {
    {"u8", mir::Builtin::U8},   {"u16", mir::Builtin::U16}, {"u32", mir::Builtin::U32},
    {"u64", mir::Builtin::U64}, {"i8", mir::Builtin::I8},   {"i16", mir::Builtin::I16},
    {"i32", mir::Builtin::I32}, {"i64", mir::Builtin::I64}};
sem::TypeId integer_representation(std::string_view spelling) {
    for (auto [name, type] : integer_representations) {
        if (name == spelling) {
            return sem::builtin(type);
        }
    }
    return {};
}
}

std::string Collector::representation_word(NodeId argument) const {
    const auto& syntax = node(argument);
    const auto& value = node(syntax.operand());
    return !syntax.name && value.kind == NodeKind::Name ? name(value.name) : std::string{};
}

NodeId Collector::duplicate_representation(NodeId attribute, NodeId& seen) {
    if (!seen) {
        seen = attribute;
        return {};
    }
    c_.diagnostics.emit({Severity::Error,
                         "E0846",
                         "a declaration takes one @repr",
                         node(attribute).span,
                         {{node(seen).span, "first given here"}},
                         {},
                         {}});
    return seen;
}

void Collector::record_representation(NodeId id, sem::TypeId type) {
    auto& record = sem_.types.record(type);
    const auto syntax = node(id);
    NodeId seen;
    std::vector<std::string> placement_seen;
    for (auto attribute : c_.ast.children(syntax.attributes)) {
        auto spelling = name(node(attribute).name);
        if (spelling == "align") {
            cfg::Placement placement;
            placement_attribute(attribute, placement, placement_seen);
            record.alignment = placement.alignment;
            continue;
        }
        if (spelling != "repr" || duplicate_representation(attribute, seen)) {
            continue;
        }
        auto arguments = c_.ast.children(attribute);
        auto first = arguments.empty() ? Node{} : node(node(arguments[0]).operand());
        bool c = !arguments.empty() && !node(arguments[0]).name && first.kind == NodeKind::String &&
                 name(first.name) == "C";
        if (c && arguments.size() == 1) {
            record.repr_c = true;
        } else if (c && arguments.size() == 2 && representation_word(arguments[1]) == "packed") {
            record.repr_c = record.packed = true;
        } else if (arguments.size() == 1 && representation_word(arguments[0]) == "transparent") {
            record.transparent = true;
        } else if (arguments.size() == 1 && representation_word(arguments[0]) == "ordered") {
            if (syntax.marks & UnionLayout) {
                error(attribute, "E0846",
                      "@repr(ordered) applies to structs: a union's members all start at 0");
            } else {
                record.repr_ordered = record.declaration_order = true;
            }
        } else if (arguments.size() == 1 &&
                   integer_representation(representation_word(arguments[0]))) {
            error(attribute, "E0846", "integer representations apply to enums without payloads");
        } else if (arguments.size() == 1 && representation_word(arguments[0]) == "packed") {
            error(attribute, "E0846",
                  "packed records have the C layout: write @repr(\"C\", packed)");
        } else {
            error(attribute, "E0846",
                  "a struct's @repr is \"C\", (\"C\", packed), transparent or ordered");
        }
    }
    if (record.transparent || record.packed || record.alignment) {
        represented_.emplace_back(id, type);
    }
}

void Collector::enum_representation(NodeId id, sem::TypeId type) {
    NodeId seen;
    for (auto attribute : c_.ast.children(node(id).attributes)) {
        if (name(node(attribute).name) != "repr" || duplicate_representation(attribute, seen)) {
            continue;
        }
        auto arguments = c_.ast.children(attribute);
        auto representation = arguments.size() == 1
                                  ? integer_representation(representation_word(arguments[0]))
                                  : sem::TypeId{};
        if (!representation) {
            error(attribute, "E0846",
                  arguments.size() == 1 && representation_word(arguments[0]) == "ordered"
                      ? "@repr(ordered) applies to structs; an enum's @repr is an integer type"
                      : "an enum's @repr is an integer type: u8, u16, u32, u64, i8, i16, i32 or "
                        "i64");
            continue;
        }
        sem_.types.enumeration(type).representation = representation;
        enum_representations_[type.value] = arguments[0];
    }
}

bool Collector::check_validity_marker(const ValidityMarker& marker) {
    auto type = marker.type;
    auto spelling = marker.any_bits ? "AnyBitsValid" : "ZeroValid";
    auto declared = node(marker.syntax).span;
    if (sem_.types[type].kind == sem::TypeKind::Enum) {
        const auto& data = sem_.types.enumeration(type);
        if (marker.any_bits) {
            error(marker.syntax, "E0846",
                  "enums are never AnyBitsValid: most bit patterns are no case; convert bits "
                  "with from_raw_value");
            return false;
        }
        if (!sem_.types.zero_valid(type)) {
            error(marker.syntax, "E0846",
                  data.representation
                      ? "'" + type_name(type) + "' declares ZeroValid, but no case has raw value 0"
                      : "'" + type_name(type) +
                            "' declares ZeroValid, but its first case's payload is not ZeroValid");
            return false;
        }
        return true;
    }
    const auto& record = sem_.types.record(type);
    // Destructors are signed after this check, so a declared deinit counts here.
    if (marker.any_bits && (record.declared_destructor || !sem_.types.bitwise_copyable(type))) {
        error(marker.syntax, "E0846",
              "AnyBitsValid types are BitwiseCopyable: '" + type_name(type) +
                  "' is noncopyable, scoped or has cleanup");
        return false;
    }
    for (const auto& field : record.fields) {
        bool valid = marker.any_bits ? sem_.types.any_bits_valid(field.type)
                                     : sem_.types.zero_valid(field.type);
        if (valid) {
            continue;
        }
        c_.diagnostics.emit(
            {Severity::Error,
             "E0846",
             "'" + type_name(type) + "' declares " + spelling + ", but field '" + field.name +
                 "' of type '" + type_name(field.type) + "' is not " + spelling,
             field.span,
             {{declared, "declared here"}},
             {marker.any_bits
                  ? "AnyBitsValid fields are integers, floats, and arrays, tuples and records of "
                    "them; Bool, Char, enums and pointers have invalid bit patterns"
                  : "ZeroValid fields are numbers, Bool, Char, raw pointers, enums whose first "
                    "case is ZeroValid (Optional), and arrays, tuples and records of them"},
             {}});
        return false;
    }
    return true;
}

void Collector::check_representations() {
    for (const auto& marker : validity_markers_) {
        if (!check_validity_marker(marker) &&
            sem_.types[marker.type].kind == sem::TypeKind::Record) {
            auto& record = sem_.types.record(marker.type);
            (marker.any_bits ? record.any_bits_valid : record.zero_valid) = false;
        }
    }
    for (auto [syntax_id, type] : enums_) {
        auto& data = sem_.types.enumeration(type);
        if (data.representation && data.raw_values.size() != data.variants.size()) {
            data.representation = {};
            data.raw_values.clear();
        }
    }
    cfg::LayoutQuery<sem::Types, sem::TypeId> layouts(sem_.types, c_.module.target.layout);
    struct Packed {
        sem::TypeId type;
        cfg::CRecordLayout layout;
        std::vector<uint64_t> offsets;
    };
    std::vector<Packed> packed;
    for (auto [id, type] : represented_) {
        const auto syntax = node(id);
        // Layout queries may expand generic field types, which grows the type table: the
        // record is fetched again after each.
        auto layout = layouts.layout(type);
        auto& record = sem_.types.record(type);
        if (record.alignment && (record.transparent || record.c_layout.explicit_layout ||
                                 record.simd || record.matrix)) {
            error(id, "E0846",
                  record.transparent ? "a transparent struct has its field's alignment"
                                     : "@align applies to plain struct and union layouts");
            record.alignment = 0;
        }
        if (record.transparent) {
            if ((syntax.marks & UnionLayout) || record.fields.size() != 1) {
                error(id, "E0846",
                      (syntax.marks & UnionLayout)
                          ? "a transparent wrapper is a struct, not a union"
                          : "a transparent struct has exactly one stored field, not " +
                                std::to_string(record.fields.size()));
                record.transparent = false;
            } else if (syntax.generics.count) {
                error(id, "E0846", "transparent structs are nongeneric");
                record.transparent = false;
            }
        }
        if (!record.packed) {
            continue;
        }
        if (record.c_layout.explicit_layout || record.c_layout.opaque) {
            error(id, "E0846", "an imported C layout is already explicit; it cannot be packed");
            record.packed = false;
            continue;
        }
        if (!layout) {
            record.packed = false;
            continue;
        }
        Packed entry{type, {}, {}};
        bool union_layout = record.union_layout;
        uint64_t offset = 0;
        for (size_t i = 0; i < sem_.types.record(type).fields.size(); ++i) {
            entry.offsets.push_back(union_layout ? 0 : offset);
            offset += layouts.layout(sem_.types.record(type).fields[i].type)->size;
        }
        entry.layout.explicit_layout = true;
        entry.layout.size = layout->size;
        entry.layout.alignment = layout->alignment;
        entry.layout.natural_alignment = 1;
        packed.push_back(std::move(entry));
    }
    // Every packed layout is computed before any is installed, so nested packed records
    // see one consistent query.
    for (auto& entry : packed) {
        auto& record = sem_.types.record(entry.type);
        record.c_layout = entry.layout;
        record.alignment = 0;
        for (size_t i = 0; i < record.fields.size(); ++i) {
            record.fields[i].c_layout.offset = entry.offsets[i];
        }
    }
}
}
