#include "collect.h"
#include "yugo/cfg/c_abi.h"
#include "yugo/cfg/layout.h"
#include <bit>
#include <unordered_set>

namespace yugo::detail {
void Collector::c_variadic_argument(NodeId argument) {
    auto value = node(argument).operand();
    auto type = expression(value);
    if (node(argument).name) {
        error(argument, "E0806", "C variadic arguments are unlabeled");
    }
    if (!type) {
        return;
    }
    if (type == builtin(mir::Builtin::Void) || sem_.types[type].kind == sem::TypeKind::Array ||
        !cfg::c_compatible(sem_.types, type)) {
        error(value, "E0806",
              "a C variadic argument requires a C scalar, typed pointer, or complete C record");
    }
    require_owned(value);
}
void Collector::c_value_access(NodeId id) {
    if (!id || !info(id).type || !info(id).place) {
        return;
    }
    auto kind = sem_.types[info(id).type].kind;
    if (kind != sem::TypeKind::Record && kind != sem::TypeKind::Tuple &&
        kind != sem::TypeKind::Array) {
        return;
    }
    bool volatile_access = false;
    auto current = id;
    for (unsigned depth = 0; current && depth < 256; ++depth) {
        auto syntax = node(current);
        if (info(current).resolution == sem::Resolution::Global) {
            volatile_access |= sem_.globals[info(current).target].volatile_access;
            break;
        }
        if (info(current).resolution == sem::Resolution::Field) {
            const auto& record = sem_.types.record(info(syntax.base()).type);
            volatile_access |= record.fields[info(current).target].c_layout.volatile_access;
            current = syntax.base();
        } else if (info(current).resolution == sem::Resolution::Pointer) {
            auto base = syntax.kind == NodeKind::Unary ? syntax.operand() : syntax.base();
            volatile_access |= sem_.types.pointer(info(base).type).volatile_access;
            break;
        } else if (syntax.kind == NodeKind::Index) {
            current = syntax.base();
        } else {
            break;
        }
    }
    if (volatile_access) {
        error(id, "E0804",
              "volatile aggregate copies require a C helper; access individual scalar fields "
              "instead");
    }
}
bool Collector::c_addressable(NodeId id) {
    // A typed address promises the pointee's natural alignment. Imported field
    // access can use byte alignment, but that promise cannot escape as a reference.
    auto current = id;
    unsigned depth = 0;
    while (current && depth++ < 256) {
        auto syntax = node(current);
        if (info(current).resolution == sem::Resolution::Field) {
            auto parent = info(syntax.base()).type;
            const auto& record = sem_.types.record(parent);
            const auto& field = record.fields[info(current).target];
            if (record.c_layout.explicit_layout) {
                auto layout =
                    cfg::LayoutQuery<sem::Types, sem::TypeId>(sem_.types, c_.module.target.layout)
                        .layout(field.type);
                if (field.c_layout.bitfield || field.c_layout.volatile_access ||
                    (layout && (record.c_layout.alignment < layout->alignment ||
                                field.c_layout.offset % layout->alignment))) {
                    error(id, "E0804",
                          "a C bitfield or underaligned field cannot be borrowed or addressed; use "
                          "field access or an explicit unaligned raw operation");
                    return false;
                }
            }
            current = syntax.base();
        } else if (info(current).resolution == sem::Resolution::Pointer) {
            auto base = syntax.kind == NodeKind::Unary ? syntax.operand() : syntax.base();
            if (sem_.types.pointer(info(base).type).volatile_access) {
                error(id, "E0804",
                      "volatile C storage cannot form an unqualified address or reference");
                return false;
            }
            break;
        } else if (info(current).resolution == sem::Resolution::Global &&
                   sem_.globals[info(current).target].volatile_access) {
            error(id, "E0804",
                  "volatile C storage cannot form an unqualified address or reference");
            return false;
        } else if (syntax.kind == NodeKind::Index) {
            current = syntax.base();
        } else {
            break;
        }
    }
    return true;
}
void Collector::c_record_attributes(NodeId declaration, sem::TypeId type) {
    auto& record = sem_.types.record(type);
    auto number = [&](NodeId argument, uint64_t& output) {
        auto value = node(argument).operand();
        if (node(value).kind != NodeKind::Integer) {
            error(argument, "E0803", "C layout metadata requires unsigned integer literals");
            return false;
        }
        bool valid = false;
        output = magnitude(value, valid);
        return valid;
    };
    bool layout_seen = false, opaque_seen = false;
    for (auto attribute : c_.ast.children(node(declaration).attributes)) {
        auto spelling = name(node(attribute).name);
        if (spelling == "c_opaque") {
            if (opaque_seen || c_.ast.children(attribute).size() || !record.fields.empty() ||
                record.declared_destructor || node(declaration).generics.count || record.scoped) {
                error(attribute, "E0803",
                      "@c_opaque requires an empty nongeneric declaration without deinit");
            }
            opaque_seen = true;
            record.c_layout.opaque = true;
        } else if (spelling == "c_layout") {
            if (layout_seen || !record.repr_c || node(declaration).generics.count) {
                error(attribute, "E0803", "use one @c_layout on a concrete @repr(\"C\") record");
            }
            layout_seen = true;
            record.c_layout.explicit_layout = true;
            std::unordered_set<std::string> seen;
            for (auto argument : c_.ast.children(attribute)) {
                auto key = name(node(argument).name);
                uint64_t value = 0;
                if (!seen.insert(key).second || !number(argument, value)) {
                    error(argument, "E0803", "duplicate or invalid C layout argument");
                    continue;
                }
                if (key == "size") {
                    record.c_layout.size = value;
                } else if ((key == "alignment" || key == "natural_alignment") && value <= 65536 &&
                           std::has_single_bit(value)) {
                    (key == "alignment" ? record.c_layout.alignment
                                        : record.c_layout.natural_alignment) = uint32_t(value);
                } else {
                    error(argument, "E0803",
                          "expected size, alignment or natural_alignment; alignment must be a "
                          "power of two up to 65536");
                }
            }
            if (!seen.contains("size") || !seen.contains("alignment")) {
                error(attribute, "E0803", "@c_layout requires size and alignment");
            }
            if (!seen.contains("natural_alignment")) {
                record.c_layout.natural_alignment = record.c_layout.alignment;
            }
        }
    }
    if (opaque_seen && layout_seen) {
        error(declaration, "E0803", "an opaque C type cannot have a storage layout");
    }
    size_t index = 0;
    for (auto member : c_.ast.children(declaration)) {
        if (node(member).kind != NodeKind::Field || index >= record.fields.size()) {
            continue;
        }
        auto& field = record.fields[index++];
        bool seen = false;
        for (auto attribute : c_.ast.children(node(member).attributes)) {
            auto spelling = name(node(attribute).name);
            if (spelling != "c_field" && spelling != "c_bitfield" && spelling != "c_tail") {
                continue;
            }
            if (seen || !layout_seen) {
                error(attribute, "E0803",
                      "one C field layout requires an explicitly laid out record");
            }
            seen = true;
            auto& access = field.c_layout;
            access.bitfield = spelling == "c_bitfield";
            access.flexible = spelling == "c_tail";
            record.c_layout.flexible |= access.flexible;
            std::unordered_set<std::string> keys;
            for (auto argument : c_.ast.children(attribute)) {
                auto key = name(node(argument).name);
                uint64_t value = 0;
                if (!keys.insert(key).second || !number(argument, value)) {
                    error(argument, "E0803", "duplicate or invalid C field layout argument");
                    continue;
                }
                if (key == "offset") {
                    access.offset = value;
                } else if (key == "bit" && access.bitfield && value < 8) {
                    access.bit_offset = uint8_t(value);
                } else if (key == "width" && access.bitfield && value <= 64) {
                    access.bit_width = uint8_t(value);
                } else if (key == "volatile" && value <= 1) {
                    access.volatile_access = value;
                } else {
                    error(argument, "E0803", "invalid C field layout argument");
                }
            }
            if (!keys.contains("offset") || (access.bitfield && !keys.contains("width"))) {
                error(attribute, "E0803",
                      "C fields require an offset and bitfields require a width");
            }
            if (access.bitfield &&
                (!sem_.types.integer(field.type) && field.type != builtin(mir::Builtin::Bool))) {
                error(attribute, "E0803",
                      "a C bitfield requires an integer or Bool representation");
            }
            if (access.flexible && (sem_.types[field.type].kind != sem::TypeKind::Array ||
                                    sem_.types.array(field.type).count.value != 0)) {
                error(attribute, "E0803",
                      "a C flexible tail requires a zero-length array representation");
            }
        }
        if (layout_seen && !seen) {
            error(member, "E0803", "every imported C field requires explicit layout metadata");
        }
    }
}
}
