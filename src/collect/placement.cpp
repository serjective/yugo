#include "collect.h"

namespace yugo::detail {

bool Collector::placement_attribute(NodeId attribute, cfg::Placement& placement,
                                    std::vector<std::string>& seen) {
    auto spelling = name(node(attribute).name);
    if (spelling != "section" && spelling != "align" && spelling != "weak" && spelling != "used" &&
        spelling != "retain") {
        return false;
    }
    if (std::find(seen.begin(), seen.end(), spelling) != seen.end()) {
        error(attribute, "E0844", "@" + spelling + " is given more than once");
        return true;
    }
    seen.push_back(spelling);
    auto arguments = c_.ast.children(attribute);
    if (spelling == "weak" || spelling == "used" || spelling == "retain") {
        if (!arguments.empty()) {
            error(attribute, "E0844", "@" + spelling + " takes no arguments");
        }
        (spelling == "weak" ? placement.weak : placement.used) = true;
        placement.retained |= spelling == "retain";
        return true;
    }
    auto operand =
        arguments.size() == 1 && !node(arguments[0]).name ? node(arguments[0]).operand() : NodeId{};
    if (spelling == "section") {
        if (!operand || node(operand).kind != NodeKind::String) {
            error(attribute, "E0844", "@section takes one section name string");
            return true;
        }
        auto section = name(node(operand).name);
        if (!cfg::valid_section_name(section)) {
            error(operand, "E0844",
                  "a section name is 1 to 255 of the characters A-Z a-z 0-9 _ . $ -");
        } else if (c_.module.target.os == OperatingSystem::Windows) {
            error(attribute, "E0844",
                  "@section supports ELF targets; COFF sections are unsupported");
        } else if (c_.module.target.os == OperatingSystem::MacOS) {
            error(attribute, "E0844",
                  "@section supports ELF targets; Mach-O section specifiers are unsupported");
        } else {
            placement.section = section;
        }
        return true;
    }
    bool valid = false;
    uint64_t alignment = 0;
    if (operand && node(operand).kind == NodeKind::Integer) {
        alignment = magnitude(operand, valid);
    }
    // It raises alignment (the natural one still applies); 64 KiB is the largest arm64 page.
    if (!valid || alignment == 0 || (alignment & (alignment - 1)) || alignment > 65536) {
        error(operand ? operand : attribute, "E0844",
              "@align takes a power of two from 1 to 65536");
    } else {
        placement.alignment = static_cast<uint32_t>(alignment);
    }
    return true;
}

void Collector::container_of(NodeId id, sem::TypeId outer, sem::TypeId element, NodeId field) {
    if (!outer || !element) {
        return;
    }
    if (sem_.types[outer].kind != sem::TypeKind::Record || node(field).kind != NodeKind::String) {
        error(id, "E0283",
              "container_of requires a known struct or union type and a literal field name");
        return;
    }
    const auto& fields = sem_.types.record(outer).fields;
    for (uint32_t i = 0; i < fields.size(); ++i) {
        if (fields[i].name != name(node(field).name)) {
            continue;
        }
        check_field_access(outer, i, field);
        info(id).integer = i;
        if (fields[i].c_layout.bitfield) {
            error(field, "E0283", "container_of cannot name a bitfield, which has no address");
        } else if (fields[i].type != element) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0845",
                                 "container_of's pointer is to '" + type_name(element) +
                                     "', but field '" + fields[i].name + "' of '" +
                                     type_name(outer) + "' is '" + type_name(fields[i].type) + "'",
                                 node(id).span,
                                 {{fields[i].span, "field declared here"}},
                                 {},
                                 {}});
        }
        return;
    }
    error(field, "E0283", "container_of names no stored field of this type");
}
}
