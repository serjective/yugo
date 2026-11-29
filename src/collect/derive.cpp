#include "collect.h"
#include <algorithm>
#include <array>

namespace yugo::detail {
namespace {
constexpr std::array derivable_names{"core.Equatable", "core.Hashable", "core.Comparable",
                                     "core.Format"};
constexpr std::array comparable_keys{
    std::pair{mir::Builtin::I8, "i8"},        std::pair{mir::Builtin::I16, "i16"},
    std::pair{mir::Builtin::I32, "i32"},      std::pair{mir::Builtin::I64, "int"},
    std::pair{mir::Builtin::U8, "u8"},        std::pair{mir::Builtin::U16, "u16"},
    std::pair{mir::Builtin::U32, "u32"},      std::pair{mir::Builtin::U64, "uint"},
    std::pair{mir::Builtin::Bool, "bool"},    std::pair{mir::Builtin::Char, "char"},
    std::pair{mir::Builtin::String, "string"}};
}

bool Collector::derivable_protocol(sem::ProtocolId protocol) {
    return std::any_of(derivable_names.begin(), derivable_names.end(), [&](const char* spelling) {
        auto found = protocol_names_.find(spelling);
        return found != protocol_names_.end() && found->second == protocol;
    });
}

bool Collector::derivable(sem::TypeId type, sem::ProtocolId protocol, unsigned depth) {
    if (!type || depth > 32) {
        return false;
    }
    if (sem_.types.conforms(type, protocol)) {
        return true;
    }
    switch (sem_.types[type].kind) {
    case sem::TypeKind::Tuple: {
        auto fields = sem_.types.record(type).fields;
        return std::all_of(fields.begin(), fields.end(), [&](const sem::Field& field) {
            return derivable(field.type, protocol, depth + 1);
        });
    }
    case sem::TypeKind::Array:
        return derivable(sem_.types.array(type).element, protocol, depth + 1);
    case sem::TypeKind::Enum: {
        auto enumeration = sem_.types.enumeration(type);
        if (enumeration.family == mir::EnumFamily::User) {
            return false;
        }
        return std::all_of(enumeration.variants.begin(), enumeration.variants.end(),
                           [&](const sem::Variant& variant) {
                               return derivable(variant.payload, protocol, depth + 1);
                           });
    }
    default:
        return false;
    }
}

// A derived default may read the private fields of the type it is expanded for.
bool Collector::derived_access(sem::TypeId type) {
    if (!function_) {
        return false;
    }
    const auto& function = sem_.functions[function_.value];
    if (!function.default_owner || !derivable_protocol(function.default_owner) ||
        function.parameters.empty()) {
        return false;
    }
    auto self = function.parameters.front().type;
    auto definition = [&](sem::TypeId t) {
        return sem_.types[t].definition ? sem_.types[t].definition : t;
    };
    return self && type && definition(self) == definition(type);
}

void Collector::check_derived(NodeId declaration, sem::TypeId self,
                              const std::vector<sem::ProtocolId>& derived,
                              const std::vector<std::string>& methods, NodeId extension) {
    if (derived.empty()) {
        return;
    }
    auto type = sem_.types[self].definition ? sem_.types[self].definition : self;
    auto conformance_span = [&](sem::ProtocolId protocol) {
        auto list = extension ? node(extension).annotation() : node(declaration).annotation();
        for (auto base : c_.ast.children(list)) {
            auto found = protocol_names_.find(lookup_key(name(node(base).name), base));
            if (found == protocol_names_.end()) {
                continue;
            }
            const auto& closure = sem_.types.protocol_closure[found->second.value];
            if (found->second == protocol ||
                std::find(closure.begin(), closure.end(), protocol) != closure.end()) {
                return node(base).span;
            }
        }
        return node(extension ? extension : declaration).span;
    };
    auto protocol_name = [&](sem::ProtocolId protocol) {
        return name(node(sem_.protocols[protocol.value].syntax).name);
    };
    auto report = [&](SourceSpan span, sem::TypeId component, sem::ProtocolId protocol) {
        std::vector<std::string> notes;
        auto kind = sem_.types[component].kind;
        if (sem_.types.structural(component)) {
            notes = structural_notes(component, protocol);
        } else if (kind == sem::TypeKind::Parameter) {
            notes.push_back(
                extension
                    ? "add '" + type_name(component) + ": core." + protocol_name(protocol) +
                          "' to the extension's where clause"
                    : "require '" + type_name(component) + ": core." + protocol_name(protocol) +
                          "' on the type parameter, or declare the conformance "
                          "in an extension 'where " +
                          type_name(component) + ": core." + protocol_name(protocol) + "'");
        } else if (sem_.types.floating(component) && protocol_name(protocol) != "Format") {
            notes.push_back("floating values have no " + protocol_name(protocol) +
                            " conformance because NaN is not equal to itself");
        } else {
            notes.push_back("declare the conformance on '" + type_name(component) +
                            "', or implement the requirement by hand");
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0229",
                             "cannot derive " + protocol_name(protocol) + " for '" +
                                 type_name(type) + "': '" + type_name(component) + "' is not " +
                                 protocol_name(protocol),
                             span,
                             {{conformance_span(protocol), "derived through this conformance"}},
                             std::move(notes),
                             {}});
    };
    std::vector<SourceSpan> field_spans;
    for (auto member : c_.ast.children(declaration)) {
        if (node(member).kind == NodeKind::Field) {
            auto annotation = node(member).annotation();
            field_spans.push_back(annotation ? joined(node(member).span, node(annotation).span)
                                             : node(member).span);
        }
    }
    // Refined protocols first (Hashable before Equatable); each component is reported
    // once, for the most refined protocol it fails.
    auto ordered = derived;
    std::stable_sort(ordered.begin(), ordered.end(), [&](sem::ProtocolId a, sem::ProtocolId b) {
        return sem_.types.protocol_closure[a.value].size() >
               sem_.types.protocol_closure[b.value].size();
    });
    std::vector<bool> reported;
    auto once = [&](size_t component) {
        if (reported.size() <= component) {
            reported.resize(component + 1);
        }
        bool first = !reported[component];
        reported[component] = true;
        return first;
    };
    const auto& metadata = sem_.types[type];
    for (auto protocol : ordered) {
        if (metadata.kind == sem::TypeKind::Record) {
            if (sem_.types.record(type).union_layout) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0229",
                                     "a union cannot derive " + protocol_name(protocol),
                                     node(declaration).span,
                                     {{conformance_span(protocol), "requested here"}},
                                     {"implement the requirement by hand"},
                                     {}});
                continue;
            }
            const auto fields = sem_.types.record(self).fields;
            for (size_t i = 0; i < fields.size(); ++i) {
                if (!derivable(fields[i].type, protocol, 0) && once(i)) {
                    report(i < field_spans.size() ? field_spans[i] : fields[i].span, fields[i].type,
                           protocol);
                }
            }
        } else if (metadata.kind == sem::TypeKind::Enum) {
            const auto variants = sem_.types.enumeration(self).variants;
            for (size_t v = 0; v < variants.size(); ++v) {
                for (const auto& field : sem_.types.record(variants[v].payload).fields) {
                    if (!derivable(field.type, protocol, 0) && once(v)) {
                        report(variants[v].span, field.type, protocol);
                    }
                }
            }
        }
    }
    // A hand-written equals with a derived hash (or the reverse) could hash equal
    // values differently.
    bool equals = std::find(methods.begin(), methods.end(), "equals") != methods.end();
    bool hash = std::find(methods.begin(), methods.end(), "hash_into") != methods.end();
    if (equals != hash) {
        auto hashable = protocol_names_.find("core.Hashable");
        if (hashable != protocol_names_.end() && sem_.types.conforms(self, hashable->second)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0229",
                 std::string("'") + type_name(type) + "' derives " +
                     (hash ? "hash_into but implements equals" : "equals but implements hash_into"),
                 node(declaration).span,
                 {{conformance_span(hashable->second), "Hashable is declared here"}},
                 {"derive both, or implement both so equal values hash equally"},
                 {}});
        }
    }
}

void Collector::declare_structural_conformances() {
    for (const char* spelling : derivable_names) {
        if (auto found = protocol_names_.find(spelling); found != protocol_names_.end()) {
            sem_.types.structural_protocols.push_back(found->second);
        }
    }
}
std::vector<std::string> Collector::structural_notes(sem::TypeId tuple, sem::ProtocolId protocol) {
    const auto& metadata = sem_.types[tuple];
    auto family = metadata.kind == sem::TypeKind::Enum
                      ? std::get<sem::EnumType>(metadata.data).family
                      : mir::EnumFamily::User;
    std::string plural = metadata.kind == sem::TypeKind::Array ? "fixed arrays"
                         : family == mir::EnumFamily::Optional ? "optionals"
                         : family == mir::EnumFamily::Result   ? "results"
                                                               : "tuples";
    std::string components = metadata.kind == sem::TypeKind::Array ? "its element is"
                             : family == mir::EnumFamily::Optional ? "its payload is"
                             : family == mir::EnumFamily::Result   ? "both payloads are"
                                                                   : "every element is";
    if (!sem_.types.structural_protocol(protocol)) {
        return {plural +
                " conform only to core.Equatable, core.Hashable, core.Comparable and "
                "core.Format, when " +
                (plural == "tuples" ? std::string("every element does")
                                    : components.substr(0, components.size() - 3) + " do" +
                                          (components.ends_with(" are") ? "" : "es"))};
    }
    auto element = sem_.types.structural_failure(tuple, protocol);
    if (!element) {
        return {};
    }
    auto protocol_name = name(node(sem_.protocols[protocol.value].syntax).name);
    std::vector<std::string> notes{"'" + type_name(tuple) + "' is " + protocol_name +
                                   " only when " + components + "; '" + type_name(element) +
                                   "' does not conform to core." + protocol_name};
    auto kind = sem_.types[element].kind;
    if (kind == sem::TypeKind::Parameter) {
        notes.push_back("add '" + type_name(element) + ": core." + protocol_name +
                        "' to its generic parameter");
    } else if (sem_.types.floating(element) && protocol_name != "Format") {
        notes.push_back("floating values have no " + protocol_name +
                        " conformance because NaN is not equal to itself");
    } else if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Enum) {
        notes.push_back("declare the conformance on '" + type_name(element) +
                        "'; it is derived when every field conforms");
    }
    return notes;
}
void Collector::bind_structural_conformances() {
    auto& structural = sem_.types.structural_protocols;
    std::erase_if(structural, [&](sem::ProtocolId id) {
        const auto& protocol = sem_.protocols[id.value];
        for (auto requirement : protocol.inherited_requirements) {
            if (!sem_.functions[requirement.value].default_implementation) {
                error(protocol.syntax, "E0251",
                      "'" + protocol.name + "' must give '" +
                          name(sem_.functions[requirement.value].name) +
                          "' a default body: tuples conform through it");
                return true;
            }
        }
        return false;
    });
}

void Collector::declare_comparable_conformances() {
    auto comparable = protocol_names_.find("core.Comparable");
    if (comparable == protocol_names_.end()) {
        return;
    }
    for (auto [type, suffix] : comparable_keys) {
        (void)suffix;
        sem_.types[sem::builtin(type)].protocols.push_back(comparable->second);
    }
}
void Collector::bind_comparable_conformances() {
    auto comparable = protocol_names_.find("core.Comparable");
    if (comparable == protocol_names_.end()) {
        return;
    }
    const auto& protocol = sem_.protocols[comparable->second.value];
    for (auto [builtin_type, suffix] : comparable_keys) {
        auto type = sem::builtin(builtin_type);
        for (auto requirement : protocol.inherited_requirements) {
            auto& bound = sem_.conformances[type.value];
            if (bound.contains(requirement.value)) {
                continue;
            }
            auto implementation = sem_.names.find(std::string("core.compare_") + suffix);
            if (implementation == sem_.names.end() ||
                !same_requirement(requirement, implementation->second, type, true)) {
                error(protocol.syntax, "E0251",
                      "missing or incompatible standard comparison for '" + type_name(type) + "'");
                continue;
            }
            bound[requirement.value] = implementation->second;
            sem_.functions[implementation->second.value].builtin_witness = true;
        }
    }
}
}
