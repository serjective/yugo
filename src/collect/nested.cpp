#include "collect.h"

namespace yugo::detail {
void Collector::flatten_declarations() {
    auto roots = c_.active_declarations();
    declarations_.assign(roots.begin(), roots.end());
    for (size_t i = 0; i < declarations_.size(); ++i) {
        const auto owner = declarations_[i];
        const auto outer = node(owner);
        if (!nested_kind(outer.kind)) {
            continue;
        }
        const auto members_span = c_.ast.children(owner);
        const std::vector<NodeId> members(members_span.begin(), members_span.end());
        for (auto member : members) {
            const auto inner = node(member);
            if (!nested_kind(inner.kind)) {
                continue;
            }
            const auto spelling = name(inner.name);
            if (inner.kind == NodeKind::Protocol) {
                error(member, "E0243",
                      "a protocol is a module-level declaration; declare '" + spelling +
                          "' outside '" + name(outer.name) + "'");
                continue;
            }
            if (outer.kind == NodeKind::Protocol) {
                error(member, "E0243",
                      "protocols contain no type declarations; use an associatedtype "
                      "requirement");
                continue;
            }
            if (outer.generics.count) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0243",
                                     "types nested in a generic type are not supported",
                                     inner.span,
                                     {{node(c_.ast.children(outer.generics).front()).span,
                                       "'" + name(outer.name) + "' is generic"}},
                                     {"declare '" + spelling + "' at module level"},
                                     {}});
                continue;
            }
            // Members of a type share one namespace.
            for (auto other : members) {
                const auto& sibling = node(other);
                if (other != member && sibling.name == inner.name &&
                    (sibling.kind == NodeKind::Function || sibling.kind == NodeKind::EnumCase ||
                     sibling.kind == NodeKind::Constant || sibling.kind == NodeKind::Field ||
                     sibling.kind == NodeKind::AssociatedBinding)) {
                    c_.diagnostics.emit({Severity::Error,
                                         "E0202",
                                         "'" + spelling + "' conflicts with another member of '" +
                                             name(outer.name) + "'",
                                         inner.span,
                                         {{sibling.span, "the other member"}},
                                         {},
                                         {}});
                    break;
                }
            }
            enclosing_[member.value] = owner;
            nested_names_.insert(spelling);
            declarations_.push_back(member);
        }
    }
}
void Collector::unknown_type(const std::string& spelling, NodeId where) {
    if (silence(failed_import(spelling, where))) {
        return;
    }
    std::vector<std::string> paths;
    if (nested_names_.contains(spelling)) {
        for (const auto& [nested, outer] : enclosing_) {
            if (name(node(NodeId{nested}).name) == spelling) {
                // The path from its module, whose key may itself hold dots (`a.b`).
                auto path = qualified_name(NodeId{nested});
                auto module = c_.source_modules[source_module(NodeId{nested}).value].name;
                paths.push_back(path.substr(module.size() + 1));
            }
        }
    }
    if (paths.size() != 1) {
        error(where, "E0201", "unknown type '" + spelling + "'");
        return;
    }
    const auto span = node(where).span;
    c_.diagnostics.emit({Severity::Error,
                         "E0201",
                         "unknown type '" + spelling + "'",
                         span,
                         {},
                         {"'" + spelling + "' is a nested type; write '" + paths.front() + "'"},
                         {{span, paths.front(), false}}});
}
sem::TypeId Collector::nested_type(std::string_view spelling, NodeId where, bool report) {
    if (enclosing_.empty()) {
        return {};
    }
    auto last = spelling.rfind('.');
    if (!nested_names_.contains(
            std::string(last == std::string_view::npos ? spelling : spelling.substr(last + 1)))) {
        return {};
    }
    auto find = [&](const std::string& key) -> sem::TypeId {
        auto found = type_names_.find(key);
        if (found == type_names_.end()) {
            return {};
        }
        if (report) {
            visible(type_declarations_.at(found->second.value), where);
        }
        return found->second;
    };
    auto rest = spelling;
    bool self = rest.starts_with("Self.");
    if (self) {
        rest.remove_prefix(5);
    }
    NodeId scope;
    if (self_type_ && (sem_.types[self_type_].kind == sem::TypeKind::Record ||
                       sem_.types[self_type_].kind == sem::TypeKind::Enum)) {
        auto definition =
            sem_.types[self_type_].definition ? sem_.types[self_type_].definition : self_type_;
        scope = sem_.types[definition].declaration;
    }
    for (unsigned depth = 0; scope && depth < 256; ++depth) {
        if (auto type = find(qualified_name(scope) + "." + std::string(rest))) {
            return type;
        }
        if (self) {
            return {};
        }
        auto outer = enclosing_.find(scope.value);
        scope = outer == enclosing_.end() ? NodeId{} : outer->second;
    }
    if (!self && rest.find('.') != std::string_view::npos) {
        return find(c_.source_modules[source_module(where).value].name + "." + std::string(rest));
    }
    return {};
}
}
