#include "collect.h"

namespace yugo::detail {
void Collector::declare_alias(NodeId id) {
    auto key = qualified_name(id);
    if (type_names_.contains(key) || protocol_names_.contains(key) || aliases_.contains(key) ||
        sem_.types.named(name(node(id).name))) {
        error(id, "E0202", "duplicate type or typealias '" + key + "'");
        return;
    }
    Alias alias;
    alias.syntax = id;
    aliases_.emplace(key, std::move(alias));
    sem_.aliases.emplace(std::move(key), id);
}
const Collector::Alias& Collector::resolve_alias(const std::string& key, NodeId where) {
    const auto syntax = aliases_.at(key).syntax;
    if (aliases_.at(key).state == Alias::State::Resolving) {
        c_.diagnostics.emit({Severity::Error,
                             "E0244",
                             "typealias '" + name(node(syntax).name) + "' refers to itself",
                             node(where).span,
                             {{node(syntax).span, "typealias declared here"}},
                             {},
                             {}});
        return aliases_.at(key);
    }
    if (aliases_.at(key).state == Alias::State::Done) {
        return aliases_.at(key);
    }
    aliases_.at(key).state = Alias::State::Resolving;
    auto saved_generics = std::move(generic_context_);
    auto saved_self = self_type_;
    auto saved_substitutions = std::move(expansion_substitutions_);
    auto restore = [&] {
        generic_context_ = std::move(saved_generics);
        self_type_ = saved_self;
        expansion_substitutions_ = std::move(saved_substitutions);
    };
    self_type_ = {};
    expansion_substitutions_.clear();
    std::vector<sem::ParameterId> parameters;
    sem::TypeId type;
    try {
        parameters = declare_generics(syntax);
        type = resolve_type(node(syntax).annotation());
    } catch (...) {
        restore();
        aliases_.at(key).state = Alias::State::Done;
        throw;
    }
    restore();
    auto& resolved = aliases_.at(key);
    resolved.parameters = std::move(parameters);
    resolved.type = type;
    resolved.state = Alias::State::Done;
    if (type && exported_access(node(syntax).modifiers)) {
        check_public_associated_type(type, syntax, true, node(syntax).modifiers);
    }
    return resolved;
}
sem::TypeId Collector::alias_type(std::string_view spelling, std::span<const NodeId> arguments,
                                  NodeId where, bool& found) {
    found = false;
    if (spelling.find('.') == std::string_view::npos && self_type_ &&
        (sem_.types[self_type_].kind == sem::TypeKind::Record ||
         sem_.types[self_type_].kind == sem::TypeKind::Enum)) {
        auto owner = self_type_;
        auto scope = sem_.types[sem_.types[owner].definition ? sem_.types[owner].definition : owner]
                         .declaration;
        for (unsigned depth = 0; scope && depth < 256; ++depth) {
            auto definition = sem_.types[owner].definition ? sem_.types[owner].definition : owner;
            if (!sem_.types[definition].associated.empty()) {
                auto atom = c_.atoms.intern(spelling);
                if (sem_.types[definition].associated.contains(atom.value)) {
                    found = true;
                    if (!arguments.empty()) {
                        error(where, "E0244",
                              "'" + std::string(spelling) + "' takes no generic arguments");
                        return {};
                    }
                    return project_type(owner, atom, where);
                }
            }
            auto outer = enclosing_.find(scope.value);
            if (outer == enclosing_.end()) {
                break;
            }
            scope = outer->second;
            owner = type_names_.at(qualified_name(scope));
        }
    }
    if (aliases_.empty()) {
        return {};
    }
    const auto key = lookup_key(spelling, where);
    auto entry = aliases_.find(key);
    if (entry == aliases_.end()) {
        return {};
    }
    found = true;
    const auto syntax = entry->second.syntax;
    visible(syntax, where);
    const auto& alias = resolve_alias(key, where);
    if (!alias.type) {
        return {};
    }
    if (arguments.size() != alias.parameters.size()) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0244",
             alias.parameters.empty()
                 ? "typealias '" + name(node(syntax).name) + "' takes no generic arguments"
                 : "typealias '" + name(node(syntax).name) + "' expects " +
                       std::to_string(alias.parameters.size()) + " generic argument" +
                       (alias.parameters.size() == 1 ? "" : "s") + ", found " +
                       std::to_string(arguments.size()),
             node(where).span,
             {{node(syntax).span, "typealias declared here"}},
             {},
             {}});
        return {};
    }
    if (alias.parameters.empty()) {
        return alias.type;
    }
    auto parameters = alias.parameters;
    auto type = alias.type;
    auto actual = generic_arguments(parameters, arguments, where);
    if (actual.size() != parameters.size()) {
        return {};
    }
    check_callable_constraints(parameters, actual, where);
    sem::Substitution substitution;
    for (size_t i = 0; i < parameters.size(); ++i) {
        substitution.emplace(parameters[i].value, actual[i]);
    }
    return sem_.types.substitute(type, substitution);
}
}
