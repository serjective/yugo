#include "../async_policy.h"
#include "collect.h"
#include <filesystem>

namespace yugo::detail {
namespace {
bool word_character(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
}
std::optional<SourceSpan> private_modifier(std::string_view text, SourceSpan declaration) {
    size_t at = std::min<size_t>(declaration.begin, text.size());
    for (int words = 0; words < 8; ++words) {
        while (at > 0 && (text[at - 1] == ' ' || text[at - 1] == '\t' || text[at - 1] == '\n' ||
                          text[at - 1] == '\r')) {
            --at;
        }
        size_t end = at;
        while (at > 0 && word_character(text[at - 1])) {
            --at;
        }
        if (at == end) {
            return std::nullopt;
        }
        if (text.substr(at, end - at) == "private") {
            while (end < text.size() && (text[end] == ' ' || text[end] == '\t')) {
                ++end;
            }
            return SourceSpan{declaration.file, static_cast<uint32_t>(at),
                              static_cast<uint32_t>(end)};
        }
    }
    return std::nullopt;
}
}

SourceModuleId Collector::source_module(NodeId id) const {
    return c_.file_scopes.at(node(id).span.file.value).module;
}
std::string Collector::declaration_symbol(const std::string& qualified_name) {
    std::string identity = "declaration:" + qualified_name;
    if (auto ordinal = symbol_ordinals_[identity]++) {
        identity += "#" + std::to_string(ordinal);
    }
    return stable_symbol(qualified_name, identity);
}
uint32_t Collector::closure_ordinal(sem::FunctionId owner, NodeId literal) {
    auto [found, inserted] = closure_ordinals_.try_emplace(literal.value, 0);
    if (inserted) {
        found->second = closure_counts_[owner.value]++;
    }
    return found->second;
}
std::string Collector::derived_symbol(std::string symbol) {
    for (uint32_t suffix = 1; !derived_symbols_.insert(symbol).second; ++suffix) {
        c_.module.stable_symbols = false;
        symbol += "_dup" + std::to_string(suffix);
    }
    return symbol;
}
SourceModuleId Collector::imported_module(Atom qualifier, NodeId where) const {
    for (auto import : c_.file_scopes.at(node(where).span.file.value).imports) {
        if (import.qualifier == qualifier) {
            return import.target;
        }
    }
    return {};
}
std::string Collector::qualified_name(NodeId id) const {
    if (auto outer = enclosing_.find(id.value); outer != enclosing_.end()) {
        return qualified_name(outer->second) + "." + name(node(id).name);
    }
    return c_.source_modules[source_module(id).value].name + "." + name(node(id).name);
}
std::string Collector::lookup_key(std::string_view spelling, NodeId where) const {
    auto separator = spelling.find('.');
    if (separator == std::string_view::npos) {
        return c_.source_modules[source_module(where).value].name + "." + std::string(spelling);
    }
    auto qualifier = spelling.substr(0, separator);
    for (auto import : c_.file_scopes.at(node(where).span.file.value).imports) {
        if (c_.atoms.get(import.qualifier) == qualifier) {
            auto rest = spelling.substr(separator + 1);
            auto target = exporting_module(import.target, rest.substr(0, rest.find('.')));
            return c_.source_modules[target.value].name + std::string(spelling.substr(separator));
        }
    }
    return {};
}
void Collector::index_reexports() {
    module_declarations_.assign(c_.source_modules.size(), {});
    reexports_.assign(c_.source_modules.size(), {});
    for (auto id : declarations_) {
        const auto& syntax = node(id);
        if (enclosing_.contains(id.value) || !syntax.name || syntax.kind == NodeKind::Import ||
            syntax.kind == NodeKind::Extension || syntax.kind == NodeKind::ModuleSafety) {
            continue;
        }
        module_declarations_[source_module(id).value].emplace(name(syntax.name), id);
    }
    for (uint32_t m = 1; m < c_.source_modules.size(); ++m) {
        for (const auto& import : c_.source_modules[m].imports) {
            if (import.syntax && (node(import.syntax).modifiers & Public) &&
                std::find(reexports_[m].begin(), reexports_[m].end(), import.target) ==
                    reexports_[m].end()) {
                reexports_[m].push_back(import.target);
            }
        }
    }
    for (uint32_t m = 1; m < c_.source_modules.size(); ++m) {
        if (reexports_[m].size() < 2) {
            continue;
        }
        std::unordered_map<std::string, std::pair<SourceModuleId, NodeId>> seen;
        for (const auto& import : c_.source_modules[m].imports) {
            if (!import.syntax || !(node(import.syntax).modifiers & Public)) {
                continue;
            }
            for (const auto& [spelling, declaration] : module_declarations_[import.target.value]) {
                if (!(node(declaration).modifiers & Public) ||
                    module_declarations_[m].contains(spelling)) {
                    continue;
                }
                auto [found, inserted] = seen.try_emplace(spelling, import.target, declaration);
                if (inserted || found->second.first == import.target) {
                    continue;
                }
                c_.diagnostics.emit({Severity::Error,
                                     "E0242",
                                     "'" + spelling + "' is re-exported from both '" +
                                         c_.source_modules[found->second.first.value].name +
                                         "' and '" + c_.source_modules[import.target.value].name +
                                         "'",
                                     node(import.syntax).span,
                                     {{node(found->second.second).span, "one declaration"},
                                      {node(declaration).span, "the other declaration"}},
                                     {"re-export one of the modules, or declare '" + spelling +
                                      "' in this module to choose"},
                                     {}});
                break;
            }
        }
    }
}
void Collector::check_nested_modules() {
    std::unordered_map<std::string_view, uint32_t> by_key;
    for (uint32_t m = 1; m < c_.source_modules.size(); ++m) {
        by_key.emplace(c_.source_modules[m].name, m);
    }
    for (uint32_t m = 1; m < c_.source_modules.size(); ++m) {
        std::string_view key = c_.source_modules[m].name;
        // The parent of `a.b` or `pkg/a.b`; a dependency's root `pkg` has none.
        auto dot = key.rfind('.');
        auto slash = key.rfind('/');
        if (dot == std::string_view::npos || (slash != std::string_view::npos && slash > dot)) {
            continue;
        }
        auto parent = by_key.find(key.substr(0, dot));
        if (parent == by_key.end()) {
            continue;
        }
        auto last = std::string(key.substr(dot + 1));
        auto declared = module_declarations_[parent->second].find(last);
        if (declared == module_declarations_[parent->second].end()) {
            continue;
        }
        std::vector<Label> labels;
        for (uint32_t importer = 1; importer < c_.source_modules.size() && labels.empty();
             ++importer) {
            for (const auto& import : c_.source_modules[importer].imports) {
                if (import.target.value == m && import.syntax) {
                    labels.push_back(
                        {node(import.syntax).span, "the nested module is imported here"});
                    break;
                }
            }
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0240",
                             "'" + last + "' in module '" + std::string(key.substr(0, dot)) +
                                 "' clashes with the nested module '" + std::string(key) + "'",
                             node(declared->second).span,
                             std::move(labels),
                             {"both would be named '" + std::string(key) +
                              "'; rename the declaration or the nested module's directory"},
                             {}});
    }
}
SourceModuleId Collector::exporting_module(SourceModuleId module, std::string_view name) const {
    if (module.value >= module_declarations_.size() || reexports_[module.value].empty() ||
        module_declarations_[module.value].contains(std::string(name))) {
        return module;
    }
    // The import graph is acyclic and bounded (4096 modules); each module is visited once.
    std::vector<SourceModuleId> pending{module};
    std::vector<bool> visited(module_declarations_.size(), false);
    visited[module.value] = true;
    for (size_t next = 0; next < pending.size(); ++next) {
        for (auto target : reexports_[pending[next].value]) {
            if (visited[target.value]) {
                continue;
            }
            visited[target.value] = true;
            auto found = module_declarations_[target.value].find(std::string(name));
            // Only what the re-exported module exports is reachable through the re-export.
            if (found != module_declarations_[target.value].end() &&
                (node(found->second).modifiers & Public)) {
                return target;
            }
            pending.push_back(target);
        }
    }
    return module;
}
bool Collector::failed_import(std::string_view spelling, NodeId where) const {
    auto separator = spelling.find('.');
    if (separator == std::string_view::npos) {
        return false;
    }
    auto qualifier = spelling.substr(0, separator);
    for (auto import : c_.file_scopes.at(node(where).span.file.value).imports) {
        if (c_.atoms.get(import.qualifier) == qualifier) {
            const auto& module = c_.source_modules[import.target.value];
            return module.files.empty() && !module.builtin;
        }
    }
    return false;
}
std::string Collector::type_spelling(NodeId expression) const {
    // Postfix chains are parsed iteratively and may exceed the recursive expression
    // budget. Lookahead must not recurse through them before that budget is checked.
    std::vector<Atom> suffix;
    auto current = expression;
    while (node(current).kind == NodeKind::Member && node(current).base()) {
        if (suffix.size() >= 256) {
            return {};
        }
        suffix.push_back(node(current).name);
        current = node(current).base();
    }
    if (node(current).kind != NodeKind::Name || value_binding(node(current).name) ||
        (!sem_.global_names.empty() && named_global(name(node(current).name), current))) {
        return {};
    }
    auto spelling = name(node(current).name);
    for (auto it = suffix.rbegin(); it != suffix.rend(); ++it) {
        spelling += "." + name(*it);
    }
    return spelling;
}
bool Collector::accessible(NodeId declaration, NodeId where) const {
    auto declared = node(declaration);
    auto use = node(where);
    if (declared.modifiers & Private) {
        return declared.span.file == use.span.file;
    }
    if (declared.modifiers & Public) {
        return true;
    }
    auto from = source_module(declaration), to = source_module(where);
    return from == to || ((declared.modifiers & Package) && same_package(c_, from, to));
}
bool Collector::witness_accessible(sem::FunctionId method, sem::TypeId definition,
                                   NodeId where) const {
    auto found = sem_.conformances.find(definition.value);
    if (found == sem_.conformances.end() ||
        accessible(sem_.functions[method.value].syntax, where)) {
        return false;
    }
    for (auto [requirement, witness] : found->second) {
        if (witness.value == method.value &&
            accessible(sem_.functions[requirement].syntax, where)) {
            return true;
        }
    }
    return false;
}
bool Collector::visible(NodeId declaration, NodeId where) {
    auto declared = node(declaration);
    auto use = node(where);
    if constexpr (!user_async_enabled) {
        // Calls and function values check their resolved target, including witnesses.
        if (declared.kind != NodeKind::Function && !check_async_api(declaration, where)) {
            return false;
        }
    }
    bool available = accessible(declaration, where);
    if (!available) {
        Diagnostic diagnostic{
            Severity::Error,
            "E0242",
            "'" + name(declared.name) + "' is not accessible here",
            use.span,
            {{declared.span, declared.modifiers & Private   ? "private to this source file"
                             : declared.modifiers & Package ? "visible only within its package"
                                                            : "internal to this module"}},
            {"use a public API exported by the declaring module"},
            {}};
        // A private declaration used from another file of its module: dropping `private`
        // makes it internal. A suggestion only, since it widens access.
        if ((declared.modifiers & Private) && source_module(declaration) == source_module(where)) {
            auto file =
                std::filesystem::path(c_.sources.file(declared.span.file).name).filename().string();
            diagnostic.notes = {"'" + name(declared.name) + "' is private to '" + file +
                                "'; remove 'private' to share it within the module"};
            if (auto modifier =
                    private_modifier(c_.sources.file(declared.span.file).text, declared.span)) {
                diagnostic.fixes.push_back({*modifier, "", false, 0});
            }
        }
        // An internal declaration of another module in the same package: `package` is the
        // narrowest level that admits this use. A suggestion only, since it widens an API.
        if (!(declared.modifiers & (Private | Package | Public)) &&
            same_package(c_, source_module(declaration), source_module(where))) {
            diagnostic.notes.push_back("or declare '" + name(declared.name) +
                                       "' with 'package' to share it within this package");
            diagnostic.fixes.push_back(
                {{declared.span.file, declared.span.begin, declared.span.begin},
                 "package ",
                 false,
                 0});
        }
        c_.diagnostics.emit(std::move(diagnostic));
    }
    return available;
}
sem::TypeId Collector::named_type(std::string_view spelling, NodeId where) {
    if (auto nested = nested_type(spelling, where)) {
        return nested;
    }
    auto key = lookup_key(spelling, where);
    if (auto found = type_names_.find(key); found != type_names_.end()) {
        visible(type_declarations_.at(found->second.value), where);
        return found->second;
    }
    auto primitive = sem_.types.named(spelling);
    if (primitive && primitive.value < mir::builtin_count) {
        return primitive;
    }
    return {};
}
sem::FunctionId Collector::named_function(std::string_view spelling, NodeId where) {
    auto key = lookup_key(spelling, where);
    if (!headers_complete_ && !sem_.names.contains(key)) {
        for (auto declaration : c_.active_declarations()) {
            if (node(declaration).kind == NodeKind::Function &&
                (node(declaration).modifiers & CompileTime) && qualified_name(declaration) == key) {
                signature(declaration);
                break;
            }
        }
    }
    if (auto found = sem_.names.find(key); found != sem_.names.end()) {
        visible(sem_.functions[found->second.value].syntax, where);
        return found->second;
    }
    return {};
}
bool Collector::reflection_access(sem::TypeId type, uint32_t field, NodeId where, bool mutate,
                                  bool construct, bool diagnose) {
    if ((!mutate && !construct && derived_access(type)) || columnar_access(type, where)) {
        return true;
    }
    const auto permissions = sem_.types.reflection_permissions(type);
    if (construct ? permissions.construct : mutate ? permissions.mutate : permissions.read) {
        return true;
    }
    auto declaration = sem_.types[type].declaration;
    if (!declaration) {
        return true;
    }
    uint32_t index = 0;
    for (auto member : c_.ast.children(declaration)) {
        if (node(member).kind == NodeKind::Field && index++ == field) {
            if (accessible(member, where)) {
                return true;
            }
            if (diagnose) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0353",
                                     std::string("reflection requires ") +
                                         (construct ? "ReflectConstructible"
                                          : mutate  ? "ReflectMutable"
                                                    : "Reflectable") +
                                         " or ordinary access to this field",
                                     node(where).span,
                                     {{node(member).span, "inaccessible field declared here"}},
                                     {},
                                     {}});
            }
            return false;
        }
    }
    return true;
}
void Collector::check_field_access(sem::TypeId type, uint32_t field, NodeId where) {
    auto declaration = sem_.types[type].declaration;
    if (!declaration) {
        return;
    }
    uint32_t index = 0;
    for (auto member : c_.ast.children(declaration)) {
        if (node(member).kind != NodeKind::Field) {
            continue;
        }
        if (index++ == field) {
            visible(member, where);
            return;
        }
    }
}
}
