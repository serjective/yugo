#include "internal.h"
#include "yugo/syntax.h"

#include <algorithm>
#include <set>
#include <unordered_set>

namespace yugo::ide {
namespace {
std::string_view argument_label(const Compilation& c, NodeId parameter) {
    auto label = c.atoms.get(c.ast[parameter].label);
    return label == "_" ? std::string_view{} : label;
}
bool identifier(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
}
bool starts_with_ignoring_case(std::string_view text, std::string_view prefix) {
    if (prefix.size() > text.size()) {
        return false;
    }
    for (size_t i = 0; i < prefix.size(); ++i) {
        auto lower = [](char c) { return c >= 'A' && c <= 'Z' ? static_cast<char>(c + 32) : c; };
        if (lower(text[i]) != lower(prefix[i])) {
            return false;
        }
    }
    return true;
}
constexpr std::string_view keywords[] = {
    "func",    "struct",    "enum",     "protocol", "let",     "var",         "if",       "else",
    "while",   "for",       "in",       "return",   "break",   "continue",    "switch",   "case",
    "default", "guard",     "defer",    "import",   "public",  "private",     "internal", "static",
    "const",   "unsafe",    "mutating", "consume",  "borrow",  "inout",       "true",     "false",
    "nil",     "where",     "async",    "await",    "yield",   "from",        "as",       "any",
    "self",    "Self",      "deinit",   "select",   "scoped",  "noncopyable", "effect",   "uses",
    "provide", "immovable", "owned",    "handler",  "suspend", "extent",      "become",
};
constexpr std::string_view builtin_types[] = {
    "Int",       "UInt",   "i8",       "i16",    "i32",   "i64",
    "u8",        "u16",    "u32",      "u64",    "f16",   "bf16",
    "f32",       "f64",    "Bool",     "Char",   "Void",  "StaticString",
    "Optional",  "Result", "Ref",      "MutRef", "Local", "ReadSpan",
    "WriteSpan", "Shared", "Unique",   "Weak",   "Mutex", "Kutu",
    "Allocator", "Arena",  "Copyable", "Send",   "Sync",  "ConstValue",
};
constexpr std::string_view intrinsics[] = {"print", "assert", "drop"};
}

CompletionResult Snapshot::completions(FileId file, uint32_t offset, size_t limit) const {
    const auto& c = *compilation_;
    CompletionResult result;
    if (!file || file.value >= index_->files.size()) {
        return result;
    }
    std::string_view text = c.sources.file(file).text;
    offset = std::min<uint32_t>(offset, static_cast<uint32_t>(text.size()));
    auto begin = offset;
    while (begin > 0 && identifier(text[begin - 1])) {
        --begin;
    }
    result.prefix = {file, begin, offset};
    auto prefix = text.substr(begin, offset - begin);
    std::set<std::string> seen;
    auto add = [&](Completion completion) {
        if (!starts_with_ignoring_case(completion.label, prefix) ||
            !seen.insert(completion.label).second) {
            return;
        }
        result.items.push_back(std::move(completion));
    };
    auto add_symbol = [&](NodeId declaration, SymbolKind kind, std::string label = {}) {
        if (label.empty()) {
            label = std::string(c.atoms.get(c.ast[declaration].name));
        }
        if (label.empty()) {
            return;
        }
        add({Completion::Kind::Symbol,
             std::move(label),
             {kind, declaration},
             declaration_text(declaration)});
    };
    if (begin && text[begin - 1] == '#') {
        for (auto query : {"has_attribute",   "attribute",      "attributes",
                           "attribute_count", "attribute_name", "attribute_argument",
                           "fields",          "field_names",    "field",
                           "field_count",     "field_type",     "cases",
                           "case_names",      "case",           "type_name",
                           "size_of",         "alignment_of",   "conforms",
                           "error",           "embed_bytes",    "embed_string"}) {
            add({Completion::Kind::Intrinsic, query, {}, "compile-time query"});
        }
        if (result.items.size() > limit) {
            result.items.resize(limit);
            result.truncated = true;
        }
        return result;
    }
    auto add_methods = [&](sem::TypeId type, bool statics) {
        if (!type || type.value >= c.semantics.types.size()) {
            return;
        }
        auto definition =
            c.semantics.types[type].definition ? c.semantics.types[type].definition : type;
        auto owner = c.semantics.types[definition].name + ".";
        for (const auto& [key, function] : c.semantics.methods) {
            if (!key.starts_with(owner) || key.find('.', owner.size()) != std::string::npos) {
                continue;
            }
            auto syntax = c.semantics.functions[function.value].syntax;
            if (syntax && bool(c.ast[syntax].modifiers & Static) == statics) {
                add_symbol(syntax, SymbolKind::Method);
            }
        }
        if (statics) {
            for (const auto& [key, declaration] : c.metaprogramming.declarations) {
                if (declaration.owner == definition && key.starts_with(owner)) {
                    add_symbol(declaration.syntax, SymbolKind::Constant, key.substr(owner.size()));
                }
            }
        }
        auto protocols = compilation_->semantics.types.protocols_of(type);
        for (auto protocol : protocols) {
            if (!protocol || protocol.value >= c.semantics.protocols.size()) {
                continue;
            }
            if (statics) {
                auto found = c.semantics.types.protocol_constants.find(protocol.value);
                if (found != c.semantics.types.protocol_constants.end()) {
                    for (auto requirement : found->second) {
                        add_symbol(c.semantics.types.associated_constants[requirement.value].syntax,
                                   SymbolKind::Constant);
                    }
                }
            }
            for (auto requirement : c.semantics.protocols[protocol.value].inherited_requirements) {
                auto syntax = c.semantics.functions[requirement.value].syntax;
                if (syntax && bool(c.ast[syntax].modifiers & Static) == statics) {
                    add_symbol(syntax, SymbolKind::Method);
                }
            }
        }
    };
    auto add_value_members = [&](sem::TypeId type) {
        if (!type || type.value >= c.semantics.types.size()) {
            return;
        }
        auto kind = c.semantics.types[type].kind;
        if (kind == sem::TypeKind::Reference || kind == sem::TypeKind::Pointer ||
            kind == sem::TypeKind::Owner || kind == sem::TypeKind::Guard) {
            add({Completion::Kind::Intrinsic, "pointee", {SymbolKind::Field, {}}, ""});
        }
        if (kind == sem::TypeKind::Span) {
            add({Completion::Kind::Intrinsic, "count", {SymbolKind::Field, {}}, "Int"});
            if (c.semantics.types.brand(c.semantics.types.span(type).brand)) {
                add({Completion::Kind::Intrinsic,
                     "extent",
                     {SymbolKind::Field, {}},
                     "core.Extent<" + c.semantics.types[c.semantics.types.span(type).brand].name +
                         ">"});
            }
        }
        if (c.semantics.extent_definition &&
            c.semantics.types[type].definition == c.semantics.extent_definition) {
            add({Completion::Kind::Intrinsic, "view", {SymbolKind::Method, {}}, "view(x)"});
            add({Completion::Kind::Intrinsic,
                 "mutable_view",
                 {SymbolKind::Method, {}},
                 "mutable_view(&x)"});
        }
        if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
            auto declaration = type_declaration(type);
            for (const auto& field : compilation_->semantics.types.record(type).fields) {
                NodeId syntax;
                for (auto member :
                     declaration ? c.ast.children(declaration) : std::span<const NodeId>{}) {
                    if (c.ast[member].kind == NodeKind::Field &&
                        c.atoms.get(c.ast[member].name) == field.name) {
                        syntax = member;
                    }
                }
                if (syntax) {
                    add_symbol(syntax, SymbolKind::Field);
                } else {
                    add({Completion::Kind::Intrinsic,
                         field.name,
                         {SymbolKind::Field, {}},
                         type_text(field.type, {file})});
                }
            }
        }
        add_methods(type, false);
        bool iterable = kind == sem::TypeKind::Array || kind == sem::TypeKind::Span;
        for (auto protocol : compilation_->semantics.types.protocols_of(type)) {
            const auto& name = c.semantics.protocols[protocol.value].name;
            iterable |= name == "core.Iterable" || name == "core.Iterator" ||
                        name == "core.ConsumingIterable";
        }
        if (iterable) {
            for (auto [method, insertion] :
                 {std::pair{"iterator", "iterator()"}, std::pair{"enumerate", "enumerate()"},
                  std::pair{"zip", "zip(source)"}, std::pair{"map", "map(transform)"},
                  std::pair{"filter", "filter(predicate)"}, std::pair{"take", "take(count)"},
                  std::pair{"skip", "skip(count)"},
                  std::pair{"take_while", "take_while(predicate)"}}) {
                add({Completion::Kind::Intrinsic, method, {SymbolKind::Method, {}}, insertion});
            }
        }
    };
    {
        auto line = begin;
        while (line > 0 && text[line - 1] != '\n' && text[line - 1] != '\r') {
            --line;
        }
        auto before = text.substr(line, begin - line);
        auto trim = [](std::string_view value) {
            auto first = value.find_first_not_of(" \t");
            return first == std::string_view::npos ? std::string_view{} : value.substr(first);
        };
        auto rest = trim(before);
        if (rest.starts_with("public") && rest.size() > 6 && (rest[6] == ' ' || rest[6] == '\t')) {
            rest = trim(rest.substr(6));
        }
        if (rest.starts_with("import") && rest.size() > 6 && (rest[6] == ' ' || rest[6] == '\t')) {
            auto path = trim(rest.substr(6));
            auto parent = path.empty() ? path : path.substr(0, path.size() - 1);
            if (path.empty() || (path.back() == '.' && module_path_problem(parent).empty())) {
                result.import_name = true;
                result.import_parent = std::string(parent);
                return result;
            }
        }
    }
    auto add_module_members = [&](std::string_view module_name) {
        for (uint32_t m = 0; m < c.source_modules.size(); ++m) {
            if (c.source_modules[m].name != module_name) {
                continue;
            }
            std::vector<uint32_t> order{m};
            std::unordered_set<uint32_t> visited{m};
            std::unordered_set<uint32_t> names;
            for (size_t at = 0; at < order.size(); ++at) {
                const auto& module = c.source_modules[order[at]];
                bool package = at == 0 && file.value < c.file_scopes.size() &&
                               same_package(c, SourceModuleId{m}, c.file_scopes[file.value].module);
                std::vector<uint32_t> found;
                for (auto module_file : module.files) {
                    index_file(module_file);
                    for (auto root : index_->files[module_file.value].roots) {
                        const auto& node = c.ast[root];
                        bool usable =
                            (node.modifiers & Public) || (package && (node.modifiers & Package));
                        if (!usable || node.kind == NodeKind::Import ||
                            names.contains(node.name.value)) {
                            continue;
                        }
                        if (auto symbol = symbol_of(root)) {
                            add_symbol(root, symbol->kind);
                            found.push_back(node.name.value);
                        }
                    }
                }
                names.insert(found.begin(), found.end());
                for (const auto& import : module.imports) {
                    if (import.syntax && (c.ast[import.syntax].modifiers & Public) &&
                        import.target.value < c.source_modules.size() &&
                        visited.insert(import.target.value).second) {
                        order.push_back(import.target.value);
                    }
                }
            }
        }
    };
    enum class EffectContext { None, Uses, Provide, Capture };
    auto effect_context = [&] {
        auto skip = [&](uint32_t at) {
            while (at > 0 && (text[at - 1] == ' ' || text[at - 1] == '\t')) {
                --at;
            }
            return at;
        };
        auto word_before = [&](uint32_t end) {
            auto at = end;
            while (at > 0 && (identifier(text[at - 1]) || text[at - 1] == '.')) {
                --at;
            }
            return std::pair{at, text.substr(at, end - at)};
        };
        auto at = skip(begin);
        if (at > 0 && text[at - 1] == '[') {
            return EffectContext::Capture;
        }
        for (int listed = 0; at > 0 && text[at - 1] == ',' && listed < 16; ++listed) {
            auto [start, name] = word_before(skip(at - 1));
            if (name.empty()) {
                return EffectContext::None;
            }
            at = skip(start);
            if (at == 0 || text[at - 1] != ',') {
                return word_before(at).second == "uses" ? EffectContext::Uses : EffectContext::None;
            }
        }
        auto keyword = word_before(at).second;
        return keyword == "uses"      ? EffectContext::Uses
               : keyword == "provide" ? EffectContext::Provide
                                      : EffectContext::None;
    }();
    if (effect_context != EffectContext::None && file.value < c.file_scopes.size()) {
        const auto& scope = c.file_scopes[file.value];
        auto spelled = [&](NodeId declaration) -> std::string {
            auto name = std::string(c.atoms.get(c.ast[declaration].name));
            auto home = c.ast[declaration].span.file;
            if (!home || home.value >= c.file_scopes.size()) {
                return {};
            }
            auto module = c.file_scopes[home.value].module;
            if (module == scope.module) {
                return name;
            }
            for (const auto& import : scope.imports) {
                if (import.target == module) {
                    return std::string(c.atoms.get(import.qualifier)) + "." + name;
                }
            }
            return {};
        };
        for (size_t p = 1; p < c.semantics.protocols.size(); ++p) {
            const auto& protocol = c.semantics.protocols[p];
            if (auto label = protocol.effect && protocol.syntax ? spelled(protocol.syntax) : "";
                !label.empty()) {
                add_symbol(protocol.syntax, SymbolKind::Protocol, label);
            }
        }
        if (effect_context == EffectContext::Provide) {
            for (uint32_t t = 1; t < c.semantics.types.size(); ++t) {
                auto declaration = c.semantics.types[sem::TypeId{t}].declaration;
                if (!declaration || c.ast[declaration].kind != NodeKind::Struct) {
                    continue;
                }
                for (auto attribute : c.ast.children(c.ast[declaration].attributes)) {
                    if (auto label = spelled(declaration);
                        !label.empty() && c.atoms.get(c.ast[attribute].name) == "contextual") {
                        add_symbol(declaration, SymbolKind::Type, label);
                    }
                }
            }
        }
        if (effect_context != EffectContext::Capture) {
            if (result.items.size() > limit) {
                result.items.resize(limit);
                result.truncated = true;
            }
            return result;
        }
    }
    if (begin > 0 && text[begin - 1] == '.') {
        result.member = true;
        auto word_end = begin - 1, word_begin = begin - 1;
        while (word_begin > 0 && identifier(text[word_begin - 1])) {
            --word_begin;
        }
        auto qualifier_text = text.substr(word_begin, word_end - word_begin);
        if (!qualifier_text.empty() && file.value < c.file_scopes.size() &&
            (word_begin == 0 || text[word_begin - 1] != '.')) {
            for (const auto& import : c.file_scopes[file.value].imports) {
                if (c.atoms.get(import.qualifier) == qualifier_text) {
                    add_module_members(c.source_modules[import.target.value].name);
                    if (result.items.size() > limit) {
                        result.items.resize(limit);
                        result.truncated = true;
                    }
                    return result;
                }
            }
        }
        NodeId member;
        for (auto node : path_at(file, begin - 1 > 0 ? begin - 1 : 0)) {
            if (c.ast[node].kind == NodeKind::Member) {
                member = node;
            }
        }
        for (auto node : path_at(file, offset)) {
            if (c.ast[node].kind == NodeKind::Member &&
                (!c.ast[node].name || c.ast[node].name_offset == begin)) {
                member = node;
            }
        }
        if (!member) {
            return result;
        }
        auto base = c.ast[member].base();
        if (base) {
            auto qualifier = symbol_of(base);
            if (qualifier && qualifier->kind == SymbolKind::Module) {
                add_module_members(c.atoms.get(c.ast[qualifier->declaration].name));
            } else if (qualifier &&
                       (qualifier->kind == SymbolKind::GenericParameter ||
                        qualifier->kind == SymbolKind::AssociatedType ||
                        qualifier->kind == SymbolKind::TypeAlias) &&
                       base.value < c.semantics.info.size()) {
                add_methods(c.semantics.info[base.value].type, true);
            } else if (qualifier && (qualifier->kind == SymbolKind::Type) &&
                       c.ast[base].kind == NodeKind::Name &&
                       (base.value >= c.semantics.info.size() ||
                        c.semantics.info[base.value].resolution == sem::Resolution::None)) {
                for (auto child : c.ast.children(qualifier->declaration)) {
                    auto kind = c.ast[child].kind;
                    if (kind == NodeKind::EnumCase) {
                        add_symbol(child, SymbolKind::Case);
                    } else if (kind == NodeKind::Function && (c.ast[child].modifiers & Static)) {
                        add_symbol(child, SymbolKind::Method);
                    } else if (kind == NodeKind::Constant) {
                        add_symbol(child, SymbolKind::Constant);
                    } else if (kind == NodeKind::Struct || kind == NodeKind::Enum) {
                        add_symbol(child, SymbolKind::Type);
                    }
                }
                for (const auto& [function, declaration] : c.semantics.synthesized) {
                    if (declaration == qualifier->declaration &&
                        (c.ast[NodeId{function}].modifiers & Static)) {
                        add_symbol(NodeId{function}, SymbolKind::Method);
                    }
                }
                if (base.value < c.semantics.info.size()) {
                    add_methods(c.semantics.info[base.value].type, true);
                }
            } else if (base.value < c.semantics.info.size()) {
                const auto& information = c.semantics.info[base.value];
                // A qualified associated-type path has a checked type but no runtime
                // value resolution; it may have no single nominal declaration.
                if (information.type && information.resolution == sem::Resolution::None &&
                    !information.place && !information.constant &&
                    (c.ast[base].kind == NodeKind::Name || c.ast[base].kind == NodeKind::Member)) {
                    add_methods(information.type, true);
                } else {
                    add_value_members(information.type);
                }
            }
        } else if (auto help = signature_help(file, offset);
                   help && (c.ast[help->declaration].kind == NodeKind::Function ||
                            c.ast[help->declaration].kind == NodeKind::Struct)) {
            std::vector<NodeId> parameters;
            for (auto child : c.ast.children(help->declaration)) {
                if (c.ast[child].kind == NodeKind::Parameter ||
                    c.ast[child].kind == NodeKind::Field) {
                    parameters.push_back(child);
                }
            }
            if (help->active < parameters.size()) {
                auto annotation = c.ast[parameters[help->active]].annotation();
                if (auto type = annotation ? lookup(c.atoms.get(c.ast[annotation].name), annotation)
                                           : std::nullopt;
                    type && type->kind == SymbolKind::Type) {
                    for (auto child : c.ast.children(type->declaration)) {
                        if (c.ast[child].kind == NodeKind::EnumCase) {
                            add_symbol(child, SymbolKind::Case);
                        }
                    }
                }
            }
        }
    } else {
        for (const auto& binding : bindings_at(file, begin)) {
            add_symbol(binding.declaration, binding.kind);
        }
        bool inside_function = false;
        for (auto node : path_at(file, begin)) {
            auto kind = c.ast[node].kind;
            inside_function |= kind == NodeKind::Function || kind == NodeKind::Closure;
        }
        if (inside_function) {
            add({Completion::Kind::Keyword, "self", {}, ""});
        }
        if (file.value < c.file_scopes.size()) {
            const auto& scope = c.file_scopes[file.value];
            for (auto module_file : c.source_modules[scope.module.value].files) {
                index_file(module_file);
                for (auto root : index_->files[module_file.value].roots) {
                    auto kind = c.ast[root].kind;
                    if (kind == NodeKind::Import || kind == NodeKind::ModuleSafety) {
                        continue;
                    }
                    if (auto symbol = symbol_of(root)) {
                        add_symbol(root, symbol->kind);
                    }
                }
            }
            for (const auto& import : scope.imports) {
                add({Completion::Kind::Module,
                     std::string(c.atoms.get(import.qualifier)),
                     {SymbolKind::Module, import.syntax},
                     "import " + c.source_modules[import.target.value].name});
            }
        }
        for (auto name : builtin_types) {
            add({Completion::Kind::BuiltinType, std::string(name), {SymbolKind::Type, {}}, ""});
        }
        for (auto name : intrinsics) {
            add({Completion::Kind::Intrinsic, std::string(name), {SymbolKind::Function, {}}, ""});
        }
        for (auto name : keywords) {
            add({Completion::Kind::Keyword, std::string(name), {}, ""});
        }
    }
    if (result.items.size() > limit) {
        result.items.resize(limit);
        result.truncated = true;
    }
    return result;
}

std::optional<SignatureHelp> Snapshot::signature_help(FileId file, uint32_t offset) const {
    const auto& c = *compilation_;
    const auto& lexed = tokens(file);
    std::vector<size_t> open;
    for (size_t i = 0; i < lexed.size() && lexed[i].span.begin < offset; ++i) {
        auto kind = lexed[i].kind;
        if (kind == TokenKind::LParen || kind == TokenKind::LBracket || kind == TokenKind::LBrace) {
            open.push_back(i);
        } else if ((kind == TokenKind::RParen || kind == TokenKind::RBracket ||
                    kind == TokenKind::RBrace) &&
                   !open.empty()) {
            open.pop_back();
        }
    }
    std::vector<std::pair<size_t, bool>> candidates;
    if (!open.empty() && lexed[open.back()].kind == TokenKind::LBrace && open.back() > 0 &&
        open.back() + 1 < lexed.size() && lexed[open.back() + 1].kind == TokenKind::LBracket) {
        auto before = open.back() - 1;
        if (lexed[before].kind == TokenKind::Identifier) {
            candidates.emplace_back(open.back(), true);
        } else if (lexed[before].kind == TokenKind::RParen) {
            unsigned depth = 0;
            for (auto i = before + 1; i-- > 0;) {
                if (lexed[i].kind == TokenKind::RParen) {
                    ++depth;
                } else if (lexed[i].kind == TokenKind::LParen && --depth == 0) {
                    candidates.emplace_back(i, true);
                    break;
                }
            }
        }
    }
    while (!open.empty() && lexed[open.back()].kind != TokenKind::LParen) {
        open.pop_back();
    }
    for (auto it = open.rbegin(); it != open.rend(); ++it) {
        candidates.emplace_back(*it, false);
    }
    for (auto [paren, trailing] : candidates) {
        if ((!trailing && lexed[paren].kind != TokenKind::LParen) || paren == 0) {
            continue;
        }
        auto callee = paren - 1;
        if (lexed[callee].kind == TokenKind::Greater) {
            unsigned depth = 0;
            while (callee > 0) {
                if (lexed[callee].kind == TokenKind::Greater) {
                    ++depth;
                } else if (lexed[callee].kind == TokenKind::Less && --depth == 0) {
                    break;
                }
                --callee;
            }
            if (callee == 0) {
                continue;
            }
            --callee;
        }
        if (lexed[callee].kind != TokenKind::Identifier) {
            continue;
        }
        auto occurrence = occurrence_at(file, lexed[callee].span.begin);
        if (!occurrence || !occurrence->symbol.declaration) {
            continue;
        }
        auto declaration = occurrence->symbol.declaration;
        auto kind = c.ast[declaration].kind;
        SignatureHelp help;
        help.declaration = declaration;
        std::vector<std::string> parameters;
        if (kind == NodeKind::Function) {
            help.label = declaration_text(declaration);
            for (auto parameter : c.ast.children(declaration)) {
                if (c.ast[parameter].kind == NodeKind::Parameter) {
                    parameters.push_back(declaration_text(parameter));
                }
            }
        } else if (kind == NodeKind::Struct) {
            help.label = std::string(c.atoms.get(c.ast[declaration].name)) + "(";
            for (auto member : c.ast.children(declaration)) {
                if (c.ast[member].kind == NodeKind::Field) {
                    auto annotation = c.ast[member].annotation();
                    std::string part(c.atoms.get(c.ast[member].name));
                    if (annotation) {
                        auto span = extent(annotation);
                        part += ": " + std::string(c.sources.text(span));
                    }
                    if (auto value = c.ast[member].initializer()) {
                        part += " = " + std::string(c.sources.text(extent(value)));
                    }
                    help.label += (parameters.empty() ? "" : ", ") + part;
                    parameters.push_back(part);
                }
            }
            help.label += ")";
        } else if (kind == NodeKind::EnumCase) {
            help.label = declaration_text(declaration);
            for (auto payload : c.ast.children(declaration)) {
                parameters.emplace_back(c.sources.text(extent(payload)));
            }
        } else {
            continue;
        }
        size_t from = help.label.find('(');
        for (const auto& parameter : parameters) {
            auto at = help.label.find(parameter, from == std::string::npos ? 0 : from);
            if (at == std::string::npos) {
                continue;
            }
            help.parameters.emplace_back(static_cast<uint32_t>(at),
                                         static_cast<uint32_t>(at + parameter.size()));
            from = at + parameter.size();
        }
        std::vector<std::string_view> labels(1);
        unsigned depth = 0;
        bool starting = true;
        for (size_t i = paren + 1; i < lexed.size() && lexed[i].span.begin < offset; ++i) {
            auto token = lexed[i].kind;
            if (token == TokenKind::Newline) {
                continue;
            }
            if (starting && token == TokenKind::Identifier && i + 1 < lexed.size() &&
                lexed[i + 1].kind == TokenKind::Colon && lexed[i + 1].span.begin < offset) {
                labels.back() = c.atoms.get(lexed[i].atom);
            }
            starting = false;
            if (token == TokenKind::LParen || token == TokenKind::LBracket ||
                token == TokenKind::LBrace) {
                ++depth;
            } else if (token == TokenKind::RParen || token == TokenKind::RBracket ||
                       token == TokenKind::RBrace) {
                depth = depth ? depth - 1 : 0;
            } else if (token == TokenKind::Comma && depth == 0) {
                labels.emplace_back();
                starting = true;
            }
        }
        help.active = static_cast<uint32_t>(labels.size() - 1);
        if (trailing) {
            help.active = parameters.empty() ? 0 : static_cast<uint32_t>(parameters.size() - 1);
        } else if (kind == NodeKind::Function || kind == NodeKind::Struct) {
            std::vector<NodeId> declared;
            for (auto child : c.ast.children(declaration)) {
                if (c.ast[child].kind == NodeKind::Parameter ||
                    c.ast[child].kind == NodeKind::Field) {
                    declared.push_back(child);
                }
            }
            auto label_of = [&](NodeId parameter) {
                return kind == NodeKind::Struct ? c.atoms.get(c.ast[parameter].name)
                                                : argument_label(c, parameter);
            };
            size_t next = 0;
            for (auto label : labels) {
                auto slot = next;
                while (slot < declared.size() && c.ast[declared[slot]].initializer() &&
                       label_of(declared[slot]) != label) {
                    ++slot;
                }
                help.active = static_cast<uint32_t>(
                    slot < declared.size() && label_of(declared[slot]) == label ? slot : next);
                next = help.active + 1;
            }
        }
        return help;
    }
    return std::nullopt;
}
}
