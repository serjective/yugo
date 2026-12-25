#include "internal.h"

#include <algorithm>
#include <set>

namespace yugo::ide {
namespace {
bool identifier(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
}
std::string collapse(std::string_view text) {
    std::string result;
    bool space = false;
    for (char c : text) {
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            space = !result.empty();
            continue;
        }
        if (space) {
            result += ' ';
            space = false;
        }
        result += c;
    }
    return result;
}
uint32_t modifier_start(std::string_view text, uint32_t keyword) {
    auto line = keyword;
    while (line > 0 && text[line - 1] != '\n' && text[line - 1] != '\r' && text[line - 1] != '{' &&
           text[line - 1] != '}' && text[line - 1] != ';') {
        --line;
    }
    auto prefix = text.substr(line, keyword - line);
    for (char c : prefix) {
        if (!identifier(c) && c != ' ' && c != '\t' && c != '@' && c != '(' && c != ')' &&
            c != '"' && c != ',' && c != '.') {
            return keyword;
        }
    }
    auto first = prefix.find_first_not_of(" \t");
    return first == std::string_view::npos ? keyword : line + static_cast<uint32_t>(first);
}
}

std::string Snapshot::type_text(sem::TypeId type, const TypeTextOptions& options) const {
    const auto& c = *compilation_;
    if (!type || type.value >= c.semantics.types.size()) {
        return "<unknown>";
    }
    std::set<std::string_view> modules;
    for (size_t i = 1; i < c.source_modules.size(); ++i) {
        modules.insert(c.source_modules[i].name);
    }
    std::string_view context;
    if (options.context && options.context.value < c.file_scopes.size()) {
        context = c.source_modules[c.file_scopes[options.context.value].module.value].name;
    }
    const auto& name = c.semantics.types[type].name;
    std::string result;
    for (size_t i = 0; i < name.size();) {
        if (!identifier(name[i])) {
            result += name[i++];
            continue;
        }
        auto end = i;
        while (end < name.size() && identifier(name[end])) {
            ++end;
        }
        // Dependency module keys continue past the identifier: `json@1`, `json/lexer`.
        if (end < name.size() && (name[end] == '@' || name[end] == '/' || name[end] == '~')) {
            auto key_end = end;
            while (key_end < name.size() &&
                   (identifier(name[key_end]) || name[key_end] == '@' || name[key_end] == '/' ||
                    name[key_end] == '~' || name[key_end] == '-')) {
                ++key_end;
            }
            if (key_end < name.size() && name[key_end] == '.' &&
                modules.contains(std::string_view(name.data() + i, key_end - i))) {
                end = key_end;
            }
        }
        std::string_view word(name.data() + i, end - i);
        bool qualifier = end < name.size() && name[end] == '.' && modules.contains(word);
        if (qualifier && (!options.qualify || word == context)) {
            i = end + 1;
            continue;
        }
        result += word == "i64" ? "Int" : word == "u64" ? "UInt" : std::string(word);
        i = end;
    }
    return result;
}

std::string Snapshot::synthesized_text(NodeId id) const {
    const auto& c = *compilation_;
    const auto& node = c.ast[id];
    std::string text = node.modifiers & Public    ? "public "
                       : node.modifiers & Package ? "package "
                                                  : "";
    text += node.modifiers & Static ? "static " : "";
    text += node.modifiers & CompileTime ? "const func " : "func ";
    text += c.atoms.get(node.name);
    text += "(";
    for (const auto& function : c.semantics.functions) {
        if (function.syntax != id) {
            continue;
        }
        bool first = true;
        for (const auto& parameter : function.parameters) {
            if (parameter.name == "self") {
                continue;
            }
            text += first ? "" : ", ";
            text += parameter.label == parameter.name ? parameter.name
                                                      : parameter.label + " " + parameter.name;
            text += ": " + type_text(parameter.type, {node.span.file});
            first = false;
        }
        return text + ") -> " + type_text(function.result, {node.span.file});
    }
    return text + ")";
}
std::string Snapshot::declaration_text(NodeId id) const {
    const auto& c = *compilation_;
    const auto& node = c.ast[id];
    if (!node.span.file) {
        return {};
    }
    std::string_view text = c.sources.file(node.span.file).text;
    auto range = [&](uint32_t begin, uint32_t end) {
        end = std::min<uint32_t>(end, static_cast<uint32_t>(text.size()));
        return begin < end ? collapse(text.substr(begin, end - begin)) : std::string();
    };
    auto whole = extent(id);
    auto typed = [&](std::string_view keyword) {
        auto symbol = symbol_of(id);
        auto type = symbol ? type_of(*symbol) : sem::TypeId{};
        std::string result(keyword);
        result += c.atoms.get(node.name);
        if (type) {
            result += ": " + type_text(type, {node.span.file});
        }
        return result;
    };
    switch (node.kind) {
    case NodeKind::ModelOperation:
    case NodeKind::ModelPredicate:
    case NodeKind::Function: {
        if (c.semantics.synthesized.contains(id.value)) {
            return synthesized_text(id);
        }
        auto end = node.body() ? c.ast[node.body()].span.begin : whole.end;
        // A requirement with no result annotation can end at the last parameter
        // in the node index. Include the closing delimiter in its display only.
        if (node.kind == NodeKind::Function && !node.body() && !node.return_type() &&
            !node.effects() && !node.constraints.count && !node.contracts.count) {
            const auto& stream = tokens(node.span.file);
            auto next = std::lower_bound(
                stream.begin(), stream.end(), end,
                [](const Token& token, uint32_t offset) { return token.span.begin < offset; });
            while (next != stream.end() &&
                   (next->kind == TokenKind::LParen || next->kind == TokenKind::Newline ||
                    next->kind == TokenKind::Comma || next->kind == TokenKind::Greater ||
                    next->kind == TokenKind::ShiftRight)) {
                ++next;
            }
            if (next != stream.end() && next->kind == TokenKind::RParen) {
                end = next->span.end;
            }
        }
        return range(modifier_start(text, node.span.begin), end);
    }
    case NodeKind::Struct:
    case NodeKind::Enum:
    case NodeKind::SpecModel:
    case NodeKind::SpecRefinement:
    case NodeKind::Protocol:
    case NodeKind::Extension: {
        auto brace = text.find('{', node.name_offset ? node.name_offset : node.span.begin);
        auto end = brace == std::string_view::npos ? whole.end : static_cast<uint32_t>(brace);
        return range(modifier_start(text, node.span.begin), end);
    }
    case NodeKind::Field: {
        auto end = node.initializer()  ? extent(node.initializer()).end
                   : node.annotation() ? extent(node.annotation()).end
                                       : whole.end;
        return range(modifier_start(text, node.span.begin), end);
    }
    case NodeKind::Global: {
        auto begin = modifier_start(text, node.span.begin);
        auto end = node.annotation() ? extent(node.annotation()).end : whole.end;
        // The signature omits the initializer, so make its inferred length explicit.
        auto annotation = node.annotation();
        while (annotation && (c.ast[annotation].marks & Grouped)) {
            annotation = c.ast[annotation].grouped_type();
        }
        auto size = annotation ? c.ast[annotation].extent() : NodeId{};
        if (size && c.ast[size].kind == NodeKind::InferredArgument) {
            auto type = type_of({SymbolKind::Global, id});
            if (type && c.semantics.types[type].kind == sem::TypeKind::Array) {
                auto offset = c.ast[size].span.end;
                return range(begin, offset) + " " +
                       std::to_string(c.semantics.types.array(type).count.value) +
                       range(offset, end);
            }
        }
        return range(begin, end);
    }
    case NodeKind::AssociatedBinding:
        return range(modifier_start(text, node.span.begin), whole.end);
    case NodeKind::Constant: {
        auto end = node.initializer() ? extent(node.initializer()).end : whole.end;
        return range(modifier_start(text, node.span.begin), end);
    }
    case NodeKind::EnumCase: {
        auto written = range(whole.begin, whole.end);
        return written.starts_with("case ") ? written : "case " + written;
    }
    case NodeKind::Import:
        return "import " + range(whole.begin, whole.end);
    case NodeKind::Binding:
        return typed(node.marks & Mutable ? "var " : "let ");
    case NodeKind::Pattern:
    case NodeKind::PatternBinding:
        return typed(node.op == TokenKind::Var ? "var " : "let ");
    case NodeKind::For:
        return typed("for ");
    case NodeKind::Parameter: {
        auto written = range(whole.begin, whole.end);
        return written.empty() ? typed("") : written;
    }
    default:
        return range(whole.begin, whole.end);
    }
}

std::string Snapshot::documentation(NodeId id) const {
    const auto& c = *compilation_;
    const auto& node = c.ast[id];
    auto file = node.span.file;
    if (!file) {
        return {};
    }
    std::string_view text = c.sources.file(file).text;
    auto start = modifier_start(text, node.span.begin);
    for (auto attribute : c.ast.children(node.attributes)) {
        // An attribute's span is its name; its '@' precedes it.
        auto name = c.ast[attribute].span.begin;
        start = std::min(start, name > 0 ? name - 1 : 0u);
    }
    const auto& lines = c.sources.file(file).lines;
    auto line_of = [&](uint32_t offset) {
        return static_cast<size_t>(std::upper_bound(lines.begin(), lines.end(), offset) -
                                   lines.begin() - 1);
    };
    auto line = line_of(start);
    const auto& all = comments(file);
    std::vector<std::string> collected;
    for (auto it = std::lower_bound(
             all.begin(), all.end(), start,
             [](const SourceSpan& span, uint32_t offset) { return span.begin < offset; });
         it != all.begin() && line > 0;) {
        --it;
        auto comment_line = line_of(it->begin);
        auto leading = text.substr(lines[comment_line], it->begin - lines[comment_line]);
        auto body = text.substr(it->begin, it->end - it->begin);
        if (comment_line + 1 != line ||
            leading.find_first_not_of(" \t") != std::string_view::npos || !body.starts_with("//")) {
            break;
        }
        body.remove_prefix(body.starts_with("///") ? 3 : 2);
        if (body.starts_with(' ')) {
            body.remove_prefix(1);
        }
        collected.emplace_back(body);
        line = comment_line;
    }
    std::string result;
    for (auto it = collected.rbegin(); it != collected.rend(); ++it) {
        if (!result.empty()) {
            result += '\n';
        }
        result += *it;
    }
    return result;
}
}
