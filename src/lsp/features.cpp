#include "internal.h"
#include "yugo/format.h"
#include "yugo/syntax.h"
#include "yugo/token.h"

#include <algorithm>
#include <cctype>
#include <set>

namespace yugo::lsp {
namespace {
json::Value object_with(std::string key, json::Value value) {
    auto result = json::Value::object();
    result.set(std::move(key), std::move(value));
    return result;
}
const json::Value& field(const json::Value& value, std::string_view key) {
    static const json::Value empty = json::Value::object();
    const auto* found = value.find(key);
    return found ? *found : empty;
}
uint32_t offset(const Target& target, const json::Value& params, PositionEncoding encoding) {
    auto position = position_from_json(params.find("position"));
    if (!position) {
        throw RequestError{errors::invalid_params, "L0004: the request needs a position"};
    }
    const auto& sources = target.analysis->compilation().sources;
    return sources.offset_at(target.file, *position, encoding)
        .value_or(static_cast<uint32_t>(sources.file(target.file).text.size()));
}
bool standard_module(std::string_view name) {
    return standard_module_name(name) || name == "builtin" || name == "target";
}
struct Locations {
    const Compilation& c;
    std::map<std::string, std::string> uris;
    PositionEncoding encoding;

    std::optional<std::string> uri(FileId file) const {
        if (!file) {
            return std::nullopt;
        }
        const auto& name = c.sources.file(file).name;
        if (auto found = uris.find(name); found != uris.end()) {
            return found->second;
        }
        if (std::filesystem::path(name).is_absolute()) {
            return uri_from_path(name);
        }
        return std::nullopt;
    }
    std::optional<json::Value> location(SourceSpan span) const {
        auto target = uri(span.file);
        if (!target) {
            return std::nullopt;
        }
        auto result = json::Value::object();
        result.set("uri", *target);
        result.set("range", range_json(c.sources, span, encoding));
        return result;
    }
};
Locations locations(Server::State& state, const Compilation& c) {
    Locations result{c, {}, state.encoding};
    std::lock_guard lock(state.mutex);
    for (const auto& [uri, document] : state.documents) {
        result.uris[document.name] = uri;
    }
    return result;
}

int symbol_kind(const Compilation& c, NodeId id, bool member) {
    switch (c.ast[id].kind) {
    case NodeKind::Struct:
    case NodeKind::Extension:
        return 23;
    case NodeKind::Enum:
        return 10;
    case NodeKind::Protocol:
        return 11;
    case NodeKind::Function:
        return member ? 6 : 12;
    case NodeKind::Deinit:
        return 9;
    case NodeKind::Field:
        return 8;
    case NodeKind::EnumCase:
        return 22;
    case NodeKind::Global:
        return 13;
    case NodeKind::Constant:
        return 14;
    case NodeKind::Import:
        return 2;
    case NodeKind::AssociatedType:
    case NodeKind::AssociatedBinding:
        return 26;
    case NodeKind::AttributeDeclaration:
        return 5;
    default:
        return 0;
    }
}
json::Value document_symbols(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    std::function<std::optional<json::Value>(NodeId, bool)> convert =
        [&](NodeId id, bool member) -> std::optional<json::Value> {
        auto kind = symbol_kind(c, id, member);
        if (!kind) {
            return std::nullopt;
        }
        auto extent = snapshot.extent(id);
        auto selection = snapshot.name_span(id).value_or(c.ast[id].span);
        std::string name(c.atoms.get(c.ast[id].name));
        if (c.ast[id].kind == NodeKind::Deinit) {
            name = "deinit";
        } else if (c.ast[id].kind == NodeKind::Extension) {
            name = "extension " + name;
        }
        if (name.empty()) {
            return std::nullopt;
        }
        auto result = json::Value::object();
        result.set("name", name);
        if (auto detail = snapshot.declaration_text(id); !detail.empty() && detail != name) {
            result.set("detail", detail.size() > 200 ? detail.substr(0, 200) + "…" : detail);
        }
        result.set("kind", kind);
        result.set("range", range_json(c.sources, extent, state.encoding));
        result.set("selectionRange", range_json(c.sources, selection, state.encoding));
        auto node_kind = c.ast[id].kind;
        if (node_kind == NodeKind::Struct || node_kind == NodeKind::Enum ||
            node_kind == NodeKind::Protocol || node_kind == NodeKind::Extension) {
            auto children = json::Value::array();
            for (auto child : c.ast.children(id)) {
                if (auto converted = convert(child, true)) {
                    children.push(std::move(*converted));
                }
            }
            result.set("children", std::move(children));
        }
        return result;
    };
    auto result = json::Value::array();
    for (auto root : snapshot.roots(target.file)) {
        if (auto converted = convert(root, false)) {
            result.push(std::move(*converted));
        }
    }
    return result;
}

enum TokenType : int {
    Namespace,
    TypeName,
    StructName,
    EnumName,
    Interface,
    TypeParameter,
    ParameterName,
    Variable,
    Property,
    EnumMember,
    FunctionName,
    MethodName,
    Keyword,
    Comment,
    StringLiteral,
    Number,
    Operator,
    Decorator,
    Macro,
    LabelName,
};
enum TokenModifier : int {
    Declaration = 1,
    Readonly = 2,
    StaticModifier = 4,
    AsyncModifier = 8,
    DefaultLibrary = 16,
    MutableModifier = 32,
};
bool matrix_product(const std::vector<Token>& lexed, size_t index) {
    if (index == 0) {
        return false;
    }
    switch (lexed[index - 1].kind) {
    case TokenKind::Identifier:
    case TokenKind::Integer:
    case TokenKind::Floating:
    case TokenKind::String:
    case TokenKind::StringTail:
    case TokenKind::Character:
    case TokenKind::Byte:
    case TokenKind::True:
    case TokenKind::False:
    case TokenKind::RParen:
    case TokenKind::RBracket:
        return true;
    default:
        return false;
    }
}
bool operator_token(TokenKind kind) {
    switch (kind) {
    case TokenKind::Plus:
    case TokenKind::Minus:
    case TokenKind::Star:
    case TokenKind::Slash:
    case TokenKind::Percent:
    case TokenKind::Equal:
    case TokenKind::EqualEqual:
    case TokenKind::BangEqual:
    case TokenKind::Less:
    case TokenKind::Greater:
    case TokenKind::LessEqual:
    case TokenKind::GreaterEqual:
    case TokenKind::AndAnd:
    case TokenKind::OrOr:
    case TokenKind::Bang:
    case TokenKind::Amp:
    case TokenKind::Pipe:
    case TokenKind::Caret:
    case TokenKind::Tilde:
    case TokenKind::ShiftLeft:
    case TokenKind::ShiftRight:
    case TokenKind::AddAssign:
    case TokenKind::SubAssign:
    case TokenKind::MulAssign:
    case TokenKind::DivAssign:
    case TokenKind::RemAssign:
    case TokenKind::AndAssign:
    case TokenKind::OrAssign:
    case TokenKind::XorAssign:
    case TokenKind::ShlAssign:
    case TokenKind::ShrAssign:
    case TokenKind::WrapAddAssign:
    case TokenKind::WrapSubAssign:
    case TokenKind::WrapMulAssign:
    case TokenKind::RangeOpen:
    case TokenKind::RangeClosed:
    case TokenKind::Arrow:
    case TokenKind::Question:
    case TokenKind::WrapAdd:
    case TokenKind::WrapSub:
    case TokenKind::WrapMul:
    case TokenKind::Implies:
        return true;
    default:
        return false;
    }
}
struct Classified {
    SourceSpan span;
    int type = 0, modifiers = 0;
};
std::optional<Classified> classify(const ide::Snapshot& snapshot, const ide::Occurrence& use) {
    const auto& c = snapshot.compilation();
    const auto& declaration = c.ast[use.symbol.declaration];
    int type = Variable, modifiers = use.declaration ? Declaration : 0;
    switch (use.symbol.kind) {
    case ide::SymbolKind::Module:
        type = Namespace;
        break;
    case ide::SymbolKind::Type:
        type = declaration.kind == NodeKind::Enum ? EnumName : StructName;
        break;
    case ide::SymbolKind::TypeAlias:
        type = TypeName;
        break;
    case ide::SymbolKind::Protocol:
        type = Interface;
        break;
    case ide::SymbolKind::GenericParameter:
    case ide::SymbolKind::AssociatedType:
        type = TypeParameter;
        break;
    case ide::SymbolKind::Parameter:
        type = ParameterName;
        modifiers |= declaration.modifiers & (Inout | Out) ? MutableModifier : Readonly;
        break;
    case ide::SymbolKind::Local:
    case ide::SymbolKind::Capture:
        modifiers |= declaration.marks & Mutable ? MutableModifier : Readonly;
        break;
    case ide::SymbolKind::Global:
        modifiers |= StaticModifier | (declaration.marks & Mutable ? MutableModifier : Readonly);
        break;
    case ide::SymbolKind::Constant:
        modifiers |= Readonly;
        break;
    case ide::SymbolKind::Field:
        type = Property;
        modifiers |= declaration.marks & Mutable ? MutableModifier : Readonly;
        break;
    case ide::SymbolKind::Case:
        type = EnumMember;
        break;
    case ide::SymbolKind::Function:
        type = FunctionName;
        break;
    case ide::SymbolKind::Method:
        type = MethodName;
        if (declaration.modifiers & Static) {
            modifiers |= StaticModifier;
        }
        break;
    case ide::SymbolKind::Attribute:
        type = Decorator;
        break;
    case ide::SymbolKind::Label:
        type = LabelName;
        break;
    }
    if (declaration.modifiers & Async && use.symbol.kind != ide::SymbolKind::Label) {
        modifiers |= AsyncModifier;
    }
    // Compiler-provided entities have no declaration; the standard library's do.
    if (!use.symbol.declaration || standard_module(snapshot.module_of(declaration.span.file))) {
        modifiers |= DefaultLibrary;
    }
    return Classified{use.span, type, modifiers};
}
json::Value semantic_tokens(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    auto file = target.file;
    const auto& text = c.sources.file(file).text;
    std::vector<Classified> tokens;
    // Resolved names first: they decide contextual words and identifiers.
    const auto& uses = snapshot.occurrences_in(file);
    for (const auto& use : uses) {
        // One token per name: a shorthand capture's name is classified as the capture.
        if (auto classified = classify(snapshot, use);
            classified && (tokens.empty() || tokens.back().span.begin != classified->span.begin)) {
            tokens.push_back(*classified);
        }
    }
    std::vector<uint32_t> named;
    for (const auto& token : tokens) {
        named.push_back(token.span.begin);
    }
    std::sort(named.begin(), named.end());
    auto contextual = contextual_words();
    const auto& lexed = snapshot.tokens(file);
    for (size_t i = 0; i < lexed.size(); ++i) {
        const auto& token = lexed[i];
        if (std::binary_search(named.begin(), named.end(), token.span.begin)) {
            continue;
        }
        auto kind = token.kind;
        int type = -1;
        if (kind == TokenKind::Integer || kind == TokenKind::Floating) {
            type = Number;
        } else if (kind == TokenKind::String || kind == TokenKind::Bytes ||
                   kind == TokenKind::Byte || kind == TokenKind::Character ||
                   kind == TokenKind::StringHead || kind == TokenKind::StringMiddle ||
                   kind == TokenKind::StringTail) {
            type = StringLiteral;
        } else if (kind == TokenKind::Identifier) {
            auto word = c.sources.text(token.span);
            bool directive = i > 0 && lexed[i - 1].kind == TokenKind::Hash;
            bool attribute =
                i > 0 && lexed[i - 1].kind == TokenKind::At && !matrix_product(lexed, i - 1);
            if (directive) {
                type = Macro;
            } else if (attribute) {
                type = Decorator;
            } else if (word == "self" || word == "Self" ||
                       std::find(contextual.begin(), contextual.end(), word) != contextual.end()) {
                type = Keyword;
            }
        } else if (kind == TokenKind::At && matrix_product(lexed, i)) {
            type = Operator;
        } else if (kind == TokenKind::Hash || kind == TokenKind::At) {
            type = kind == TokenKind::Hash ? Macro : Decorator;
        } else if (operator_token(kind)) {
            type = Operator;
        } else if (kind != TokenKind::Newline && kind != TokenKind::End &&
                   !std::string(spelling(kind)).empty()) {
            auto word = spelling(kind);
            bool alphabetic = !word.empty() && word.front() >= 'a' && word.front() <= 'z';
            if (alphabetic && word.find(' ') == std::string_view::npos) {
                type = Keyword;
            }
        }
        if (type >= 0) {
            tokens.push_back({token.span, type, 0});
        }
    }
    for (const auto& comment : snapshot.comments(file)) {
        tokens.push_back({comment, Comment, 0});
    }
    std::sort(tokens.begin(), tokens.end(),
              [](const Classified& a, const Classified& b) { return a.span.begin < b.span.begin; });
    // Relative encoding; tokens never span lines (clients may not support it).
    auto data = json::Value::array();
    LineCharacter previous;
    uint32_t last_end = 0;
    for (const auto& token : tokens) {
        if (token.span.begin < last_end) {
            continue;
        }
        last_end = token.span.end;
        auto begin = token.span.begin;
        while (begin < token.span.end) {
            auto end = begin;
            while (end < token.span.end && text[end] != '\n' && text[end] != '\r') {
                ++end;
            }
            if (end > begin) {
                auto start = c.sources.line_character(file, begin, state.encoding);
                auto stop = c.sources.line_character(file, end, state.encoding);
                data.push(start.line - previous.line);
                data.push(start.line == previous.line ? start.character - previous.character
                                                      : start.character);
                data.push(stop.character - start.character);
                data.push(token.type);
                data.push(token.modifiers);
                previous = start;
            }
            begin = end;
            while (begin < token.span.end && (text[begin] == '\n' || text[begin] == '\r')) {
                ++begin;
            }
        }
    }
    auto result = json::Value::object();
    result.set("data", std::move(data));
    return result;
}

json::Value hover(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    auto at = offset(target, request.params, state.encoding);
    std::string markdown;
    SourceSpan range;
    if (auto use = snapshot.occurrence_at(target.file, at); use && use->symbol.declaration) {
        range = use->span;
        auto declaration = snapshot.declaration_text(use->symbol.declaration);
        if (!declaration.empty()) {
            markdown = "```yugo\n" + declaration + "\n```";
        }
        auto type = snapshot.type_of(use->symbol);
        bool shows_type = use->symbol.kind == ide::SymbolKind::Parameter ||
                          use->symbol.kind == ide::SymbolKind::Field ||
                          use->symbol.kind == ide::SymbolKind::Capture;
        if (type && shows_type && declaration.find(':') == std::string::npos) {
            markdown += "\n\n`" + snapshot.type_text(type, {target.file}) + "`";
        }
        if (auto documentation = snapshot.documentation(use->symbol.declaration);
            !documentation.empty()) {
            markdown += "\n\n" + documentation;
        }
        auto module = snapshot.module_of(c.ast[use->symbol.declaration].span.file);
        if (!module.empty() && module != snapshot.module_of(target.file)) {
            markdown += "\n\n*module* `" + std::string(module) + "`";
        }
    } else {
        auto path = snapshot.path_at(target.file, at);
        for (auto it = path.rbegin(); it != path.rend() && markdown.empty(); ++it) {
            if (it->value >= c.semantics.info.size()) {
                continue;
            }
            auto type = c.semantics.info[it->value].type;
            auto kind = c.ast[*it].kind;
            bool expression = kind != NodeKind::Block && kind != NodeKind::Function &&
                              kind != NodeKind::Struct && kind != NodeKind::Enum &&
                              kind != NodeKind::Protocol && kind != NodeKind::Extension &&
                              kind != NodeKind::Type;
            if (type && expression) {
                markdown = "```yugo\n" + snapshot.type_text(type, {target.file}) + "\n```";
                range = snapshot.extent(*it);
            }
        }
    }
    if (auto origins = snapshot.handler_origins(target.file, at, false); !origins.empty()) {
        auto handlers = snapshot.handler_text(origins);
        markdown += (markdown.empty() ? "" : "\n\n") + handlers;
        if (!range.end) {
            range = c.ast[snapshot.node_at(target.file, at)].span;
        }
    }
    if (markdown.empty()) {
        return nullptr;
    }
    if (markdown.size() > 16384) {
        markdown.resize(16384);
    }
    auto contents = json::Value::object();
    contents.set("kind", "markdown");
    contents.set("value", std::move(markdown));
    auto result = json::Value::object();
    result.set("contents", std::move(contents));
    result.set("range", range_json(c.sources, range, state.encoding));
    return result;
}
std::optional<json::Value> foreign_location(const Analysis& analysis, SourceSpan span,
                                            PositionEncoding encoding) {
    if (!analysis.source_origin || !span.file) {
        return {};
    }
    const auto& sources = analysis.compilation().sources;
    auto origin = analysis.source_origin(sources.file(span.file).name, sources.position(span).line);
    if (!origin) {
        return {};
    }
    std::string error;
    auto contents = read_file(origin->file, error, 16 * 1024 * 1024);
    if (!contents) {
        return {};
    }
    auto lines = line_starts(*contents);
    if (!origin->line || origin->line > lines.size()) {
        return {};
    }
    uint32_t offset =
        std::min<uint64_t>(contents->size(), lines[origin->line - 1] + origin->column - 1);
    auto position = line_character(*contents, lines, offset, encoding);
    auto start = json::Value::object();
    start.set("line", position.line);
    start.set("character", position.character);
    auto range = json::Value::object();
    range.set("start", start);
    range.set("end", std::move(start));
    auto location = json::Value::object();
    location.set("uri", uri_from_path(origin->file));
    location.set("range", std::move(range));
    return location;
}
json::Value definition(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    auto use = snapshot.occurrence_at(target.file, offset(target, request.params, state.encoding));
    if (!use) {
        return nullptr;
    }
    auto where = locations(state, snapshot.compilation());
    auto span = snapshot.definition(use->symbol);
    auto location = span ? foreign_location(*target.analysis, *span, state.encoding) : std::nullopt;
    if (!location && span) {
        location = where.location(*span);
    }
    return location ? *location : json::Value(nullptr);
}
json::Value type_definition(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    auto at = offset(target, request.params, state.encoding);
    sem::TypeId type;
    if (auto use = snapshot.occurrence_at(target.file, at)) {
        type = snapshot.type_of(use->symbol);
    }
    if (!type) {
        auto node = snapshot.node_at(target.file, at);
        if (node && node.value < c.semantics.info.size()) {
            type = c.semantics.info[node.value].type;
        }
    }
    auto declaration = snapshot.type_declaration(type);
    if (!declaration) {
        return nullptr;
    }
    auto where = locations(state, c);
    auto span = snapshot.name_span(declaration).value_or(c.ast[declaration].span);
    auto location = foreign_location(*target.analysis, span, state.encoding);
    if (!location) {
        location = where.location(span);
    }
    return location ? *location : json::Value(nullptr);
}
json::Value references(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    auto use = snapshot.occurrence_at(target.file, offset(target, request.params, state.encoding));
    auto result = json::Value::array();
    if (!use) {
        return result;
    }
    bool declaration =
        field(request.params, "context").bool_field("includeDeclaration").value_or(true);
    auto where = locations(state, snapshot.compilation());
    for (const auto& occurrence : snapshot.references(use->symbol)) {
        if (occurrence.declaration && !declaration) {
            continue;
        }
        if (auto location = where.location(occurrence.span)) {
            result.push(std::move(*location));
        }
    }
    return result;
}
json::Value document_highlight(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    auto at = offset(target, request.params, state.encoding);
    auto result = json::Value::array();
    if (auto origins = snapshot.handler_origins(target.file, at, true); !origins.empty()) {
        auto highlight = [&](SourceSpan span, int kind) {
            auto item = json::Value::object();
            item.set("range", range_json(c.sources, span, state.encoding));
            item.set("kind", kind);
            result.push(std::move(item));
        };
        for (auto origin : origins) {
            const auto& binding = c.ast[origin];
            if (binding.kind == NodeKind::ProvideBinding && binding.span.file == target.file) {
                highlight(snapshot.extent(binding.annotation()), 3);
            }
        }
        std::vector<std::pair<uint32_t, SourceSpan>> uses;
        for (const auto& [node, provided] : c.semantics.evidence_origins) {
            bool served = std::any_of(provided.begin(), provided.end(), [&](NodeId origin) {
                return std::find(origins.begin(), origins.end(), origin) != origins.end();
            });
            const auto& syntax = c.ast[NodeId{node}];
            if (!served || syntax.span.file != target.file || syntax.kind == NodeKind::Unary) {
                continue;
            }
            auto span = syntax.kind == NodeKind::Call && syntax.callee()
                            ? snapshot.extent(syntax.callee())
                            : syntax.span;
            uses.emplace_back(span.begin, span);
        }
        std::sort(uses.begin(), uses.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        for (const auto& [begin, span] : uses) {
            (void)begin;
            highlight(span, 2);
        }
        return result;
    }
    auto use = snapshot.occurrence_at(target.file, at);
    if (!use) {
        return result;
    }
    for (const auto& occurrence : snapshot.occurrences_in(target.file)) {
        if (!(occurrence.symbol == use->symbol)) {
            continue;
        }
        auto item = json::Value::object();
        item.set("range", range_json(c.sources, occurrence.span, state.encoding));
        item.set("kind", occurrence.write ? 3 : 2);
        result.push(std::move(item));
    }
    return result;
}

json::Value folding_ranges(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    auto file = target.file;
    const auto& text = c.sources.file(file).text;
    std::vector<std::tuple<uint32_t, uint32_t, std::string>> ranges;
    auto line = [&](uint32_t at) {
        return c.sources.line_character(file, at, state.encoding).line;
    };
    std::vector<NodeId> stack(snapshot.roots(file).rbegin(), snapshot.roots(file).rend());
    while (!stack.empty()) {
        auto id = stack.back();
        stack.pop_back();
        auto kind = c.ast[id].kind;
        if (kind == NodeKind::Block || kind == NodeKind::Struct || kind == NodeKind::Enum ||
            kind == NodeKind::Protocol || kind == NodeKind::Extension || kind == NodeKind::Switch ||
            kind == NodeKind::SwitchExpression || kind == NodeKind::Closure ||
            kind == NodeKind::Select) {
            auto extent = snapshot.extent(id);
            auto first = line(extent.begin), last = line(extent.end);
            if (extent.end > 0 && text[extent.end - 1] == '}' && last > first) {
                --last;
            }
            if (last > first) {
                ranges.emplace_back(first, last, "");
            }
        }
        c.ast.for_each_child(id, [&](NodeId child) {
            if (snapshot.parent(child) == id) {
                stack.push_back(child);
            }
        });
    }
    auto runs = [&](std::vector<uint32_t> lines, const std::string& kind) {
        std::sort(lines.begin(), lines.end());
        for (size_t i = 0; i < lines.size();) {
            auto j = i;
            while (j + 1 < lines.size() && lines[j + 1] == lines[j] + 1) {
                ++j;
            }
            if (j > i) {
                ranges.emplace_back(lines[i], lines[j], kind);
            }
            i = j + 1;
        }
    };
    std::vector<uint32_t> comment_lines, import_lines;
    for (const auto& comment : snapshot.comments(file)) {
        auto first = line(comment.begin), last = line(comment.end);
        if (last > first) {
            ranges.emplace_back(first, last, "comment");
        } else {
            comment_lines.push_back(first);
        }
    }
    for (auto root : snapshot.roots(file)) {
        if (c.ast[root].kind == NodeKind::Import) {
            import_lines.push_back(line(c.ast[root].span.begin));
        }
    }
    runs(comment_lines, "comment");
    runs(import_lines, "imports");
    std::sort(ranges.begin(), ranges.end());
    ranges.erase(std::unique(ranges.begin(), ranges.end()), ranges.end());
    auto result = json::Value::array();
    for (const auto& [first, last, kind] : ranges) {
        auto item = json::Value::object();
        item.set("startLine", first);
        item.set("endLine", last);
        if (!kind.empty()) {
            item.set("kind", kind);
        }
        result.push(std::move(item));
    }
    return result;
}
json::Value selection_ranges(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    const auto* positions = request.params.find("positions");
    if (!positions || !positions->is_array()) {
        throw RequestError{errors::invalid_params, "L0004: selectionRange needs positions"};
    }
    auto result = json::Value::array();
    for (const auto& position : positions->items()) {
        auto lc = position_from_json(&position);
        if (!lc) {
            throw RequestError{errors::invalid_params, "L0004: invalid position"};
        }
        auto at = c.sources.offset_at(target.file, *lc, state.encoding).value_or(0);
        std::vector<SourceSpan> spans;
        for (auto node : snapshot.path_at(target.file, at)) {
            spans.push_back(snapshot.extent(node));
        }
        if (auto use = snapshot.occurrence_at(target.file, at)) {
            spans.push_back(use->span);
        }
        if (spans.empty()) {
            spans.push_back({target.file, at, at});
        }
        json::Value chain(nullptr);
        SourceSpan outer{};
        for (const auto& span : spans) {
            if (!chain.is_null() && span == outer) {
                continue;
            }
            auto item = json::Value::object();
            item.set("range", range_json(c.sources, span, state.encoding));
            if (!chain.is_null()) {
                item.set("parent", std::move(chain));
            }
            chain = std::move(item);
            outer = span;
        }
        result.push(std::move(chain));
    }
    return result;
}

int completion_kind(const ide::Snapshot& snapshot, const ide::Completion& item) {
    switch (item.kind) {
    case ide::Completion::Kind::Keyword:
        return 14;
    case ide::Completion::Kind::BuiltinType:
        return 22;
    case ide::Completion::Kind::Module:
        return 9;
    case ide::Completion::Kind::Intrinsic:
        return item.symbol.kind == ide::SymbolKind::Field ? 5 : 3;
    case ide::Completion::Kind::Symbol:
        break;
    }
    switch (item.symbol.kind) {
    case ide::SymbolKind::Module:
        return 9;
    case ide::SymbolKind::Type:
        return snapshot.compilation().ast[item.symbol.declaration].kind == NodeKind::Enum ? 13 : 22;
    case ide::SymbolKind::TypeAlias:
        return 22;
    case ide::SymbolKind::Protocol:
        return 8;
    case ide::SymbolKind::Function:
        return 3;
    case ide::SymbolKind::Method:
        return 2;
    case ide::SymbolKind::Field:
        return 5;
    case ide::SymbolKind::Case:
        return 20;
    case ide::SymbolKind::Constant:
        return 21;
    case ide::SymbolKind::GenericParameter:
    case ide::SymbolKind::AssociatedType:
        return 25;
    case ide::SymbolKind::Attribute:
        return 7;
    default:
        return 6;
    }
}
char completion_rank(const ide::Completion& item) {
    switch (item.kind) {
    case ide::Completion::Kind::Keyword:
        return '5';
    case ide::Completion::Kind::BuiltinType:
    case ide::Completion::Kind::Intrinsic:
        return '4';
    case ide::Completion::Kind::Module:
        return '3';
    case ide::Completion::Kind::Symbol:
        break;
    }
    auto kind = item.symbol.kind;
    if (kind == ide::SymbolKind::Local || kind == ide::SymbolKind::Parameter ||
        kind == ide::SymbolKind::Capture) {
        return '0';
    }
    if (kind == ide::SymbolKind::Field || kind == ide::SymbolKind::Method ||
        kind == ide::SymbolKind::Case) {
        return '1';
    }
    return '2';
}
std::vector<std::string> importable_modules(Server::State& state, const Analysis& analysis,
                                            std::string_view parent, bool test_file) {
    const auto& unit = analysis.unit;
    std::set<std::string> names;
    if (analysis.project_modules) {
        auto prefix = parent.empty() ? std::string() : std::string(parent) + ".";
        auto add = [&](std::string_view name) {
            if (name.starts_with(prefix)) {
                name.remove_prefix(prefix.size());
                names.emplace(name.substr(0, name.find('.')));
            }
        };
        for (auto name : standard_module_names()) {
            add(name);
        }
        for (const auto& name : analysis.project_modules->names) {
            add(name);
        }
        if (test_file) {
            for (const auto& name : analysis.project_modules->test_only) {
                add(name);
            }
        }
        return {names.begin(), names.end()};
    }
    if (parent.empty()) {
        names.insert(standard_module_names().begin(), standard_module_names().end());
    }
    std::vector<std::pair<std::filesystem::path, bool>> roots;
    std::vector<ModuleAlias> aliases;
    {
        std::lock_guard lock(state.mutex);
        for (auto& root : state.roots_locked()) {
            if (auto alias = parse_module_alias(root.string())) {
                aliases.push_back(std::move(*alias));
            } else {
                roots.emplace_back(std::move(root), true);
            }
        }
    }
    if (unit.project()) {
        roots.emplace_back(std::filesystem::path(unit.name) / "src", false);
    }
    std::filesystem::path relative;
    for (size_t begin = 0; begin < parent.size();) {
        auto end = std::min(parent.find('.', begin), parent.size());
        relative /= std::string(parent.substr(begin, end - begin));
        begin = end + 1;
    }
    for (const auto& alias : aliases) {
        if (parent.empty()) {
            names.insert(alias.name);
        } else if (parent == alias.name || parent.starts_with(alias.name + ".")) {
            // The alias owns this name: only its directory has the nested modules.
            auto below = std::filesystem::path(alias.directory);
            for (auto part = ++relative.begin(); part != relative.end(); ++part) {
                below /= *part;
            }
            roots = {{below, false}};
            relative.clear();
            break;
        }
    }
    for (const auto& [root, files] : roots) {
        std::error_code ec;
        size_t entries = 0;
        for (std::filesystem::directory_iterator it(root / relative, ec), end;
             !ec && it != end && ++entries <= 4096; it.increment(ec)) {
            const auto& path = it->path();
            bool module =
                it->is_directory(ec) || (files && parent.empty() && path.extension() == ".yugo");
            auto name = path.stem().string();
            if (module && !name.empty() && module_path_problem(name).empty()) {
                names.insert(name);
            }
        }
    }
    return {names.begin(), names.end()};
}
json::Value completion(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    auto at = offset(target, request.params, state.encoding);
    auto found = snapshot.completions(target.file, at);
    auto prefix = range_json(c.sources, found.prefix, state.encoding);
    auto items = json::Value::array();
    auto add = [&](std::string label, int kind, std::string detail, char rank, json::Value data) {
        auto item = json::Value::object();
        item.set("label", label);
        item.set("kind", kind);
        if (!detail.empty() && detail != label) {
            item.set("detail", detail.size() > 200 ? detail.substr(0, 200) + "…" : detail);
        }
        item.set("sortText", std::string(1, rank) + label);
        auto edit = json::Value::object();
        edit.set("range", prefix);
        edit.set("newText", label);
        item.set("textEdit", std::move(edit));
        if (!data.is_null()) {
            item.set("data", std::move(data));
        }
        items.push(std::move(item));
    };
    if (found.import_name) {
        auto partial = c.sources.text(found.prefix);
        for (const auto& name :
             importable_modules(state, *target.analysis, found.import_parent,
                                test_source_name(c.sources.file(target.file).name))) {
            if (name.starts_with(partial) &&
                (!found.import_parent.empty() ||
                 standard_module_target_problem(name, c.module.target).empty())) {
                add(name, 9, "", '0', nullptr);
            }
        }
    }
    for (const auto& item : found.items) {
        json::Value data(nullptr);
        if (item.symbol.declaration) {
            data = json::Value::object();
            data.set("uri", target.document.uri);
            data.set("generation", target.analysis->generation);
            data.set("node", item.symbol.declaration.value);
        }
        add(item.label, completion_kind(snapshot, item), item.detail, completion_rank(item),
            std::move(data));
    }
    auto result = json::Value::object();
    result.set("isIncomplete", found.truncated);
    result.set("items", std::move(items));
    return result;
}
json::Value resolve_completion(Server::State& state, const Request& request) {
    auto item = request.params;
    const auto* data = request.params.find("data");
    if (!data || !data->is_object()) {
        return item;
    }
    auto uri = data->string_field("uri");
    auto generation = data->integer_field("generation");
    auto node = data->integer_field("node");
    if (!uri || !generation || !node || *node <= 0) {
        return item;
    }
    std::optional<UnitKey> unit;
    {
        std::lock_guard lock(state.mutex);
        if (auto found = state.documents.find(std::string(*uri)); found != state.documents.end()) {
            unit = found->second.unit;
        }
    }
    auto analysis = unit ? state.ensure(*unit) : nullptr;
    // The item came from this analysis: node IDs of another are unrelated.
    if (!analysis || analysis->generation != static_cast<uint64_t>(*generation) ||
        static_cast<size_t>(*node) >= analysis->compilation().ast.size()) {
        return item;
    }
    auto documentation = analysis->snapshot->documentation(NodeId{static_cast<uint32_t>(*node)});
    if (!documentation.empty()) {
        auto content = json::Value::object();
        content.set("kind", "markdown");
        content.set("value", documentation);
        item.set("documentation", std::move(content));
    }
    return item;
}
uint32_t units(std::string_view text, uint32_t bytes, PositionEncoding encoding) {
    auto lines = line_starts(text.substr(0, bytes));
    return line_character(text.substr(0, bytes), lines, bytes, encoding).character;
}
json::Value signature_help(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    auto help =
        snapshot.signature_help(target.file, offset(target, request.params, state.encoding));
    if (!help) {
        return nullptr;
    }
    auto parameters = json::Value::array();
    for (auto [begin, end] : help->parameters) {
        auto range = json::Value::array();
        range.push(units(help->label, begin, state.encoding));
        range.push(units(help->label, end, state.encoding));
        parameters.push(object_with("label", std::move(range)));
    }
    auto signature = json::Value::object();
    signature.set("label", help->label);
    signature.set("parameters", std::move(parameters));
    if (auto documentation = snapshot.documentation(help->declaration); !documentation.empty()) {
        auto content = json::Value::object();
        content.set("kind", "markdown");
        content.set("value", documentation);
        signature.set("documentation", std::move(content));
    }
    auto signatures = json::Value::array();
    signatures.push(std::move(signature));
    auto result = json::Value::object();
    result.set("signatures", std::move(signatures));
    result.set("activeSignature", 0);
    result.set("activeParameter", help->active);
    return result;
}
json::Value code_actions(Server::State&, const Request& request) {
    auto result = json::Value::array();
    const auto& context = field(request.params, "context");
    const auto* diagnostics = context.find("diagnostics");
    if (!diagnostics || !diagnostics->is_array()) {
        return result;
    }
    if (const auto* only = context.find("only"); only && only->is_array()) {
        bool quickfix = false;
        for (const auto& kind : only->items()) {
            quickfix |= kind.is_string() && (kind.string() == "quickfix" || kind.string().empty());
        }
        if (!quickfix) {
            return result;
        }
    }
    for (const auto& diagnostic : diagnostics->items()) {
        const auto* fixes = field(diagnostic, "data").find("fixes");
        if (!fixes || !fixes->is_array()) {
            continue;
        }
        size_t machine = 0;
        for (const auto& fix : fixes->items()) {
            machine += fix.bool_field("machineApplicable").value_or(false);
        }
        for (const auto& fix : fixes->items()) {
            const auto* edits = fix.find("edits");
            if (!edits || !edits->is_array() || !edits->size()) {
                continue;
            }
            std::map<std::string, json::Value> by_uri;
            for (const auto& edit : edits->items()) {
                auto uri = edit.string_field("uri");
                if (!uri) {
                    continue;
                }
                auto text_edit = json::Value::object();
                text_edit.set("range", *edit.find("range"));
                text_edit.set("newText", std::string(edit.string_field("newText").value_or("")));
                auto [entry, inserted] =
                    by_uri.try_emplace(std::string(*uri), json::Value::array());
                entry->second.push(std::move(text_edit));
            }
            auto changes = json::Value::object();
            for (auto& [uri, list] : by_uri) {
                changes.set(uri, std::move(list));
            }
            auto first = edits->items().front();
            auto text = std::string(first.string_field("newText").value_or(""));
            const auto& range = *first.find("range");
            bool insertion = range.find("start")->dump() == range.find("end")->dump();
            std::string title = edits->size() > 1 ? "Apply the suggested edits"
                                : text.empty()    ? "Remove the marked text"
                                : insertion       ? "Insert '" + text + "'"
                                                  : "Replace with '" + text + "'";
            if (auto code = diagnostic.string_field("code")) {
                title += " (" + std::string(*code) + ")";
            }
            auto workspace = json::Value::object();
            workspace.set("changes", std::move(changes));
            auto action = json::Value::object();
            action.set("title", title);
            action.set("kind", "quickfix");
            auto related = json::Value::array();
            related.push(diagnostic);
            action.set("diagnostics", std::move(related));
            // Preferred only when unambiguous: one machine-applicable alternative.
            bool machine_applicable = fix.bool_field("machineApplicable").value_or(false);
            action.set("isPreferred", machine_applicable && machine == 1);
            action.set("edit", std::move(workspace));
            result.push(std::move(action));
        }
    }
    return result;
}
bool valid_name(std::string_view name) {
    if (name.empty() || name == "_" ||
        !(std::isalpha(static_cast<unsigned char>(name[0])) || name[0] == '_')) {
        return false;
    }
    for (char c : name) {
        if (!std::isalnum(static_cast<unsigned char>(c)) && c != '_') {
            return false;
        }
    }
    auto reserved = reserved_words();
    return std::find(reserved.begin(), reserved.end(), name) == reserved.end() && name != "self" &&
           name != "Self";
}
ide::Occurrence renamable(Server::State& state, const Target& target, const json::Value& params) {
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    auto use = snapshot.occurrence_at(target.file, offset(target, params, state.encoding));
    if (!use) {
        throw RequestError{errors::invalid_params, "L0004: there is no name to rename here"};
    }
    if (!use->symbol.declaration) {
        throw RequestError{errors::request_failed,
                           "L0004: '" + std::string(c.sources.text(use->span)) +
                               "' is provided by the compiler and cannot be renamed"};
    }
    auto declared = c.ast[use->symbol.declaration].span.file;
    auto module = snapshot.module_of(declared);
    if (standard_module(module) || !locations(state, c).uri(declared)) {
        throw RequestError{errors::request_failed,
                           "L0004: declarations of the standard library cannot be renamed"};
    }
    auto kind = use->symbol.kind;
    bool scoped = kind == ide::SymbolKind::Local || kind == ide::SymbolKind::Parameter ||
                  kind == ide::SymbolKind::Capture || kind == ide::SymbolKind::GenericParameter ||
                  kind == ide::SymbolKind::Label;
    auto root = c.source_modules.size() > 1 ? std::string_view(c.source_modules[1].name) : "";
    if (!scoped && target.analysis->unit.project()) {
        // Every module of the package is in this analysis; dependencies are read-only.
        const auto& owner = c.source_modules[c.file_scopes[declared.value].module.value];
        if (!owner.root_package) {
            throw RequestError{errors::request_failed,
                               "L0004: '" + std::string(c.sources.text(use->span)) +
                                   "' is declared in the dependency module '" + owner.name +
                                   "', which is read-only"};
        }
    } else if (!scoped && module != root) {
        throw RequestError{errors::request_failed,
                           "L0004: '" + std::string(c.sources.text(use->span)) +
                               "' is declared in module '" + std::string(module) +
                               "'; open that module's file to rename it"};
    }
    // A public or package declaration of an importable module may be used by files that
    // are not open.
    if (!scoped && target.analysis->unit.kind == UnitKey::Kind::Module &&
        exported_access(c.ast[use->symbol.declaration].modifiers)) {
        throw RequestError{errors::request_failed, "L0004: public declarations of module '" +
                                                       std::string(module) +
                                                       "' may be used by files that are not open"};
    }
    return *use;
}
json::Value prepare_rename(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    auto use = renamable(state, target, request.params);
    const auto& c = target.analysis->compilation();
    auto result = json::Value::object();
    result.set("range", range_json(c.sources, use.span, state.encoding));
    result.set("placeholder", std::string(c.sources.text(use.span)));
    return result;
}
std::string shorthand_rename(const ide::Snapshot& snapshot, const ide::Occurrence& occurrence,
                             std::string_view name, SourceSpan& span) {
    const auto& c = snapshot.compilation();
    auto condition = occurrence.node;
    while (condition && c.ast[condition].kind != NodeKind::PatternTest &&
           c.ast[condition].kind != NodeKind::Capture) {
        condition = snapshot.parent(condition);
    }
    if (condition && c.ast[condition].kind == NodeKind::PatternTest) {
        auto source = c.ast[c.ast[condition].rhs()];
        auto previous = std::string(c.atoms.get(source.name));
        return occurrence.declaration ? std::string(name) + " = " + previous
                                      : previous + " = " + std::string(name);
    }
    auto capture = occurrence.node;
    while (capture && c.ast[capture].kind != NodeKind::Capture) {
        capture = snapshot.parent(capture);
    }
    if (!capture) {
        return std::string(name);
    }
    const auto& node = c.ast[capture];
    std::string declared(c.atoms.get(node.name));
    std::string source(c.sources.text(c.ast[node.initializer()].span));
    std::string prefix = node.marks & Mutable ? "var " : "";
    span = node.span;
    if (occurrence.declaration) {
        return prefix + std::string(name) + " = " + source;
    }
    return prefix + declared + " = " + source.substr(0, source.size() - declared.size()) +
           std::string(name);
}
json::Value rename(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    auto name = request.params.string_field("newName");
    if (!name || !valid_name(*name)) {
        throw RequestError{errors::invalid_params, "L0004: '" + std::string(name.value_or("")) +
                                                       "' is not a valid Yugo name"};
    }
    auto use = renamable(state, target, request.params);
    const auto& snapshot = *target.analysis->snapshot;
    auto where = locations(state, snapshot.compilation());
    std::map<std::string, json::Value> by_uri;
    for (const auto& occurrence : snapshot.references(use.symbol)) {
        auto uri = where.uri(occurrence.span.file);
        if (!uri) {
            continue;
        }
        auto span = occurrence.span;
        auto text = occurrence.shorthand ? shorthand_rename(snapshot, occurrence, *name, span)
                                         : std::string(*name);
        if (occurrence.declaration && occurrence.node &&
            snapshot.compilation().ast[occurrence.node].kind == NodeKind::Import &&
            !snapshot.compilation().ast[occurrence.node].label) {
            span.begin = span.end;
            text = " as " + std::string(*name);
        }
        auto edit = json::Value::object();
        edit.set("range", range_json(snapshot.compilation().sources, span, state.encoding));
        edit.set("newText", std::move(text));
        auto [entry, inserted] = by_uri.try_emplace(*uri, json::Value::array());
        entry->second.push(std::move(edit));
    }
    auto changes = json::Value::object();
    for (auto& [uri, list] : by_uri) {
        changes.set(uri, std::move(list));
    }
    auto result = json::Value::object();
    result.set("changes", std::move(changes));
    return result;
}
json::Value inlay_hints(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& snapshot = *target.analysis->snapshot;
    const auto& c = snapshot.compilation();
    const auto* range = request.params.find("range");
    auto start = range ? position_from_json(range->find("start")) : std::nullopt;
    auto end = range ? position_from_json(range->find("end")) : std::nullopt;
    uint32_t low = start ? c.sources.offset_at(target.file, *start, state.encoding).value_or(0) : 0;
    uint32_t high =
        end ? c.sources.offset_at(target.file, *end, state.encoding).value_or(UINT32_MAX)
            : UINT32_MAX;
    auto result = json::Value::array();
    for (const auto& use : snapshot.occurrences_in(target.file)) {
        if (!use.declaration || use.symbol.kind != ide::SymbolKind::Local || use.span.end < low ||
            use.span.begin > high || result.size() >= 1000) {
            continue;
        }
        const auto& node = c.ast[use.node];
        if (!((node.kind == NodeKind::Binding && !node.annotation()) ||
              node.kind == NodeKind::Pattern || node.kind == NodeKind::PatternBinding ||
              node.kind == NodeKind::For)) {
            continue;
        }
        auto type = snapshot.type_of(use.symbol);
        if (!type) {
            continue;
        }
        auto hint = json::Value::object();
        hint.set("position", position_json(c.sources.line_character(target.file, use.span.end,
                                                                    state.encoding)));
        hint.set("label", ": " + snapshot.type_text(type, {target.file}));
        hint.set("kind", 1);
        result.push(std::move(hint));
    }
    for (uint32_t i = 1; i < c.semantics.functions.size() && result.size() < 1000; ++i) {
        const auto& function = c.semantics.functions[i];
        if (!function.closure || !function.syntax || function.expansion_origin) {
            continue;
        }
        const auto& literal = c.ast[function.syntax];
        if (literal.kind != NodeKind::Closure || literal.span.file != target.file ||
            !literal.name_offset || literal.span.end < low || literal.span.begin > high) {
            continue;
        }
        auto offset = function.thin_closure ? 0u : 1u;
        auto parameters = c.ast.children(function.syntax);
        for (size_t p = 0; p < parameters.size() && p + offset < function.parameters.size(); ++p) {
            const auto& parameter = c.ast[parameters[p]];
            const auto& declared = function.parameters[p + offset];
            if (parameter.annotation() || !declared.type) {
                continue;
            }
            auto convention = declared.convention == mir::Convention::Borrowing ? "borrowing "
                              : declared.convention == mir::Convention::Inout   ? "inout "
                              : declared.convention == mir::Convention::Out     ? "out "
                                                                                : "";
            auto hint = json::Value::object();
            hint.set("position", position_json(c.sources.line_character(
                                     target.file, parameter.span.end, state.encoding)));
            hint.set("label", ": " + std::string(convention) +
                                  snapshot.type_text(declared.type, {target.file}));
            hint.set("kind", 1);
            result.push(std::move(hint));
        }
        if (!literal.return_type() && function.result) {
            auto hint = json::Value::object();
            hint.set("position", position_json(c.sources.line_character(
                                     target.file, literal.name_offset, state.encoding)));
            hint.set("label", "-> " + snapshot.type_text(function.result, {target.file}));
            hint.set("kind", 1);
            hint.set("paddingRight", true);
            result.push(std::move(hint));
        }
    }
    return result;
}
json::Value format_edits(Server::State& state, const Request& request, bool ranged) {
    auto uri = field(request.params, "textDocument").string_field("uri");
    if (!uri) {
        throw RequestError{errors::invalid_params, "L0004: the request needs textDocument.uri"};
    }
    Document document;
    {
        std::lock_guard lock(state.mutex);
        auto found = state.documents.find(std::string(*uri));
        if (found == state.documents.end()) {
            throw RequestError{errors::invalid_params,
                               "L0004: the document is not open: " + std::string(*uri)};
        }
        document = found->second;
    }
    format::FormatOptions options;
    auto starts = line_starts(document.text);
    if (ranged) {
        const auto& range = field(request.params, "range");
        auto start = position_from_json(range.find("start"));
        auto end = position_from_json(range.find("end"));
        if (!start || !end) {
            throw RequestError{errors::invalid_params, "L0004: the request needs a range"};
        }
        auto begin = offset_at(document.text, starts, *start, state.encoding);
        auto finish = offset_at(document.text, starts, *end, state.encoding);
        if (!begin || !finish || *begin > *finish) {
            throw RequestError{errors::invalid_params, "L0004: the range is outside the document"};
        }
        options.range = format::FormatRange{*begin, *finish};
    }
    if (auto size = field(request.params, "options").integer_field("tabSize");
        size && *size >= 1 && *size <= 16) {
        options.indent = static_cast<uint32_t>(*size);
    }
    auto formatted = format::format_source(document.name, document.text, options);
    if (!formatted->ok()) {
        const auto& error = formatted->diagnostics.all().front();
        auto position = formatted->sources.position(error.span);
        throw RequestError{errors::request_failed,
                           error.code + ": line " + std::to_string(position.line) + ": " +
                               error.message + " (the document is formatted once it parses)"};
    }
    auto result = json::Value::array();
    for (const auto& change : formatted->edits) {
        auto range = json::Value::object();
        range.set("start", position_json(line_character(document.text, starts, change.begin,
                                                        state.encoding)));
        range.set("end",
                  position_json(line_character(document.text, starts, change.end, state.encoding)));
        auto edit = json::Value::object();
        edit.set("range", std::move(range));
        edit.set("newText", change.text);
        result.push(std::move(edit));
    }
    return result;
}
json::Value formatting(Server::State& state, const Request& request) {
    return format_edits(state, request, false);
}
json::Value range_formatting(Server::State& state, const Request& request) {
    return format_edits(state, request, true);
}
json::Value workspace_symbols(Server::State& state, const Request& request) {
    auto query = std::string(request.params.string_field("query").value_or(""));
    auto lower = [](std::string text) {
        for (auto& c : text) {
            c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
        }
        return text;
    };
    query = lower(query);
    std::vector<std::shared_ptr<Analysis>> analyses;
    {
        std::lock_guard lock(state.mutex);
        for (const auto& [key, unit] : state.units) {
            if (unit.analysis) {
                analyses.push_back(unit.analysis);
            }
        }
    }
    auto result = json::Value::array();
    std::set<std::string> seen;
    for (const auto& analysis : analyses) {
        const auto& snapshot = *analysis->snapshot;
        const auto& c = snapshot.compilation();
        auto where = locations(state, c);
        for (auto file : analysis->roots) {
            std::vector<std::pair<NodeId, std::string>> work;
            for (auto root : snapshot.roots(file)) {
                work.emplace_back(root, "");
            }
            for (size_t i = 0; i < work.size() && result.size() < 256; ++i) {
                auto [id, container] = work[i];
                const auto& node = c.ast[id];
                auto kind = symbol_kind(c, id, !container.empty());
                if (!kind || node.kind == NodeKind::Import) {
                    continue;
                }
                std::string name(c.atoms.get(node.name));
                if (node.kind == NodeKind::Struct || node.kind == NodeKind::Enum ||
                    node.kind == NodeKind::Protocol || node.kind == NodeKind::Extension) {
                    for (auto member : c.ast.children(id)) {
                        work.emplace_back(member, name);
                    }
                }
                if (name.empty() || lower(name).find(query) == std::string::npos) {
                    continue;
                }
                auto location = where.location(snapshot.name_span(id).value_or(node.span));
                if (!location || !seen.insert(location->dump()).second) {
                    continue;
                }
                auto item = json::Value::object();
                item.set("name", name);
                item.set("kind", kind);
                item.set("location", std::move(*location));
                if (!container.empty()) {
                    item.set("containerName", container);
                }
                result.push(std::move(item));
            }
        }
    }
    return result;
}

json::Value code_lens(Server::State& state, const Request& request) {
    {
        std::lock_guard lock(state.mutex);
        if (!state.settings.code_lens) {
            return json::Value::array();
        }
    }
    auto target = state.target(request.params);
    const auto& analysis = *target.analysis;
    const auto& snapshot = *analysis.snapshot;
    const auto& c = snapshot.compilation();
    const auto& module = c.source_modules[c.file_scopes[target.file.value].module.value].name;
    auto files = json::Value::array();
    for (auto root : analysis.roots) {
        files.push(c.sources.file(root).name);
    }
    auto result = json::Value::array();
    for (auto root : snapshot.roots(target.file)) {
        const auto& function = c.ast[root];
        if (function.kind != NodeKind::Function) {
            continue;
        }
        NodeId marked;
        for (auto attribute : c.ast.children(function.attributes)) {
            if (c.atoms.get(c.ast[attribute].name) == "test") {
                marked = attribute;
                break;
            }
        }
        if (!marked) {
            continue;
        }
        bool skipped = false;
        for (auto argument : c.ast.children(marked)) {
            skipped |= c.atoms.get(c.ast[argument].name) == "skip";
        }
        auto test = json::Value::object();
        test.set("name", module + "." + std::string(c.atoms.get(function.name)));
        test.set("uri", target.document.uri);
        test.set("files", files);
        test.set("moduleName", module);
        test.set("unit", std::string(unit_kind_name(analysis.unit.kind)));
        if (analysis.unit.project()) {
            test.set("project", analysis.unit.name);
        }
        test.set("includeSkipped", skipped);
        auto arguments = json::Value::array();
        arguments.push(std::move(test));
        auto command = json::Value::object();
        command.set("title", skipped ? "Run skipped test" : "Run test");
        command.set("command", "yugo.runTest");
        command.set("arguments", std::move(arguments));
        auto lens = json::Value::object();
        lens.set("range", range_json(c.sources, c.ast[marked].span, state.encoding));
        lens.set("command", std::move(command));
        result.push(std::move(lens));
    }
    return result;
}
json::Value unit_info(Server::State& state, const Request& request) {
    auto target = state.target(request.params);
    const auto& analysis = *target.analysis;
    const auto& c = analysis.compilation();
    auto unit = json::Value::object();
    unit.set("kind", std::string(unit_kind_name(analysis.unit.kind)));
    unit.set("name", analysis.unit.name);
    auto files = json::Value::array();
    for (auto root : analysis.roots) {
        files.push(c.sources.file(root).name);
    }
    auto timings = json::Value::array();
    for (const auto& timing : c.timings) {
        auto item = json::Value::object();
        item.set("phase", timing.phase);
        item.set("milliseconds", timing.milliseconds);
        timings.push(std::move(item));
    }
    auto result = json::Value::object();
    result.set("unit", std::move(unit));
    result.set("generation", analysis.generation);
    result.set("files", std::move(files));
    result.set("loaded", analysis.loaded.size());
    result.set("diagnostics", c.diagnostics.all().size());
    result.set("milliseconds", analysis.milliseconds);
    result.set("timings", std::move(timings));
    return result;
}
}

json::Value semantic_tokens_legend() {
    auto types = json::Value::array();
    for (auto name : {"namespace",     "type",      "struct",    "enum",     "interface",
                      "typeParameter", "parameter", "variable",  "property", "enumMember",
                      "function",      "method",    "keyword",   "comment",  "string",
                      "number",        "operator",  "decorator", "macro",    "label"}) {
        types.push(name);
    }
    auto modifiers = json::Value::array();
    for (auto name : {"declaration", "readonly", "static", "async", "defaultLibrary", "mutable"}) {
        modifiers.push(name);
    }
    auto legend = json::Value::object();
    legend.set("tokenTypes", std::move(types));
    legend.set("tokenModifiers", std::move(modifiers));
    return legend;
}

const std::map<std::string, RequestHandler, std::less<>>& request_handlers() {
    static const std::map<std::string, RequestHandler, std::less<>> handlers = {
        {"textDocument/documentSymbol", document_symbols},
        {"textDocument/semanticTokens/full", semantic_tokens},
        {"textDocument/hover", hover},
        {"textDocument/definition", definition},
        {"textDocument/declaration", definition},
        {"textDocument/typeDefinition", type_definition},
        {"textDocument/references", references},
        {"textDocument/documentHighlight", document_highlight},
        {"textDocument/foldingRange", folding_ranges},
        {"textDocument/selectionRange", selection_ranges},
        {"textDocument/completion", completion},
        {"completionItem/resolve", resolve_completion},
        {"textDocument/signatureHelp", signature_help},
        {"textDocument/codeAction", code_actions},
        {"textDocument/prepareRename", prepare_rename},
        {"textDocument/rename", rename},
        {"textDocument/inlayHint", inlay_hints},
        {"textDocument/formatting", formatting},
        {"textDocument/rangeFormatting", range_formatting},
        {"textDocument/codeLens", code_lens},
        {"workspace/symbol", workspace_symbols},
        {"yugo/unitInfo", unit_info},
    };
    return handlers;
}
}
