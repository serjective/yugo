#include "yugo/query.h"
#include "yugo/syntax.h"

#include <algorithm>
#include <charconv>

namespace yugo::query {
namespace {
using ide::Snapshot;
using ide::Symbol;
using ide::SymbolKind;

constexpr size_t maximum_items = 1000;
constexpr size_t line_text_limit = 200;
constexpr size_t expression_text_limit = 120;
constexpr size_t documentation_limit = 4096;

struct Failure {
    std::string code, message;
    json::Value candidates;
};

struct Budget {
    size_t items, bytes;
    bool truncated = false;
    bool take(json::Value& list, json::Value item) {
        if (truncated) {
            return false;
        }
        auto size = item.dump().size() + 1;
        if (list.size() >= items || size > bytes) {
            truncated = true;
            return false;
        }
        bytes -= size;
        list.push(std::move(item));
        return true;
    }
};

std::string lower(std::string_view text) {
    std::string result(text);
    for (auto& c : result) {
        c = c >= 'A' && c <= 'Z' ? static_cast<char>(c + 32) : c;
    }
    return result;
}
std::string clipped(std::string_view text, size_t limit) {
    if (text.size() <= limit) {
        return std::string(text);
    }
    // Cut at a scalar boundary so the answer stays valid UTF-8.
    while (limit > 0 && (static_cast<unsigned char>(text[limit]) & 0xC0) == 0x80) {
        --limit;
    }
    return std::string(text.substr(0, limit)) + "...";
}

struct Engine {
    const Snapshot& snapshot;
    const Compilation& c;
    const json::Value& request;
    Budget budget;
    std::vector<std::string> unknown;

    std::string_view kind_name(const Symbol& symbol) const {
        if (symbol.declaration) {
            switch (c.ast[symbol.declaration].kind) {
            case NodeKind::Struct:
                return "struct";
            case NodeKind::Enum:
                return "enum";
            case NodeKind::Protocol:
                for (size_t p = 1; p < c.semantics.protocols.size(); ++p) {
                    if (c.semantics.protocols[p].syntax == symbol.declaration) {
                        return c.semantics.protocols[p].effect ? "effect" : "protocol";
                    }
                }
                return "protocol";
            default:
                break;
            }
        }
        switch (symbol.kind) {
        case SymbolKind::Module:
            return "module";
        case SymbolKind::Type:
            return "type";
        case SymbolKind::Protocol:
            return "protocol";
        case SymbolKind::Function:
            return "function";
        case SymbolKind::Method:
            return "method";
        case SymbolKind::Field:
            return "field";
        case SymbolKind::Case:
            return "case";
        case SymbolKind::Local:
            return "local";
        case SymbolKind::Parameter:
            return "parameter";
        case SymbolKind::Capture:
            return "capture";
        case SymbolKind::Global:
            return "global";
        case SymbolKind::Constant:
            return "constant";
        case SymbolKind::GenericParameter:
            return "generic-parameter";
        case SymbolKind::AssociatedType:
            return "associated-type";
        case SymbolKind::TypeAlias:
            return "type-alias";
        case SymbolKind::Attribute:
            return "attribute";
        case SymbolKind::Label:
            return "label";
        }
        return "symbol";
    }
    std::string_view access_name(NodeId declaration) const {
        auto modifiers = c.ast[declaration].modifiers;
        auto kind = c.ast[declaration].kind;
        if (kind == NodeKind::EnumCase || kind == NodeKind::AssociatedType) {
            if (auto owner = snapshot.parent(declaration)) {
                modifiers = c.ast[owner].modifiers;
            }
        }
        switch (access_rank(modifiers & AccessModifiers)) {
        case 0:
            return "private";
        case 1:
            return "internal";
        case 2:
            return "package";
        default:
            return "public";
        }
    }
    json::Value location(SourceSpan span) const {
        auto result = json::Value::object();
        if (!span.file) {
            return result;
        }
        auto position = c.sources.position(span);
        result.set("file", c.sources.file(span.file).name);
        result.set("line", position.line);
        result.set("column", position.column);
        return result;
    }
    json::Value brief(const Symbol& symbol) const {
        auto result = json::Value::object();
        result.set("path", snapshot.path(symbol));
        result.set("kind", kind_name(symbol));
        if (auto signature = snapshot.declaration_text(symbol.declaration); !signature.empty()) {
            result.set("signature", clipped(signature, 1024));
        }
        if (auto span = snapshot.definition(symbol)) {
            result.set("location", location(*span));
        }
        return result;
    }
    std::string type_text(sem::TypeId type, FileId context) const {
        return type ? snapshot.type_text(type, {context}) : std::string();
    }

    FileId file_named(std::string_view name) const {
        if (auto exact = c.sources.find(name)) {
            return exact;
        }
        FileId found;
        for (uint32_t file = 1; file <= c.sources.size(); ++file) {
            std::string_view candidate = c.sources.file(FileId{file}).name;
            if (candidate.size() > name.size() && candidate.ends_with(name) &&
                candidate[candidate.size() - name.size() - 1] == '/') {
                if (found) {
                    throw Failure{
                        "Q0005", "'" + std::string(name) + "' names more than one loaded file", {}};
                }
                found = FileId{file};
            }
        }
        if (!found) {
            throw Failure{"Q0005", "no loaded file is named '" + std::string(name) + "'", {}};
        }
        return found;
    }
    struct Position {
        FileId file;
        uint32_t offset = 0;
    };
    // `file:line:column`, 1-based, columns in Unicode scalars as in diagnostics.
    Position position(std::string_view text) const {
        auto number = [&](std::string_view part) {
            uint32_t value = 0;
            auto [end, error] = std::from_chars(part.data(), part.data() + part.size(), value);
            if (error != std::errc{} || end != part.data() + part.size() || value == 0) {
                throw Failure{"Q0001",
                              "'at' is FILE:LINE:COLUMN with 1-based numbers, got '" +
                                  std::string(text) + "'",
                              {}};
            }
            return value;
        };
        auto second = text.rfind(':');
        auto first = second == std::string_view::npos || second == 0 ? std::string_view::npos
                                                                     : text.rfind(':', second - 1);
        if (first == std::string_view::npos) {
            number({});
        }
        auto file = file_named(text.substr(0, first));
        auto line = number(text.substr(first + 1, second - first - 1));
        auto column = number(text.substr(second + 1));
        auto span = c.sources.locate(file, line, column);
        if (!span) {
            throw Failure{"Q0005",
                          "line " + std::to_string(line) + " is past the end of '" +
                              c.sources.file(file).name + "'",
                          {}};
        }
        return {file, span->begin};
    }
    std::optional<Position> requested_position() const {
        if (auto at = request.string_field("at")) {
            return position(*at);
        }
        return std::nullopt;
    }
    json::Value candidates(const std::vector<Symbol>& symbols) const {
        auto list = json::Value::array();
        for (size_t i = 0; i < symbols.size() && i < 16; ++i) {
            list.push(brief(symbols[i]));
        }
        return list;
    }
    Symbol target() const {
        if (auto at = requested_position()) {
            auto occurrence = snapshot.occurrence_at(at->file, at->offset);
            if (!occurrence) {
                throw Failure{"Q0003", "no name is at that position", {}};
            }
            if (!occurrence->symbol.declaration) {
                throw Failure{"Q0003",
                              "the name at that position is provided by the compiler and has no "
                              "declaration",
                              {}};
            }
            return occurrence->symbol;
        }
        auto path = request.string_field("symbol");
        if (!path || path->empty()) {
            throw Failure{
                "Q0001", "the query needs 'symbol' (a path) or 'at' (FILE:LINE:COLUMN)", {}};
        }
        auto found = snapshot.find(*path, 17);
        if (found.empty()) {
            auto wanted = lower(*path);
            wanted =
                wanted.substr(wanted.rfind('.') == std::string::npos ? 0 : wanted.rfind('.') + 1);
            std::vector<Symbol> near;
            for (const auto& symbol : snapshot.declarations()) {
                if (near.size() >= 8) {
                    break;
                }
                auto name = lower(c.atoms.get(c.ast[symbol.declaration].name));
                if (!wanted.empty() && name.find(wanted) != std::string::npos) {
                    near.push_back(symbol);
                }
            }
            throw Failure{"Q0003", "no declaration is named '" + std::string(*path) + "'",
                          near.empty() ? json::Value() : candidates(near)};
        }
        if (found.size() > 1) {
            throw Failure{"Q0004",
                          "'" + std::string(*path) +
                              "' names more than one declaration; use a full path or 'at'",
                          candidates(found)};
        }
        return found[0];
    }
    bool root_package(FileId file) const {
        return file && file.value < c.file_scopes.size() &&
               c.source_modules[c.file_scopes[file.value].module.value].root_package;
    }

    json::Value symbols() {
        auto text = lower(request.string_field("text").value_or(""));
        auto kind = request.string_field("kind").value_or("");
        auto module = request.string_field("module").value_or("");
        bool all = request.bool_field("all").value_or(false) || !module.empty();
        auto result = json::Value::array();
        for (int pass = 0; pass < 2 && !budget.truncated; ++pass) {
            for (const auto& symbol : snapshot.declarations()) {
                auto file = c.ast[symbol.declaration].span.file;
                if ((!all && !root_package(file)) ||
                    (!module.empty() && snapshot.module_of(file) != module) ||
                    (!kind.empty() && kind_name(symbol) != kind)) {
                    continue;
                }
                bool exact = lower(c.atoms.get(c.ast[symbol.declaration].name)) == text;
                if (exact != (pass == 0)) {
                    continue;
                }
                if (!exact && !text.empty()) {
                    if (lower(snapshot.path(symbol)).find(text) == std::string::npos) {
                        continue;
                    }
                }
                if (!budget.take(result, brief(symbol))) {
                    break;
                }
            }
        }
        return result;
    }
    json::Value describe() {
        if (auto at = requested_position()) {
            auto occurrence = snapshot.occurrence_at(at->file, at->offset);
            if (!occurrence || !occurrence->symbol.declaration) {
                return expression(*at, true);
            }
        }
        auto symbol = target();
        auto file = c.ast[symbol.declaration].span.file;
        auto result = brief(symbol);
        if (auto type = snapshot.type_of(symbol);
            type && symbol.kind != SymbolKind::Type && symbol.kind != SymbolKind::Protocol) {
            result.set("type", type_text(type, file));
        }
        if (auto documentation = snapshot.documentation(symbol.declaration);
            !documentation.empty()) {
            result.set("documentation", clipped(documentation, documentation_limit));
        }
        result.set("module", snapshot.module_of(file));
        if (symbol.kind != SymbolKind::Local && symbol.kind != SymbolKind::Parameter &&
            symbol.kind != SymbolKind::Capture && symbol.kind != SymbolKind::GenericParameter &&
            symbol.kind != SymbolKind::Label && symbol.kind != SymbolKind::Module) {
            result.set("access", access_name(symbol.declaration));
        }
        if (auto conformances = snapshot.conformances(symbol); !conformances.empty()) {
            auto list = json::Value::array();
            for (auto& protocol : conformances) {
                list.push(std::move(protocol));
            }
            result.set("conformances", std::move(list));
        }
        if (auto members = snapshot.members(symbol); !members.empty()) {
            result.set("memberCount", members.size());
        }
        return result;
    }
    json::Value definition() {
        auto symbol = target();
        return brief(symbol);
    }
    json::Value references() {
        auto symbol = target();
        auto result = json::Value::array();
        // One past the item limit, so truncation is known without resolving everything.
        for (const auto& use : snapshot.references(symbol, budget.items + 1)) {
            auto entry = location(use.span);
            const auto& source = c.sources.file(use.span.file);
            auto line = c.sources.position(use.span).line;
            if (line >= 1 && line <= source.lines.size()) {
                auto begin = source.lines[line - 1];
                auto end = line < source.lines.size() ? source.lines[line]
                                                      : static_cast<uint32_t>(source.text.size());
                std::string_view text(source.text.data() + begin, end - begin);
                while (!text.empty() && (text.back() == '\n' || text.back() == '\r' ||
                                         text.back() == ' ' || text.back() == '\t')) {
                    text.remove_suffix(1);
                }
                text.remove_prefix(std::min(text.find_first_not_of(" \t"), text.size()));
                entry.set("text", clipped(text, line_text_limit));
            }
            if (use.declaration) {
                entry.set("declaration", true);
            }
            if (use.write) {
                entry.set("write", true);
            }
            if (use.label) {
                entry.set("label", true);
            }
            if (auto owner = snapshot.enclosing(use.node);
                owner && !(owner->declaration == symbol.declaration)) {
                entry.set("in", snapshot.path(*owner));
            }
            if (!budget.take(result, std::move(entry))) {
                break;
            }
        }
        return result;
    }
    json::Value members() {
        auto symbol = target();
        auto listed = snapshot.members(symbol);
        auto subject = snapshot.type_of(symbol);
        const auto& types = c.semantics.types;
        if (auto id = types.opaque_id(subject); id && listed.empty()) {
            const auto& result = types.opaque(id);
            for (auto pid : result.bounds.protocols) {
                const auto& protocol = c.semantics.protocols[pid.value];
                for (auto method : protocol.inherited_requirements) {
                    listed.push_back(
                        {SymbolKind::Method, c.semantics.functions[method.value].syntax});
                }
                auto found = types.protocol_associated.find(pid.value);
                if (found != types.protocol_associated.end()) {
                    for (auto member : found->second) {
                        listed.push_back({SymbolKind::AssociatedType,
                                          types.associated_types[member.value].syntax});
                    }
                }
            }
        }
        if (listed.empty()) {
            if (auto declaration = snapshot.type_declaration(subject)) {
                if (auto type = snapshot.symbol_of(declaration)) {
                    listed = snapshot.members(*type);
                }
            }
        }
        auto result = json::Value::array();
        for (const auto& member : listed) {
            auto item = brief(member);
            if (types.opaque_id(subject) && member.kind == SymbolKind::AssociatedType) {
                const auto& bindings = types[subject].associated;
                auto binding = bindings.find(c.ast[member.declaration].name.value);
                if (binding != bindings.end()) {
                    item.set("type",
                             type_text(binding->second.type, c.ast[symbol.declaration].span.file));
                }
            }
            if (!budget.take(result, std::move(item))) {
                break;
            }
        }
        return result;
    }
    json::Value outline() {
        auto name = request.string_field("file");
        if (!name || name->empty()) {
            throw Failure{"Q0001", "the outline query needs 'file'", {}};
        }
        auto file = file_named(*name);
        // Items are counted over the whole tree; a member that does not fit ends it.
        size_t taken = 0;
        auto entry = [&](auto&& self, NodeId id, NodeId owner) -> std::optional<json::Value> {
            auto symbol = snapshot.symbol_of(id);
            bool extension = c.ast[id].kind == NodeKind::Extension;
            if (!extension &&
                (!symbol || symbol->kind == SymbolKind::Module || snapshot.path(*symbol).empty())) {
                return std::nullopt;
            }
            if (budget.truncated || ++taken > budget.items) {
                budget.truncated = true;
                return std::nullopt;
            }
            auto item = json::Value::object();
            if (extension) {
                item.set("name", c.atoms.get(c.ast[id].name));
                item.set("kind", "extension");
                item.set("line", c.sources.position(c.ast[id].span).line);
            } else {
                item.set("name", c.atoms.get(c.ast[id].name));
                item.set("kind", kind_name({ide::SymbolKind(symbol->kind), id}));
                item.set("signature", clipped(snapshot.declaration_text(id), 1024));
                item.set("line", c.sources.position(c.ast[id].span).line);
            }
            auto kind = c.ast[id].kind;
            if (extension || kind == NodeKind::Struct || kind == NodeKind::Enum ||
                kind == NodeKind::Protocol) {
                auto inner = json::Value::array();
                for (auto child : c.ast.children(id)) {
                    if (auto member = self(self, child, id)) {
                        inner.push(std::move(*member));
                    }
                }
                if (inner.size()) {
                    item.set("members", std::move(inner));
                }
            }
            (void)owner;
            auto size = item.dump().size();
            if (size > budget.bytes) {
                budget.truncated = true;
                return std::nullopt;
            }
            return item;
        };
        auto result = json::Value::array();
        for (auto root : snapshot.roots(file)) {
            if (auto item = entry(entry, root, {})) {
                auto size = item->dump().size() + 1;
                if (size > budget.bytes) {
                    budget.truncated = true;
                    break;
                }
                budget.bytes -= size;
                result.push(std::move(*item));
            }
        }
        return result;
    }
    json::Value interface() {
        auto module = std::string(request.string_field("module").value_or(""));
        if (module.empty() && c.source_modules.size() > 1) {
            module = c.source_modules[1].name;
        }
        auto text = ide::module_interface(snapshot, module,
                                          {true, request.bool_field("package").value_or(false)});
        if (!text) {
            throw Failure{"Q0003", "no module '" + module + "' is loaded", {}};
        }
        auto parsed = json::parse(*text, {size_t(1) << 30, 64});
        if (!parsed.value) {
            throw Failure{"Q0001", "the interface could not be read: " + parsed.error, {}};
        }
        auto result = json::Value::object();
        for (const auto& [key, value] : parsed.value->members()) {
            if (key == "schemaVersion" || key == "kind") {
                continue;
            }
            if (key != "declarations") {
                if (key == "truncated") {
                    budget.truncated |= value.boolean();
                } else {
                    result.set(key, value);
                }
                continue;
            }
            auto declarations = json::Value::array();
            for (const auto& declaration : value.items()) {
                if (!budget.take(declarations, declaration)) {
                    break;
                }
            }
            result.set("declarations", std::move(declarations));
        }
        return result;
    }
    json::Value diagnostics() {
        auto parsed = json::parse(c.diagnostics.render_json(c.sources), {size_t(1) << 30, 64});
        auto result = json::Value::array();
        if (!parsed.value) {
            return result;
        }
        if (const auto* list = parsed.value->find("diagnostics")) {
            for (const auto& diagnostic : list->items()) {
                if (!budget.take(result, diagnostic)) {
                    break;
                }
            }
        }
        return result;
    }
    json::Value expression(Position at, bool required) {
        auto path = snapshot.path_at(at.file, at.offset);
        for (auto it = path.rbegin(); it != path.rend(); ++it) {
            if (it->value >= c.semantics.info.size()) {
                continue;
            }
            auto type = c.semantics.info[it->value].type;
            auto kind = c.ast[*it].kind;
            bool value = kind != NodeKind::Block && kind != NodeKind::Function &&
                         kind != NodeKind::Struct && kind != NodeKind::Enum &&
                         kind != NodeKind::Protocol && kind != NodeKind::Extension &&
                         kind != NodeKind::Type;
            if (type && value) {
                auto extent = snapshot.extent(*it);
                auto result = json::Value::object();
                result.set("kind", "expression");
                result.set("text", clipped(c.sources.text(extent), expression_text_limit));
                result.set("type", type_text(type, at.file));
                result.set("location", location(extent));
                return result;
            }
        }
        if (required) {
            throw Failure{"Q0003", "no name or typed expression is at that position", {}};
        }
        return nullptr;
    }
    json::Value context() {
        auto at = requested_position();
        if (!at) {
            throw Failure{"Q0001", "the context query needs 'at' (FILE:LINE:COLUMN)", {}};
        }
        auto result = json::Value::object();
        result.set("module", snapshot.module_of(at->file));
        auto enclosing = json::Value::array();
        std::vector<Symbol> chain;
        for (auto node : snapshot.path_at(at->file, at->offset)) {
            auto kind = c.ast[node].kind;
            if (kind == NodeKind::Extension) {
                auto item = json::Value::object();
                item.set("kind", "extension");
                item.set("signature", clipped(snapshot.declaration_text(node), 1024));
                enclosing.push(std::move(item));
            } else if (auto symbol = snapshot.enclosing(node);
                       symbol && symbol->declaration == node) {
                enclosing.push(brief(*symbol));
            }
        }
        result.set("enclosing", std::move(enclosing));
        if (auto function = snapshot.function_of(snapshot.node_at(at->file, at->offset))) {
            result.set("resultType",
                       type_text(c.semantics.functions[function.value].result, at->file));
        }
        auto bindings = json::Value::array();
        std::vector<std::string_view> seen;
        for (const auto& binding : snapshot.bindings_at(at->file, at->offset)) {
            auto name = c.atoms.get(c.ast[binding.declaration].name);
            if (name.empty() || std::find(seen.begin(), seen.end(), name) != seen.end()) {
                continue;
            }
            seen.push_back(name);
            auto item = json::Value::object();
            item.set("name", name);
            item.set("kind", kind_name(binding));
            if (auto type = snapshot.type_of(binding)) {
                item.set("type", type_text(type, at->file));
            }
            if (c.ast[binding.declaration].marks & Mutable) {
                item.set("mutable", true);
            }
            item.set("line", c.sources.position(c.ast[binding.declaration].span).line);
            if (!budget.take(bindings, std::move(item))) {
                break;
            }
        }
        result.set("bindings", std::move(bindings));
        if (auto typed = expression(*at, false); !typed.is_null()) {
            result.set("expression", std::move(typed));
        }
        if (auto expected = snapshot.expected_type(at->file, at->offset)) {
            result.set("expectedType", type_text(expected, at->file));
        } else {
            result.set("expectedType", nullptr);
            unknown.emplace_back("expectedType");
        }
        if (auto help = snapshot.signature_help(at->file, at->offset)) {
            auto call = json::Value::object();
            call.set("signature", clipped(help->label, 1024));
            call.set("activeParameter", help->active);
            if (help->active < help->parameters.size()) {
                auto [begin, end] = help->parameters[help->active];
                call.set("parameter", help->label.substr(begin, end - begin));
            }
            if (help->declaration) {
                if (auto symbol = snapshot.symbol_of(help->declaration)) {
                    call.set("path", snapshot.path(*symbol));
                }
            }
            result.set("call", std::move(call));
        }
        if (auto origins = snapshot.handler_origins(at->file, at->offset, false);
            !origins.empty()) {
            result.set("handlers", snapshot.handler_text(origins));
        }
        auto imports = json::Value::array();
        if (at->file.value < c.file_scopes.size()) {
            for (const auto& import : c.file_scopes[at->file.value].imports) {
                auto item = json::Value::object();
                item.set("qualifier", c.atoms.get(import.qualifier));
                item.set("module", c.source_modules[import.target.value].name);
                imports.push(std::move(item));
            }
        }
        result.set("imports", std::move(imports));
        unknown.emplace_back("ownership");
        return result;
    }
};

json::Value envelope(const json::Value& request) {
    auto result = json::Value::object();
    result.set("schemaVersion", schema_version);
    result.set("kind", "yugo.query");
    if (const auto* id = request.find("id")) {
        result.set("id", *id);
    }
    return result;
}
json::Value error_member(const Failure& failure) {
    auto error = json::Value::object();
    error.set("code", failure.code);
    error.set("message", failure.message);
    if (!failure.candidates.is_null()) {
        error.set("candidates", failure.candidates);
    }
    return error;
}
}

json::Value failure(std::string_view code, std::string message, const json::Value* id) {
    auto request = json::Value::object();
    if (id) {
        request.set("id", *id);
    }
    auto result = envelope(request);
    result.set("error", error_member({std::string(code), std::move(message), {}}));
    return result;
}

json::Value answer(const ide::Snapshot& snapshot, const json::Value& request, const Unit& unit,
                   const Limits& limits) {
    auto result = envelope(request);
    if (!request.is_object()) {
        result.set("error", error_member({"Q0001", "a request is a JSON object", {}}));
        return result;
    }
    auto query = std::string(request.string_field("query").value_or(""));
    result.set("query", query);
    const auto& c = snapshot.compilation();
    auto described = json::Value::object();
    described.set("kind", unit.kind);
    described.set("root", unit.root);
    described.set("depth", unit.depth);
    described.set("errors", c.diagnostics.error_count());
    result.set("unit", std::move(described));

    auto items = limits.items;
    if (auto limit = request.integer_field("limit")) {
        if (*limit < 1) {
            result.set("error", error_member({"Q0001", "'limit' is at least 1", {}}));
            return result;
        }
        items = static_cast<size_t>(std::min<int64_t>(*limit, maximum_items));
    }
    Engine engine{snapshot, c, request, {std::min(items, maximum_items), limits.bytes}, {}};
    try {
        json::Value value;
        if (query == "symbols") {
            value = engine.symbols();
        } else if (query == "describe") {
            value = engine.describe();
        } else if (query == "definition") {
            value = engine.definition();
        } else if (query == "references") {
            value = engine.references();
        } else if (query == "members") {
            value = engine.members();
        } else if (query == "outline") {
            value = engine.outline();
        } else if (query == "interface") {
            value = engine.interface();
        } else if (query == "diagnostics") {
            value = engine.diagnostics();
        } else if (query == "context") {
            value = engine.context();
        } else {
            throw Failure{"Q0002",
                          query.empty() ? "the request has no 'query'"
                                        : "unknown query '" + query +
                                              "'; queries are symbols, describe, definition, "
                                              "references, members, outline, interface, "
                                              "diagnostics and context",
                          {}};
        }
        result.set("result", std::move(value));
    } catch (const Failure& failed) {
        result.set("error", error_member(failed));
        return result;
    }
    if (!engine.unknown.empty()) {
        auto unknown = json::Value::array();
        for (auto& fact : engine.unknown) {
            unknown.push(std::move(fact));
        }
        result.set("unknown", std::move(unknown));
    }
    result.set("truncated", engine.budget.truncated);
    return result;
}
}
