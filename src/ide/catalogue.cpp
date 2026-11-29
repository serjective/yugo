#include "internal.h"
#include "yugo/syntax.h"

#include <algorithm>

namespace yugo::ide {
namespace {
bool nominal(NodeKind kind) {
    return kind == NodeKind::Struct || kind == NodeKind::Enum || kind == NodeKind::Protocol;
}
bool catalogued_kind(NodeKind kind) {
    switch (kind) {
    case NodeKind::Function:
    case NodeKind::Struct:
    case NodeKind::Enum:
    case NodeKind::EnumCase:
    case NodeKind::Protocol:
    case NodeKind::Field:
    case NodeKind::Global:
    case NodeKind::Constant:
    case NodeKind::AssociatedType:
    case NodeKind::AssociatedBinding:
    case NodeKind::AttributeDeclaration:
        return true;
    default:
        return false;
    }
}
std::string_view last_component(std::string_view path) {
    auto dot = path.rfind('.');
    return dot == std::string_view::npos ? path : path.substr(dot + 1);
}
}

std::string_view Snapshot::module_of(FileId file) const {
    const auto& c = *compilation_;
    if (!file || file.value >= c.file_scopes.size()) {
        return {};
    }
    return c.source_modules[c.file_scopes[file.value].module.value].name;
}

void Snapshot::build_catalogue() const {
    if (index_->catalogued) {
        return;
    }
    index_->catalogued = true;
    const auto& c = *compilation_;
    struct Pending {
        NodeId node, parent;
        std::string prefix;
    };
    // Extensions wait until every type has its path: members are named through the
    // extended type, which may be declared later or in another module.
    std::vector<Pending> extensions;
    auto add = [&](NodeId root, NodeId root_parent, std::string root_prefix) {
        std::vector<Pending> work{{root, root_parent, std::move(root_prefix)}};
        while (!work.empty()) {
            auto [id, up, prefix] = std::move(work.back());
            work.pop_back();
            const auto& node = c.ast[id];
            if (node.kind == NodeKind::Extension) {
                extensions.push_back({id, up, std::move(prefix)});
                continue;
            }
            auto name = c.atoms.get(node.name);
            if (!catalogued_kind(node.kind) || name.empty()) {
                continue;
            }
            auto path = prefix + "." + std::string(name);
            if (nominal(node.kind)) {
                auto children = c.ast.children(id);
                for (auto child = children.rbegin(); child != children.rend(); ++child) {
                    work.push_back({*child, id, path});
                }
            }
            index_->by_name[std::string(name)].push_back(
                static_cast<uint32_t>(index_->catalogue.size()));
            index_->catalogue.push_back({declaration_kind(c, id, up), id});
            index_->paths.emplace(id.value, std::move(path));
        }
    };
    for (uint32_t file = 1; file <= c.sources.size(); ++file) {
        auto module = module_of(FileId{file});
        if (module.empty()) {
            continue;
        }
        for (auto root : roots(FileId{file})) {
            add(root, {}, std::string(module));
        }
    }
    // An extension inside an extension cannot be written, so one pass suffices.
    for (size_t i = 0; i < extensions.size(); ++i) {
        auto [id, up, prefix] = extensions[i];
        auto extended = c.semantics.extensions.find(id.value);
        std::string owner = prefix + "." + std::string(c.atoms.get(c.ast[id].name));
        if (extended != c.semantics.extensions.end()) {
            index_->extension_blocks[extended->second.value].push_back(id);
            if (auto found = index_->paths.find(extended->second.value);
                found != index_->paths.end()) {
                owner = found->second;
            }
        }
        for (auto child : c.ast.children(id)) {
            add(child, id, owner);
        }
    }
}
const std::vector<Symbol>& Snapshot::declarations() const {
    build_catalogue();
    return index_->catalogue;
}
std::string Snapshot::path(const Symbol& symbol) const {
    const auto& c = *compilation_;
    if (!symbol.declaration || symbol.declaration.value >= c.ast.size()) {
        return {};
    }
    build_catalogue();
    if (auto found = index_->paths.find(symbol.declaration.value); found != index_->paths.end()) {
        return found->second;
    }
    const auto& node = c.ast[symbol.declaration];
    auto name = std::string(c.atoms.get(node.name));
    if (symbol.kind == SymbolKind::Module) {
        return name;
    }
    for (auto up = parent(symbol.declaration); up; up = parent(up)) {
        if (auto found = index_->paths.find(up.value); found != index_->paths.end()) {
            return name.empty() ? found->second : found->second + "." + name;
        }
    }
    auto module = std::string(module_of(node.span.file));
    return name.empty() ? module : module + "." + name;
}
std::vector<Symbol> Snapshot::find(std::string_view text, size_t limit) const {
    build_catalogue();
    std::vector<Symbol> exact, trailing;
    auto found = index_->by_name.find(std::string(last_component(text)));
    if (found == index_->by_name.end()) {
        return exact;
    }
    for (auto entry : found->second) {
        const auto& symbol = index_->catalogue[entry];
        std::string_view full = index_->paths.at(symbol.declaration.value);
        if (full == text) {
            exact.push_back(symbol);
        } else if (full.size() > text.size() && full.ends_with(text) &&
                   full[full.size() - text.size() - 1] == '.') {
            trailing.push_back(symbol);
        }
    }
    auto& result = exact.empty() ? trailing : exact;
    if (result.size() > limit) {
        result.resize(limit);
    }
    return result;
}
std::vector<Symbol> Snapshot::members(const Symbol& type) const {
    const auto& c = *compilation_;
    std::vector<Symbol> result;
    if (!type.declaration || type.declaration.value >= c.ast.size() ||
        !nominal(c.ast[type.declaration].kind)) {
        return result;
    }
    build_catalogue();
    auto add = [&](NodeId owner) {
        for (auto child : c.ast.children(owner)) {
            if (index_->paths.contains(child.value)) {
                result.push_back({declaration_kind(c, child, owner), child});
            }
        }
    };
    add(type.declaration);
    if (auto blocks = index_->extension_blocks.find(type.declaration.value);
        blocks != index_->extension_blocks.end()) {
        for (auto block : blocks->second) {
            add(block);
        }
    }
    return result;
}
std::optional<Symbol> Snapshot::enclosing(NodeId node) const {
    const auto& c = *compilation_;
    build_catalogue();
    for (auto current = node; current && current.value < c.ast.size(); current = parent(current)) {
        if (index_->paths.contains(current.value)) {
            return Symbol{declaration_kind(c, current, parent(current)), current};
        }
    }
    return std::nullopt;
}
std::vector<std::string> Snapshot::conformances(const Symbol& type) const {
    std::vector<std::string> result;
    if (type.kind != SymbolKind::Type) {
        return result;
    }
    auto value = type_of(type);
    if (!value) {
        return result;
    }
    // Querying conformance updates only per-Compilation normalization caches.
    for (auto protocol : compilation_->semantics.types.protocols_of(value)) {
        if (protocol && protocol.value < compilation_->semantics.protocols.size()) {
            result.push_back(compilation_->semantics.protocols[protocol.value].name);
        }
    }
    return result;
}

std::vector<Symbol> Snapshot::bindings_at(FileId file, uint32_t offset) const {
    const auto& c = *compilation_;
    std::vector<Symbol> result;
    auto pattern_bindings = [&](NodeId pattern, std::vector<Symbol>& out) {
        std::vector<NodeId> pending{pattern};
        while (!pending.empty()) {
            auto part = pending.back();
            pending.pop_back();
            if (c.ast[part].kind == NodeKind::PatternBinding) {
                out.push_back({SymbolKind::Local, part});
            }
            c.ast.for_each_child(part, [&](NodeId child) { pending.push_back(child); });
        }
    };
    auto path = path_at(file, offset);
    for (auto it = path.rbegin(); it != path.rend(); ++it) {
        const auto& node = c.ast[*it];
        if (node.kind == NodeKind::Block) {
            std::vector<Symbol> block;
            for (auto statement : c.ast.children(*it)) {
                const auto& declared = c.ast[statement];
                if (declared.span.begin >= offset) {
                    break;
                }
                if ((declared.kind == NodeKind::Binding || declared.kind == NodeKind::Constant) &&
                    declared.name) {
                    block.push_back({SymbolKind::Local, statement});
                }
                if (declared.kind == NodeKind::Binding && declared.binding_pattern()) {
                    pattern_bindings(declared.binding_pattern(), block);
                } else if (declared.kind == NodeKind::Guard) {
                    pattern_bindings(declared.condition(), block);
                }
            }
            result.insert(result.end(), block.rbegin(), block.rend());
        } else if (node.kind == NodeKind::For && extent(node.body()).begin <= offset) {
            if (node.loop_pattern()) {
                pattern_bindings(node.loop_pattern(), result);
            } else if (node.name) {
                result.push_back({SymbolKind::Local, *it});
            }
        } else if (node.kind == NodeKind::Function || node.kind == NodeKind::Closure) {
            for (auto parameter : c.ast.children(*it)) {
                if (c.ast[parameter].kind == NodeKind::Parameter) {
                    result.push_back({SymbolKind::Parameter, parameter});
                }
            }
            if (node.kind == NodeKind::Function) {
                break;
            }
            for (auto capture : c.ast.children(node.captures())) {
                if (!c.semantics.evidence.contains(capture.value)) {
                    result.push_back({SymbolKind::Capture, capture});
                }
            }
        }
    }
    return result;
}

sem::TypeId Snapshot::expected_type(FileId file, uint32_t offset) const {
    const auto& c = *compilation_;
    const auto& semantics = c.semantics;
    auto path = path_at(file, offset);
    for (size_t i = path.size(); i-- > 0;) {
        const auto& node = c.ast[path[i]];
        auto inside = [&](NodeId child) {
            if (!child) {
                return false;
            }
            auto span = extent(child);
            return span.file == file && span.begin <= offset && offset <= span.end;
        };
        switch (node.kind) {
        case NodeKind::Call: {
            if (inside(node.callee())) {
                break;
            }
            auto help = signature_help(file, offset);
            if (!help || !help->declaration) {
                return {};
            }
            auto kind = c.ast[help->declaration].kind;
            if (kind != NodeKind::Function && kind != NodeKind::Struct) {
                return {};
            }
            std::vector<NodeId> declared;
            for (auto child : c.ast.children(help->declaration)) {
                if (c.ast[child].kind == NodeKind::Parameter ||
                    c.ast[child].kind == NodeKind::Field) {
                    declared.push_back(child);
                }
            }
            if (help->active >= declared.size()) {
                return {};
            }
            return type_of({kind == NodeKind::Struct ? SymbolKind::Field : SymbolKind::Parameter,
                            declared[help->active]});
        }
        case NodeKind::Return: {
            auto function = function_of(path[i]);
            if (!function || offset <= node.span.begin) {
                return {};
            }
            return semantics.functions[function.value].result;
        }
        case NodeKind::Binding:
            if (node.annotation() && inside(node.initializer())) {
                return type_of({SymbolKind::Local, path[i]});
            }
            break;
        case NodeKind::Assign:
            if (inside(node.rhs()) && node.lhs().value < semantics.info.size()) {
                return semantics.info[node.lhs().value].type;
            }
            break;
        case NodeKind::Function:
        case NodeKind::Closure:
            return {};
        default:
            break;
        }
    }
    return {};
}

std::vector<NodeId> Snapshot::handler_origins(FileId file, uint32_t offset, bool bindings) const {
    const auto& c = *compilation_;
    auto path = path_at(file, offset);
    for (auto it = path.rbegin(); it != path.rend(); ++it) {
        if (auto found = c.semantics.evidence_origins.find(it->value);
            found != c.semantics.evidence_origins.end()) {
            return found->second;
        }
        const auto& node = c.ast[*it];
        if (bindings && node.kind == NodeKind::ProvideBinding && node.annotation()) {
            auto name = extent(node.annotation());
            if (offset >= name.begin && offset <= name.end) {
                return {*it};
            }
        }
    }
    return {};
}
std::string Snapshot::handler_text(const std::vector<NodeId>& origins) const {
    const auto& c = *compilation_;
    std::string text;
    for (auto origin : origins) {
        const auto& syntax = c.ast[origin];
        auto line = std::to_string(c.sources.position(syntax.span).line);
        std::string entry;
        if (syntax.kind == NodeKind::ProvideBinding) {
            entry = "handled by `provide " + std::string(c.sources.text(syntax.span)) + "` (line " +
                    line + ")";
        } else if (syntax.kind == NodeKind::Closure) {
            entry = "handled by the handler this closure captures (line " + line + ")";
        } else if (syntax.kind == NodeKind::Call && origin.value < c.semantics.info.size()) {
            const auto& factory = c.semantics.functions[c.semantics.info[origin.value].target];
            entry = "handled by the default handler `" + factory.qualified_name + "()`";
        } else {
            entry = "handled by the caller's handler (`uses " +
                    std::string(c.sources.text(syntax.span)) + "`, line " + line + ")";
        }
        text += (text.empty() ? "" : "\n\n") + entry;
    }
    return text;
}
}
