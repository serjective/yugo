#include "internal.h"
#include "yugo/token.h"

#include <algorithm>

namespace yugo::ide {
Snapshot::Snapshot(std::unique_ptr<Compilation> compilation)
    : compilation_(std::move(compilation)), index_(std::make_unique<Index>()) {
    const auto& c = *compilation_;
    index_->parents.resize(c.ast.size());
    index_->extents.resize(c.ast.size());
    index_->visited.resize(c.ast.size());
    index_->files.resize(c.sources.size() + 1);
    for (auto declaration : c.active_declarations()) {
        auto file = c.ast[declaration].span.file;
        if (file && file.value < index_->files.size()) {
            index_->files[file.value].roots.push_back(declaration);
        }
    }
    for (auto branch : c.selection.branches) {
        const auto& node = c.ast[branch.conditional];
        index_->files[node.span.file.value].conditions.push_back(node.condition());
    }
}
Snapshot::~Snapshot() = default;

FileId Snapshot::file(std::string_view name) const {
    return compilation_->sources.find(name);
}
const std::vector<NodeId>& Snapshot::roots(FileId file) const {
    static const std::vector<NodeId> none;
    if (!file || file.value >= index_->files.size()) {
        return none;
    }
    index_file(file);
    return index_->files[file.value].roots;
}
void Snapshot::index_file(FileId file) const {
    auto& entry = index_->files[file.value];
    if (entry.indexed) {
        return;
    }
    entry.indexed = true;
    const auto& ast = compilation_->ast;
    struct Frame {
        NodeId node;
        bool expanded = false;
    };
    std::vector<Frame> stack;
    // A node's own extent joins its name token: `.case` spans only the '.'.
    auto own_extent = [&](NodeId id) {
        auto span = ast[id].span;
        if (auto name = name_span(id); name && name->file == span.file) {
            span.begin = std::min(span.begin, name->begin);
            span.end = std::max(span.end, name->end);
        }
        return span;
    };
    auto enqueue = [&](const std::vector<NodeId>& roots) {
        for (auto root = roots.rbegin(); root != roots.rend(); ++root) {
            stack.push_back({*root});
            index_->extents[root->value] = own_extent(*root);
            index_->visited[root->value] = true;
        }
    };
    enqueue(entry.conditions);
    enqueue(entry.roots);
    while (!stack.empty()) {
        auto& frame = stack.back();
        auto id = frame.node;
        if (!frame.expanded) {
            frame.expanded = true;
            ast.for_each_child(id, [&](NodeId child) {
                if (child.value >= index_->parents.size() || index_->visited[child.value]) {
                    return;
                }
                index_->visited[child.value] = true;
                index_->parents[child.value] = id;
                index_->extents[child.value] = own_extent(child);
                stack.push_back({child});
            });
            continue;
        }
        stack.pop_back();
        auto parent = index_->parents[id.value];
        if (!parent) {
            continue;
        }
        auto& outer = index_->extents[parent.value];
        const auto& inner = index_->extents[id.value];
        if (inner.file == outer.file && inner.file == file) {
            outer.begin = std::min(outer.begin, inner.begin);
            outer.end = std::max(outer.end, inner.end);
        }
    }
}
NodeId Snapshot::parent(NodeId node) const {
    if (!node || node.value >= index_->parents.size()) {
        return {};
    }
    index_file(compilation_->ast[node].span.file);
    return index_->parents[node.value];
}
SourceSpan Snapshot::extent(NodeId node) const {
    if (!node || node.value >= index_->extents.size()) {
        return {};
    }
    auto file = compilation_->ast[node].span.file;
    if (file && file.value < index_->files.size()) {
        index_file(file);
    }
    auto result = index_->extents[node.value];
    return result.file ? result : compilation_->ast[node].span;
}
SourceSpan Snapshot::label_span(NodeId loop) const {
    const auto& syntax = compilation_->ast[loop];
    return {syntax.span.file, syntax.span.begin,
            syntax.span.begin + static_cast<uint32_t>(compilation_->atoms.get(syntax.label).size())};
}
std::optional<SourceSpan> Snapshot::name_span(NodeId node) const {
    const auto& c = *compilation_;
    const auto& syntax = c.ast[node];
    if (!syntax.name_offset || !syntax.span.file || !syntax.name) {
        return std::nullopt;
    }
    auto length = static_cast<uint32_t>(c.atoms.get(syntax.name).size());
    const auto& text = c.sources.file(syntax.span.file).text;
    if (syntax.name_offset + length > text.size()) {
        return std::nullopt;
    }
    return SourceSpan{syntax.span.file, syntax.name_offset, syntax.name_offset + length};
}
std::vector<NodeId> Snapshot::path_at(FileId file, uint32_t offset) const {
    std::vector<NodeId> path;
    if (!file || file.value >= index_->files.size()) {
        return path;
    }
    index_file(file);
    auto choose = [&](auto begin, auto end) {
        NodeId best;
        SourceSpan chosen;
        bool strict = false;
        for (auto it = begin; it != end; ++it) {
            auto span = extent(*it);
            if (span.file != file || offset < span.begin || offset > span.end) {
                continue;
            }
            bool inside = offset < span.end;
            auto size = span.end - span.begin;
            if (!best || (inside && !strict) ||
                (inside == strict && size < chosen.end - chosen.begin)) {
                best = *it;
                chosen = span;
                strict = inside;
            }
        }
        return best;
    };
    const auto& roots = index_->files[file.value].roots;
    auto current = choose(roots.begin(), roots.end());
    if (!current) {
        const auto& conditions = index_->files[file.value].conditions;
        current = choose(conditions.begin(), conditions.end());
    }
    const auto& ast = compilation_->ast;
    for (unsigned depth = 0; current && depth < 4096; ++depth) {
        path.push_back(current);
        std::vector<NodeId> children;
        ast.for_each_child(current, [&](NodeId child) {
            if (child.value < index_->parents.size() && index_->parents[child.value] == current) {
                children.push_back(child);
            }
        });
        current = choose(children.begin(), children.end());
    }
    return path;
}
NodeId Snapshot::node_at(FileId file, uint32_t offset) const {
    auto path = path_at(file, offset);
    return path.empty() ? NodeId{} : path.back();
}
sem::FunctionId Snapshot::function_of(NodeId node) const {
    auto& owners = index_->function_syntax;
    const auto& semantics = compilation_->semantics;
    if (owners.empty()) {
        // Prefer the checked, unexpanded function for a syntax node.
        for (uint32_t i = 1; i < semantics.functions.size(); ++i) {
            const auto& function = semantics.functions[i];
            if (!function.syntax || function.expansion_origin) {
                continue;
            }
            auto [entry, inserted] = owners.emplace(function.syntax.value, sem::FunctionId{i});
            if (!inserted && !semantics.functions[entry->second.value].body_checked &&
                function.body_checked) {
                entry->second = sem::FunctionId{i};
            }
        }
    }
    if (!index_->expanded) {
        index_->expanded = true;
        for (auto [extent, expansion] : semantics.extent_expansions) {
            for (auto statement : compilation_->ast.children(NodeId{expansion})) {
                index_->expansion_owners.emplace(statement.value, NodeId{extent});
            }
        }
    }
    NodeId inner;
    for (auto current = node; current; inner = current, current = parent(current)) {
        if (auto owner = index_->expansion_owners.find(current.value);
            owner != index_->expansion_owners.end() && !parent(current)) {
            current = owner->second;
        }
        const auto& syntax = compilation_->ast[current];
        if (syntax.kind == NodeKind::Closure) {
            // A capture's initializer is evaluated by the enclosing function.
            auto captures = compilation_->ast.children(syntax.captures());
            if (std::find(captures.begin(), captures.end(), inner) != captures.end()) {
                continue;
            }
        }
        if (syntax.kind == NodeKind::Function || syntax.kind == NodeKind::Closure ||
            syntax.kind == NodeKind::Deinit) {
            auto found = owners.find(current.value);
            return found == owners.end() ? sem::FunctionId{} : found->second;
        }
    }
    return {};
}
const std::vector<SourceSpan>& Snapshot::comments(FileId file) const {
    static const std::vector<SourceSpan> none;
    if (!file || file.value >= index_->files.size()) {
        return none;
    }
    tokens(file);
    return index_->files[file.value].comments;
}
const std::vector<Token>& Snapshot::tokens(FileId file) const {
    static const std::vector<Token> none;
    if (!file || file.value >= index_->files.size()) {
        return none;
    }
    auto& entry = index_->files[file.value];
    if (!entry.lexed) {
        entry.lexed = true;
        Atoms atoms;
        Diagnostics ignored(1);
        entry.tokens = lex(file, compilation_->sources, atoms, ignored, &entry.comments);
    }
    return entry.tokens;
}
}
