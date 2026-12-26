#include "patches.h"
#include "yugo/sha256.h"
#include "yugo/syntax.h"

#include <algorithm>
#include <unordered_set>

namespace yugo::project {
namespace {
namespace fs = std::filesystem;

// Keep original tokens for spelling and the raw AST for roles and statement boundaries.
// No import resolution or target selection occurs while preparing a dependency.
struct ParsedFile {
    FileId id;
    Atoms atoms;
    Ast ast;
    std::vector<Token> tokens;
    std::unordered_map<uint32_t, SourceSpan> regions;
    std::unordered_set<uint32_t> separators;

    bool read(FileId input, Sources& sources, Diagnostics& diagnostics) {
        id = input;
        tokens = lex(id, sources, atoms, diagnostics);
        if (diagnostics.has_errors()) {
            return false;
        }
        ParseLayout layout;
        parse(tokens, sources, atoms, ast, diagnostics, &layout);
        for (auto region : layout.regions) {
            if (region.boundary) {
                regions.emplace(region.node.value, region.span);
            }
        }
        for (auto separator : layout.separators) {
            separators.insert(separator.begin);
        }
        return !diagnostics.has_errors();
    }

    SourceSpan region(NodeId node) const {
        auto found = regions.find(node.value);
        return found == regions.end() ? ast[node].span : found->second;
    }

    template <class Visit> void significant(SourceSpan span, Visit visit) const {
        auto start = std::lower_bound(
            tokens.begin(), tokens.end(), span.begin,
            [](const Token& token, uint32_t offset) { return token.span.begin < offset; });
        for (auto it = start; it != tokens.end() && it->span.begin < span.end; ++it) {
            if (it->kind != TokenKind::Newline && !separators.contains(it->span.begin) &&
                !visit(*it)) {
                break;
            }
        }
    }
};

struct Candidate {
    const ParsedFile* file;
    NodeId id, owner;
    bool conditional;

    SourceSpan name_span() const {
        auto& node = file->ast[id];
        return {file->id, node.name_offset,
                node.name_offset + uint32_t(file->atoms.get(node.name).size())};
    }
    SourceSpan body() const {
        return file->ast[file->ast[id].body()].span;
    }
};

std::string fingerprint(const Candidate& target, const Sources& sources) {
    const auto& file = *target.file;
    Sha256 hash;
    hash.update("yugo-declaration-1\n");
    auto field = [&](uint32_t value) {
        hash.update(std::to_string(value));
        hash.update(":");
    };
    auto token = [&](const Token& item) {
        auto spelling = sources.text(item.span);
        field(uint32_t(item.kind));
        field(uint32_t(spelling.size()));
        hash.update(spelling);
        return true;
    };
    if (target.owner) {
        // Guard the enclosing declaration's constraints, without pinning sibling methods.
        file.significant(file.region(target.owner), [&](const Token& item) {
            return item.kind != TokenKind::LBrace && token(item);
        });
    }
    hash.update("|");
    file.significant(file.region(target.id), token);
    hash.update("|");
    // Like the formatter's same_tree comparison, retain optional slots and list boundaries.
    // IDs and absolute offsets differ when the function moves between files.
    std::vector<NodeId> work{target.id};
    while (!work.empty()) {
        auto id = work.back();
        work.pop_back();
        const auto& node = file.ast[id];
        field(uint32_t(node.kind));
        field(uint32_t(node.op));
        field(uint32_t(node.modifiers));
        field(uint32_t(node.marks));
        field(bool(node.annotation()) | (bool(node.initializer()) << 1) |
              (bool(node.else_body()) << 2));
        for (auto slice : {node.children, node.generics, node.attributes, node.constraints,
                           node.contracts, node.borrow_sources()}) {
            field(slice.count);
        }
        if (node.kind == NodeKind::Closure || node.kind == NodeKind::Handler) {
            field(node.captures().count);
        }
        file.ast.for_each_child(id, [&](NodeId child) { work.push_back(child); });
    }
    return "sha256:" + hex_digest(hash.finish());
}

struct ModuleIndex {
    std::vector<std::unique_ptr<ParsedFile>> files;
    std::map<std::string, std::vector<Candidate>, std::less<>> index;

    // Names unavailable for new functions, including other kinds of declarations
    // and additions already planned against this snapshot.
    std::map<std::string, SourceSpan> occupied;

    void add(const ParsedFile& file, NodeId id, NodeId owner, bool conditional,
             const std::string& prefix) {
        const auto& node = file.ast[id];
        if (node.kind == NodeKind::ConditionalDeclaration ||
            node.kind == NodeKind::DeclarationBlock) {
            if (node.kind == NodeKind::ConditionalDeclaration) {
                add(file, node.body(), {}, true, prefix);
                if (node.else_body()) {
                    add(file, node.else_body(), {}, true, prefix);
                }
            } else {
                for (auto child : file.ast.children(id)) {
                    add(file, child, {}, true, prefix);
                }
            }
            return;
        }
        bool type = node.kind == NodeKind::Struct || node.kind == NodeKind::Enum ||
                    node.kind == NodeKind::Protocol;
        if (!type && node.kind != NodeKind::Function && node.kind != NodeKind::Extension) {
            if (node.name && node.kind != NodeKind::Import) {
                occupied.emplace(prefix + std::string(file.atoms.get(node.name)), node.span);
            }
            return;
        }
        auto name = prefix + std::string(file.atoms.get(node.name));
        if (node.kind != NodeKind::Extension) {
            index[name].push_back({&file, id, owner, conditional});
        }
        if (type || node.kind == NodeKind::Extension) {
            for (auto child : file.ast.children(id)) {
                add(file, child, id, conditional, name + ".");
            }
        }
    }

    bool read(const fs::path& root, std::string_view module, SourceSpan where, Sources& sources,
              Diagnostics& diagnostics) {
        std::string error;
        auto listed = list_sources(root, error, false);
        if (!listed) {
            diagnostics.error("E0568", where, error);
            return false;
        }
        for (const auto& entry : listed->modules) {
            if (module != entry.name || entry.files.empty()) {
                continue;
            }
            for (const auto& path : entry.files) {
                auto text = read_file(path, error, 16 << 20);
                if (!text) {
                    diagnostics.error("E0568", where, error);
                    return false;
                }
                auto& file = *files.emplace_back(std::make_unique<ParsedFile>());
                if (!file.read(sources.add(path.string(), std::move(*text)), sources,
                               diagnostics)) {
                    diagnostics.error("E0568", where,
                                      "the target module must parse before structural edits");
                    return false;
                }
                for (auto id : file.ast.declarations) {
                    add(file, id, {}, false, "");
                }
            }
            return true;
        }
        diagnostics.error("E0569", where,
                          "no source module '" +
                              (module.empty() ? std::string("<root>") : std::string(module)) + "'");
        return false;
    }

    const Candidate* find(std::string_view name, NodeKind kind, SourceSpan where,
                          Diagnostics& diagnostics) const {
        auto found = index.find(name);
        if (found == index.end()) {
            diagnostics.error("E0569", where, "no declaration named '" + std::string(name) + "'");
            return nullptr;
        }
        const auto& candidates = found->second;
        auto& target = candidates.front();
        if (candidates.size() != 1 || target.conditional) {
            std::vector<Label> labels;
            for (const auto& item : candidates) {
                if (labels.size() == 8) {
                    break;
                }
                labels.push_back({item.name_span(), "candidate declaration"});
            }
            diagnostics.emit({Severity::Error,
                              "E0570",
                              "ambiguous or conditional declaration '" + std::string(name) + "'",
                              where,
                              std::move(labels),
                              {},
                              {}});
            return nullptr;
        }
        auto& node = target.file->ast[target.id];
        if (node.kind != kind || (kind == NodeKind::Function && !node.body())) {
            diagnostics.emit({Severity::Error,
                              "E0569",
                              "expected a matching declaration with an implementation",
                              where,
                              {{target.name_span(), "found here"}},
                              {},
                              {}});
            return nullptr;
        }
        return &target;
    }
};

enum class Operation { Require, Body, Replace, Remove, Insert, Extend };

struct Edit {
    Operation op;
    SourceSpan original, replacement;
    uint32_t after = 0;
};

// The patch grammar only handles directives and selectors. The ordinary Yugo parser
// checks the replacement in the context of its actual declaration after splicing.
class PatchParser {
  public:
    PatchParser(FileId file, Sources& sources, Diagnostics& diagnostics)
        : sources_(sources), diagnostics_(diagnostics) {
        tokens_ = lex(file, sources, atoms_, diagnostics);
        skip_lines();
    }
    bool apply(const fs::path& root, FileId input, std::vector<PatchOrigin>& origins) {
        if (diagnostics_.has_errors()) {
            return false;
        }
        std::string module;
        auto module_span = current().span;
        if (take("module") && !name(module, module_span)) {
            return false;
        }
        if (end()) {
            return error("expected a patch operation");
        }
        if (!index_.read(root, module, module_span, sources_, diagnostics_)) {
            return false;
        }
        size_t count = 0;
        while (!end()) {
            if (++count > 1024) {
                return error("too many patch operations");
            }
            if (!operation()) {
                return false;
            }
        }
        return write_edits(root, input, origins);
    }

  private:
    Sources& sources_;
    Diagnostics& diagnostics_;
    ModuleIndex index_;
    Atoms atoms_;
    std::vector<Token> tokens_;
    size_t cursor_ = 0;
    std::map<FileId, std::vector<Edit>> edits_;

    const Token& current() const {
        return tokens_[cursor_];
    }
    bool end() const {
        return current().kind == TokenKind::End;
    }
    bool take(std::string_view text) {
        if (end() || sources_.text(current().span) != text) {
            return false;
        }
        advance();
        return true;
    }
    bool error(std::string message) {
        diagnostics_.error("E0568", current().span, std::move(message));
        return false;
    }
    bool name(std::string& result, SourceSpan& span) {
        span = current().span;
        do {
            if (current().kind != TokenKind::Identifier) {
                return error("expected a name");
            }
            if (!result.empty()) {
                result += '.';
            }
            result += sources_.text(current().span);
            span.end = current().span.end;
            advance();
        } while (take("."));
        return true;
    }

    // Keep newlines in the token stream for parsing the contents of declaration blocks.
    // The directive grammar ignores them.
    void skip_lines() {
        while (current().kind == TokenKind::Newline) {
            ++cursor_;
        }
    }
    void advance() {
        ++cursor_;
        skip_lines();
    }

    bool block(SourceSpan& span, Operation op, const std::string& key) {
        const auto open = cursor_;
        span = current().span;
        if (!take("{")) {
            return error(op == Operation::Body ? "expected a replacement body"
                                               : "expected a declaration block");
        }
        unsigned depth = 1;
        while (!end()) {
            if (current().kind == TokenKind::LBrace) {
                ++depth;
            } else if (current().kind == TokenKind::RBrace && --depth == 0) {
                break;
            }
            ++cursor_;
        }
        if (end()) {
            return error("unclosed patch block");
        }
        const auto close = cursor_;
        span.end = current().span.end;
        advance();
        if (op == Operation::Body) {
            return true;
        }
        return declarations(open, close, span, op, key);
    }

    bool declarations(size_t open, size_t close, SourceSpan& span, Operation op,
                      const std::string& key) {
        // Give the normal parser exactly the interior of the block. Keep the original
        // patch file and offsets for parser errors, including a missing token at EOF.
        span.begin = tokens_[open].span.end;
        span.end = tokens_[close].span.begin;
        std::vector<Token> fragment(tokens_.begin() + open + 1, tokens_.begin() + close);
        fragment.push_back({TokenKind::End, {span.file, span.end, span.end}, {}});
        Ast ast;
        parse(fragment, sources_, atoms_, ast, diagnostics_);
        if (diagnostics_.has_errors()) {
            return false;
        }
        bool replacing = op == Operation::Replace;
        if (ast.declarations.empty() || (replacing && ast.declarations.size() != 1)) {
            diagnostics_.error("E0568", span,
                               !replacing ? "expected at least one function"
                                          : "replace needs exactly one function");
            return false;
        }
        auto dot = key.rfind('.');
        auto owner = dot == key.npos ? 0 : dot + 1;
        auto scope = op == Operation::Extend ? key + "." : key.substr(0, owner);
        for (auto id : ast.declarations) {
            const auto& node = ast[id];
            if (node.kind != NodeKind::Function || !node.body()) {
                diagnostics_.error("E0568", node.span,
                                   "only function declarations with bodies are allowed here");
                return false;
            }
            auto name = atoms_.get(node.name);
            SourceSpan where{span.file, node.name_offset, node.name_offset + uint32_t(name.size())};
            if (replacing) {
                if (name != std::string_view(key).substr(owner)) {
                    diagnostics_.error("E0568", where,
                                       "the replacement must keep the function name");
                    return false;
                }
            } else if (!reserve_name(scope + std::string(name), where)) {
                return false;
            }
        }
        // The generated wrapper has one newline on either side. Keep all other bytes.
        auto text = sources_.text(span);
        if (text.starts_with("\r\n")) {
            span.begin += 2;
        } else if (text.starts_with("\n")) {
            ++span.begin;
        }
        // A trailing line comment must never consume the next upstream declaration.
        auto last = ast[ast.declarations.back()].body();
        auto suffix = sources_.text({span.file, ast[last].span.end, span.end});
        if (suffix == "\r\n" || suffix == "\n") {
            span.end -= uint32_t(suffix.size());
        }
        return true;
    }

    bool reserve_name(const std::string& key, SourceSpan where) {
        SourceSpan existing;
        if (auto found = index_.index.find(key); found != index_.index.end()) {
            existing = found->second.front().name_span();
        } else {
            auto [it, inserted] = index_.occupied.emplace(key, where);
            if (inserted) {
                return true;
            }
            existing = it->second;
        }
        diagnostics_.emit({Severity::Error,
                           "E0572",
                           "a declaration named '" + key + "' already exists",
                           where,
                           {{existing, "name already declared here"}},
                           {},
                           {}});
        return false;
    }

    bool operation() {
        Operation op;
        std::string expected;
        auto guard = current().span;
        if (take("require")) {
            op = Operation::Require;
        } else if (take("extend")) {
            op = Operation::Extend;
        } else if (take("insert")) {
            if (!take("after")) {
                return error("expected 'insert after func' and an existing function signature");
            }
            op = Operation::Insert;
        } else {
            if (!take("expecting") || current().kind != TokenKind::String) {
                return error("use 'expecting' with a fingerprint generated by yugoc patch init");
            }
            guard = current().span;
            auto literal = sources_.text(guard);
            expected = literal.substr(1, literal.size() - 2);
            if (expected.size() != 71 || !expected.starts_with("sha256:") ||
                expected.find_first_not_of("0123456789abcdef", 7) != expected.npos) {
                return error("expected a lowercase SHA-256 fingerprint");
            }
            advance();
            if (take("remove")) {
                op = Operation::Remove;
            } else if (take("replace")) {
                op = take("body") ? Operation::Body : Operation::Replace;
            } else {
                return error("expected 'replace body func', 'replace func' or 'remove func'");
            }
        }
        NodeKind kind = NodeKind::Function;
        if (op == Operation::Extend || !take("func")) {
            bool type = op == Operation::Extend || op == Operation::Require;
            if (type && take("struct")) {
                kind = NodeKind::Struct;
            } else if (type && take("enum")) {
                kind = NodeKind::Enum;
            } else if (op == Operation::Require && take("protocol")) {
                kind = NodeKind::Protocol;
            } else {
                return error(op == Operation::Extend ? "expected 'extend struct' or 'extend enum'"
                                                     : "expected a function or a type requirement");
            }
        }
        auto selector = current().span;
        std::string key;
        if (!name(key, selector)) {
            return false;
        }
        const auto* target = index_.find(key, kind, selector, diagnostics_);
        if (!target) {
            return false;
        }
        if (kind == NodeKind::Function && !signature(*target, selector, key)) {
            return false;
        }
        if (op == Operation::Require) {
            return true;
        }
        if (!expected.empty() && expected != fingerprint(*target, sources_)) {
            diagnostics_.emit(
                {Severity::Error,
                 "E0571",
                 "upstream declaration changed for '" + key + "'",
                 guard,
                 {{target->name_span(), "changed declaration"}},
                 {"review the upstream change before generating a new patch with yugoc patch init"},
                 {}});
            return false;
        }
        return plan_edit(op, *target, selector, key);
    }

    bool signature(const Candidate& target, SourceSpan selector, const std::string& key) {
        auto at = target.name_span();
        bool matches = true;
        target.file->significant({at.file, at.end, target.body().begin}, [&](const Token& item) {
            matches = take(sources_.text(item.span));
            return matches;
        });
        if (!matches) {
            diagnostics_.emit({Severity::Error,
                               "E0569",
                               "signature differs for '" + key + "'",
                               selector,
                               {{at, "upstream declaration"}},
                               {"copy the written signature with yugoc patch init"},
                               {}});
        }
        return matches;
    }

    bool plan_edit(Operation op, const Candidate& target, SourceSpan selector,
                   const std::string& key) {
        auto original = target.file->region(target.id);
        auto replacement = selector;
        if (op == Operation::Body) {
            original = target.body();
        } else if (op == Operation::Replace && !take("with")) {
            return error("expected 'with' and a block containing the replacement function");
        } else if (op == Operation::Insert) {
            original.begin = original.end;
        } else if (op == Operation::Extend) {
            // Insert before the type's closing brace, never into another extension.
            original.end = target.file->ast[target.id].span.end - 1;
            original.begin = original.end;
        }
        if (op != Operation::Remove && !block(replacement, op, key)) {
            return false;
        }
        edits_[original.file].push_back({op, original, replacement});
        return true;
    }

    bool write_edits(const fs::path& root, FileId input, std::vector<PatchOrigin>& origins) {
        for (auto& [id, edits] : edits_) {
            // Read the original once. Zero-width edits at a shared boundary keep patch order
            // and precede any replacement starting at that byte.
            std::stable_sort(edits.begin(), edits.end(),
                             [](auto& a, auto& b) { return a.original < b.original; });
            auto path = sources_.file(id).name;
            auto relative = fs::path(path).lexically_relative(root).generic_string();
            const auto& original = sources_.file(id).text;
            std::string text;
            text.reserve(original.size());
            std::vector<PatchOrigin> added;
            uint32_t cursor = 0;
            for (auto& edit : edits) {
                if (edit.original.begin < cursor) {
                    diagnostics_.error("E0568", edit.replacement, "overlapping structural edits");
                    return false;
                }
                text.append(original, cursor, edit.original.begin - cursor);
                cursor = edit.original.end;
                if (edit.op != Operation::Remove) {
                    bool insert = edit.op == Operation::Insert || edit.op == Operation::Extend;
                    if (insert) {
                        text += '\n';
                    }
                    added.push_back({relative,
                                     uint32_t(text.size()),
                                     {input, edit.replacement.begin, edit.replacement.end}});
                    text += sources_.text(edit.replacement);
                    if (insert) {
                        text += '\n';
                    }
                }
                edit.after = uint32_t(text.size());
            }
            text.append(original, cursor);
            if (text.size() > (16u << 20)) {
                diagnostics_.error("E0568", edits.back().replacement,
                                   "patched file exceeds 16 MiB");
                return false;
            }
            auto output = sources_.add(path, std::move(text));
            ParsedFile checked;
            auto previous = diagnostics_.context_labels.size();
            for (const auto& edit : edits) {
                if (diagnostics_.context_labels.size() - previous >= 8) {
                    break;
                }
                diagnostics_.context_labels.push_back({edit.replacement, "structural edit"});
            }
            bool valid = checked.read(output, sources_, diagnostics_);
            diagnostics_.context_labels.resize(previous);
            if (!valid) {
                return false;
            }
            std::string error;
            if (!write_file(path, sources_.file(output).text, error)) {
                diagnostics_.error("E0568", edits.front().replacement, error);
                return false;
            }
            // Map surviving earlier edits through the prefix ending at the last splice.
            std::erase_if(origins, [&](PatchOrigin& prev) {
                if (prev.path != relative) {
                    return false;
                }
                auto it = std::upper_bound(
                    edits.begin(), edits.end(), prev.offset,
                    [](auto offset, auto& edit) { return offset < edit.original.begin; });
                if (it == edits.begin()) {
                    return false;
                }
                --it;
                if (prev.offset < it->original.end) {
                    return true;
                }
                prev.offset = it->after + (prev.offset - it->original.end);
                return false;
            });
            origins.insert(origins.end(), added.begin(), added.end());
        }
        return true;
    }
};
} // namespace

bool apply_structural_patch(const fs::path& stage, FileId file, std::vector<PatchOrigin>& origins,
                            Sources& sources, Diagnostics& diagnostics) {
    // Keep the parsed module and edited copies local to one operation list. Only copy
    // diagnostic sources into the driver's project state on failure.
    Sources scratch;
    Diagnostics local;
    const auto& input = sources.file(file);
    auto patch = scratch.add(input.name, input.text);
    if (!PatchParser(patch, scratch, local).apply(stage, file, origins)) {
        merge_diagnostics(local, scratch, diagnostics, sources);
        return false;
    }
    return true;
}

std::optional<std::string> initial_patch(const fs::path& root, std::string_view module,
                                         std::string_view selector, std::string_view operation,
                                         Sources& sources, Diagnostics& diagnostics) {
    ModuleIndex index;
    if (!index.read(root, module, {}, sources, diagnostics)) {
        return {};
    }
    auto target = index.find(selector, NodeKind::Function, {}, diagnostics);
    if (!target) {
        return {};
    }
    auto name = target->name_span();
    auto body = target->body();
    std::string result;
    if (!module.empty()) {
        result = "module " + std::string(module) + "\n\n";
    }
    result += "expecting \"" + fingerprint(*target, sources) + "\"\n";
    if (operation == "remove" || operation == "replace") {
        result += operation;
        result += " func ";
        result += selector;
        auto signature = sources.text({name.file, name.end, body.begin});
        while (!signature.empty() &&
               std::string_view(" \t\r\n").find(signature.back()) != signature.npos) {
            signature.remove_suffix(1);
        }
        result += signature;
        if (operation == "replace") {
            result += "\nwith {\n";
            result += sources.text(target->file->region(target->id));
            result += "\n}";
        }
    } else {
        result += "replace body func ";
        result += selector;
        result += sources.text({name.file, name.end, body.end});
    }
    return result + "\n";
}
} // namespace yugo::project
