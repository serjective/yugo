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

struct Edit {
    SourceSpan original, replacement;
};

// The patch grammar only handles directives and selectors. The ordinary Yugo parser
// checks the replacement in the context of its actual declaration after splicing.
class PatchParser {
  public:
    PatchParser(FileId file, Sources& sources, Diagnostics& diagnostics)
        : sources_(sources), diagnostics_(diagnostics) {
        Atoms atoms;
        tokens_ = lex(file, sources, atoms, diagnostics);
        std::erase_if(tokens_, [](const Token& token) { return token.kind == TokenKind::Newline; });
    }
    bool apply(const fs::path& root, FileId input, std::vector<BodyOrigin>& origins) {
        if (diagnostics_.has_errors()) {
            return false;
        }
        auto start = current().span;
        std::string module;
        if (take("module") && !name(module)) {
            return false;
        }
        if (end()) {
            return error("expected a patch operation");
        }
        if (!index_.read(root, module, start, sources_, diagnostics_)) {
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
        ++cursor_;
        return true;
    }
    bool error(std::string message) {
        diagnostics_.error("E0568", current().span, std::move(message));
        return false;
    }
    bool name(std::string& result) {
        do {
            if (current().kind != TokenKind::Identifier) {
                return error("expected a name");
            }
            if (!result.empty()) {
                result += '.';
            }
            result += sources_.text(current().span);
            ++cursor_;
        } while (take("."));
        return true;
    }

    bool operation() {
        bool require = take("require");
        std::string expected;
        auto guard = current().span;
        if (!require) {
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
            ++cursor_;
            if (!take("replace") || !take("body")) {
                return error("expected 'replace body func' after the fingerprint");
            }
        }
        NodeKind kind = NodeKind::Function;
        if (!take("func")) {
            if (require && take("struct")) {
                kind = NodeKind::Struct;
            } else if (require && take("enum")) {
                kind = NodeKind::Enum;
            } else if (require && take("protocol")) {
                kind = NodeKind::Protocol;
            } else {
                return error("expected a function or a type requirement");
            }
        }
        auto selector = current().span;
        std::string key;
        if (!name(key)) {
            return false;
        }
        selector.end = tokens_[cursor_ - 1].span.end;
        const auto* target = index_.find(key, kind, selector, diagnostics_);
        if (!target) {
            return false;
        }
        if (kind != NodeKind::Function) {
            return true;
        }
        auto at = target->name_span();
        bool matches = true;
        target->file->significant({at.file, at.end, target->body().begin}, [&](const Token& item) {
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
            return false;
        }
        if (require) {
            return true;
        }
        if (expected != fingerprint(*target, sources_)) {
            diagnostics_.emit(
                {Severity::Error,
                 "E0571",
                 "upstream declaration changed for '" + key + "'",
                 guard,
                 {{at, "changed declaration"}},
                 {"review the upstream change before generating a new patch with yugoc patch init"},
                 {}});
            return false;
        }
        auto replacement = current().span;
        if (!take("{")) {
            return error("expected a replacement body");
        }
        unsigned depth = 1;
        while (depth && !end()) {
            auto token = tokens_[cursor_++];
            if (token.kind == TokenKind::LBrace) {
                ++depth;
            } else if (token.kind == TokenKind::RBrace) {
                --depth;
            }
            replacement.end = token.span.end;
        }
        if (depth) {
            return error("unclosed replacement body");
        }
        edits_[at.file].push_back({target->body(), replacement});
        return true;
    }

    bool write_edits(const fs::path& root, FileId input, std::vector<BodyOrigin>& origins) {
        for (auto& [id, edits] : edits_) {
            std::sort(edits.begin(), edits.end(),
                      [](auto& a, auto& b) { return a.original.begin > b.original.begin; });
            auto path = sources_.file(id).name;
            auto relative = fs::path(path).lexically_relative(root).generic_string();
            auto text = sources_.file(id).text;
            auto upper = text.size();
            for (const auto& edit : edits) {
                if (edit.original.end > upper) {
                    diagnostics_.error("E0568", edit.replacement, "overlapping body replacements");
                    return false;
                }
                upper = edit.original.begin;
                // A later replacement supersedes an earlier one. Keep exact byte offsets
                // for surviving ranges as each splice moves the suffix of this file.
                std::erase_if(origins, [&](BodyOrigin& prev) {
                    if (prev.path != relative || prev.offset < upper) {
                        return false;
                    }
                    if (prev.offset < edit.original.end) {
                        return true;
                    }
                    prev.offset = prev.offset - (edit.original.end - edit.original.begin) +
                                  (edit.replacement.end - edit.replacement.begin);
                    return false;
                });
                origins.push_back({relative,
                                   edit.original.begin,
                                   {input, edit.replacement.begin, edit.replacement.end}});
                text.replace(upper, edit.original.end - upper, sources_.text(edit.replacement));
            }
            auto output = sources_.add(path, std::move(text));
            ParsedFile checked;
            auto previous = diagnostics_.context_labels.size();
            for (const auto& edit : edits) {
                diagnostics_.context_labels.push_back({edit.replacement, "replacement body"});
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
        }
        return true;
    }
};
} // namespace

bool apply_structural_patch(const fs::path& stage, FileId file, std::vector<BodyOrigin>& origins,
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
                                         std::string_view selector, Sources& sources,
                                         Diagnostics& diagnostics) {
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
    result += "expecting \"" + fingerprint(*target, sources) + "\"\nreplace body func ";
    result += selector;
    result += sources.text({name.file, name.end, body.end});
    return result + "\n";
}
} // namespace yugo::project
