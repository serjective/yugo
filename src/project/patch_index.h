#pragma once
#include "yugo/syntax.h"

#include <algorithm>
#include <map>
#include <unordered_set>

namespace yugo::project::patch {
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

std::string fingerprint(const Candidate& target, const Sources& sources);

// The caller supplies the body, including its braces. The header always
// describes and fingerprints the original implementation.
std::string body_header(const Candidate& target, std::string_view selector, const Sources& sources);

struct ModuleIndex {
    std::vector<std::unique_ptr<ParsedFile>> files;
    std::map<std::string, std::vector<Candidate>, std::less<>> index;

    // Names unavailable for new functions, including other kinds of declarations
    // and additions already planned against this snapshot.
    std::map<std::string, SourceSpan> occupied;

    bool add_file(FileId input, Sources& sources, Diagnostics& diagnostics);
    bool read(const std::filesystem::path& root, std::string_view module, SourceSpan where,
              Sources& sources, Diagnostics& diagnostics);
    const Candidate* find(std::string_view name, NodeKind kind, SourceSpan where,
                          Diagnostics& diagnostics) const;

  private:
    void add(const ParsedFile& file, NodeId id, NodeId owner, bool conditional,
             const std::string& prefix);
};
} // namespace yugo::project::patch
