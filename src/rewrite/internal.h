#pragma once
#include "yugo/rewrite.h"
#include "yugo/semantic.h"
#include <map>
#include <unordered_set>

namespace yugo::rewrite::detail {
using CaptureId = Id<struct CaptureTag>;

struct Slot {
    std::string name;
    SourceSpan pattern, replacement;
    bool group = false;
};

struct Constraint {
    SourceSpan span;
    std::string name;
    CaptureId capture; // Empty for the direct callee of the outer call.
    sem::TypeId type;
    sem::FunctionId callee;
};

struct Rule {
    SourceSpan span, replacement;
    NodeId pattern;
    std::vector<Slot> slots;
    std::optional<uint32_t> expected;
    std::vector<Constraint> constraints;
};

struct Patterns {
    Ast ast;
    std::vector<Rule> rules;
    std::unordered_map<uint32_t, CaptureId> captures;
};

// Only the preview owns this index. The Collect and layout parses have distinct
// file and node IDs. Use original byte ranges and syntax kinds to join them.
struct Analysis {
    struct Fact {
        sem::TypeId type;
        sem::FunctionId callee;
        bool operator==(const Fact&) const = default;
    };
    std::map<std::pair<SourceSpan, NodeKind>, Fact> facts;
    std::unordered_set<uint32_t> skipped;
    bool check(const Sources& sources, std::span<const FileId> inputs, Patterns& patterns,
               Diagnostics& diagnostics, const Configure& configure);
    bool accepts(const Rule& rule, const Ast& ast, NodeId root,
                 std::span<const NodeId> bindings) const;
};

std::string splice(const Sources& sources, SourceSpan range, std::span<const Match> edits);
bool check_result(const Sources& sources, std::span<const FileId> inputs, SourceSpan rule,
                  Diagnostics& diagnostics, const Configure& configure);

constexpr size_t max_matches = 2048;
bool read_rules(const Sources& sources, FileId file, Atoms& atoms, Patterns& patterns,
                Diagnostics& diagnostics);

inline bool literal(NodeKind kind) {
    return kind == NodeKind::Integer || kind == NodeKind::Floating || kind == NodeKind::String ||
           kind == NodeKind::Bytes || kind == NodeKind::Byte || kind == NodeKind::Character ||
           kind == NodeKind::Boolean || kind == NodeKind::Nil;
}

// Closed list of forms whose syntax can be compared structurally. Captures can
// bind other complete expressions without teaching the matcher their internals.
inline bool supported(NodeKind kind) {
    return literal(kind) || kind == NodeKind::Name || kind == NodeKind::Call ||
           kind == NodeKind::Argument || kind == NodeKind::Member || kind == NodeKind::Index ||
           kind == NodeKind::Unary || kind == NodeKind::Binary || kind == NodeKind::Tuple ||
           kind == NodeKind::Array || kind == NodeKind::ArrayRepeat;
}
} // namespace yugo::rewrite::detail
