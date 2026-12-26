#pragma once
#include "yugo/rewrite.h"
#include "yugo/syntax.h"

namespace yugo::rewrite::detail {
using CaptureId = Id<struct CaptureTag>;

struct Slot {
    std::string name;
    SourceSpan pattern, replacement;
    bool group = false;
};

struct Rule {
    SourceSpan span, replacement;
    NodeId pattern;
    std::vector<Slot> slots;
    std::optional<uint32_t> expected;
};

struct Patterns {
    Ast ast;
    std::vector<Rule> rules;
    std::unordered_map<uint32_t, CaptureId> captures;
};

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
