#ifndef YUGO_IDE_INTERNAL_H
#define YUGO_IDE_INTERNAL_H
#include "yugo/ide.h"

namespace yugo::ide {
// Lazy per-snapshot indexes (single-threaded by the Snapshot contract).
struct Snapshot::Index {
    struct File {
        std::vector<NodeId> roots;
        // Reachable guards are expressions for navigation, never declarations for completion.
        std::vector<NodeId> conditions;
        bool indexed = false, lexed = false, resolved = false;
        std::vector<SourceSpan> comments;
        std::vector<Token> tokens;
        std::vector<Occurrence> occurrences;
    };
    std::vector<File> files;
    std::vector<NodeId> parents;
    std::vector<SourceSpan> extents;
    std::vector<bool> visited;
    std::unordered_map<uint32_t, sem::FunctionId> function_syntax;
    bool expanded = false;
    std::unordered_map<uint32_t, NodeId> expansion_owners;
    bool named = false;
    std::unordered_map<std::string, NodeId> declarations;
    bool catalogued = false;
    std::vector<Symbol> catalogue;
    std::unordered_map<uint32_t, std::string> paths;
    std::unordered_map<std::string, std::vector<uint32_t>> by_name;
    std::unordered_map<uint32_t, std::vector<NodeId>> extension_blocks;
};
SymbolKind declaration_kind(const Compilation& c, NodeId declaration, NodeId parent);
}
#endif
