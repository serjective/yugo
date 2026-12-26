#ifndef YUGO_REWRITE_H
#define YUGO_REWRITE_H
#include "yugo/support.h"
#include <span>

namespace yugo::rewrite {
// All ranges refer to the caller's original files. Replacement text is a preview,
// never a machine-applicable fix. No type checking or symbol resolution is performed.
struct Capture {
    std::string name;
    SourceSpan expression;
};
struct Match {
    SourceSpan rule;
    SourceSpan expression;
    std::vector<Capture> captures;
    std::string replacement;
};

// Every rule observes the same source snapshot. Parse errors, failed expectations
// and overlapping matches return no partial results. Only the matcher owns side tables.
std::vector<Match> preview(const Sources& sources, FileId rules, std::span<const FileId> inputs,
                           Diagnostics& diagnostics);
} // namespace yugo::rewrite
#endif
