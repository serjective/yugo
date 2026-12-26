#ifndef YUGO_REWRITE_H
#define YUGO_REWRITE_H
#include "yugo/support.h"
#include <functional>
#include <span>

namespace yugo {
struct CompileOptions;
struct SourceInput;
} // namespace yugo

namespace yugo::rewrite {
// All ranges refer to the caller's original files. Replacement text is a preview,
// never a machine-applicable fix. Constraints check the original expressions only.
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

// Called only for rules with constraints. The default checks the inputs together
// as module Main. A host can configure import resolution and group the same files
// into modules. Callbacks must live through preview(). Report errors and return false
// if the requested project context is unavailable.
using Configure = std::function<bool(CompileOptions&, std::vector<SourceInput>&)>;

// Every rule observes the same source snapshot. Parse errors, failed expectations
// and overlapping matches return no partial results. Only the matcher owns side tables.
std::vector<Match> preview(const Sources& sources, FileId rules, std::span<const FileId> inputs,
                           Diagnostics& diagnostics, const Configure& configure = {});

// Pass a complete ordinary module and its ordered, non-overlapping preview from
// the same Sources snapshot. The result must reproduce every edit when applied
// to a private copy. No project files are modified.
std::optional<std::string> generate_patch(Sources& sources, std::string_view module,
                                          std::span<const FileId> files,
                                          std::span<const Match> matches, Diagnostics& diagnostics);
} // namespace yugo::rewrite
#endif
