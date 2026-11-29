#ifndef YUGO_FORMAT_H
#define YUGO_FORMAT_H
#include "yugo/support.h"
#include <memory>
#include <optional>
#include <string>
#include <vector>

// Canonical source formatting. Token spellings and comment wording are retained,
// except optional statement semicolons. Every result is reparsed and verified.
namespace yugo::format {
struct FormatRange {
    uint32_t begin = 0, end = 0;
};
struct FormatEdit {
    uint32_t begin = 0, end = 0; // Input bytes; sorted, disjoint, UTF-8 boundaries.
    std::string text;
};
struct FormatOptions {
    uint32_t indent = 4;
    uint32_t max_blank_lines = 1;
    uint32_t column_limit = 100;  // Target, 20-1000; literals/comments may exceed it.
    std::optional<FormatRange> range = std::nullopt;
};
struct FormatResult {
    Sources sources;
    Diagnostics diagnostics{100};
    // The complete edited source; empty unless ok(). Whole-file formatting ends
    // nonempty output in one line break; a range preserves unselected file edges.
    std::string text;
    // Applying these edits in reverse order to the input produces text.
    std::vector<FormatEdit> edits;
    std::optional<FormatRange> range = std::nullopt;
    bool changed = false;
    bool ok() const {
        return !diagnostics.has_errors();
    }
};
std::unique_ptr<FormatResult> format_source(std::string name, std::string text,
                                            const FormatOptions& options = {});
}
#endif
