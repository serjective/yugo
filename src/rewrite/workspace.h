#pragma once
#include "yugo/json.h"
#include "yugo/rewrite.h"

namespace yugo::rewrite::workspace {
bool local_package(const std::filesystem::path& root, Diagnostics& diagnostics);
bool local_source(const std::filesystem::path& root, const std::filesystem::path& path,
                  Diagnostics& diagnostics);

struct Change {
    FileId original, proposed;
    std::span<const Match> edits;
};

// Only called on the ordered preview of a local package. Keep both snapshots
// alive in Sources until diagnostics and the workspace edit have been emitted.
std::vector<Change> prepare(Sources& sources, std::span<const FileId> inputs,
                            std::span<const Match> matches, Diagnostics& diagnostics,
                            const Configure& recheck);
json::Value describe(const Sources& sources, std::span<const Change> changes,
                     std::string_view digest);
bool apply(const std::filesystem::path& root, std::string_view module, const Sources& sources,
           FileId rules, std::span<const FileId> inputs, std::span<const Change> changes,
           Diagnostics& diagnostics);
} // namespace yugo::rewrite::workspace
