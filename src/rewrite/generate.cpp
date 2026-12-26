#include "../project/patch_index.h"
#include "../project/patches.h"
#include "internal.h"

#include <algorithm>
#include <set>

namespace yugo::rewrite {
// The same ordered edits can be spliced into one body for the patch, or
// independently into the whole file for the round-trip comparison.
std::string detail::splice(const Sources& sources, SourceSpan range, std::span<const Match> edits) {
    std::string text;
    for (const auto& edit : edits) {
        text += sources.text({range.file, range.begin, edit.expression.begin});
        text += edit.replacement;
        range.begin = edit.expression.end;
    }
    text += sources.text(range);
    return text;
}

namespace {
namespace fs = std::filesystem;
constexpr size_t max_bytes = 16u << 20;
using detail::splice;

std::optional<std::string> render(Sources& sources, std::string_view module,
                                  std::span<const FileId> files, std::span<const Match> matches,
                                  Diagnostics& diagnostics) {
    project::patch::ModuleIndex index;
    std::set<FileId> seen;
    size_t total = 0;
    for (auto file : files) {
        if (!file || file.value > sources.size() || !seen.insert(file).second) {
            diagnostics.error("E0589", {}, "expected distinct module source files");
            return {};
        }
        auto size = sources.file(file).text.size();
        if (size > max_bytes || (total += size) > (64u << 20)) {
            diagnostics.error("E0584", {file, 0, 0}, "module exceeds rewrite source limits");
            return {};
        }
        if (!index.add_file(file, sources, diagnostics)) {
            return {};
        }
    }

    // The structural index visits implemented declarations, including methods
    // in extensions. Nested expressions belong to the enclosing patchable body.
    std::map<SourceSpan, std::string_view> bodies;
    for (const auto& [name, candidates] : index.index) {
        for (const auto& candidate : candidates) {
            const auto& node = candidate.file->ast[candidate.id];
            if (node.kind == NodeKind::Function && node.body()) {
                bodies.emplace(candidate.body(), name);
            }
        }
    }
    SourceSpan previous;
    size_t replacement_bytes = 0;
    for (const auto& match : matches) {
        auto span = match.expression;
        if (!seen.contains(span.file) || span.begin >= span.end ||
            span.end > sources.file(span.file).text.size() || span < previous ||
            (previous.file == span.file && previous.end > span.begin)) {
            diagnostics.error("E0589", {}, "expected ordered, disjoint matches from one module");
            return {};
        }
        if (sources.text(span) == match.replacement) {
            diagnostics.error("E0589", span, "rewrite would leave this expression unchanged");
            return {};
        }
        if ((replacement_bytes += match.replacement.size()) > max_bytes) {
            diagnostics.error("E0584", span, "replacement text exceeds 16 MiB");
            return {};
        }
        previous = span;
    }

    std::string result;
    if (!module.empty()) {
        result = "module " + std::string(module) + "\n\n";
    }
    size_t operations = 0;
    while (!matches.empty()) {
        auto first = matches.front().expression;
        auto it = bodies.upper_bound(first);
        if (it == bodies.begin() || (--it)->first.file != first.file ||
            first.begin <= it->first.begin || first.end >= it->first.end) {
            diagnostics.error("E0589", first,
                              "only expressions inside function or method bodies can be patched");
            return {};
        }
        const auto& [body, selector] = *it;
        auto* target = index.find(selector, NodeKind::Function, first, diagnostics);
        if (!target) {
            return {};
        }
        if (++operations > 1024) {
            diagnostics.error("E0584", first, "a patch may contain at most 1024 operations");
            return {};
        }
        size_t count = 1;
        while (count < matches.size() && matches[count].expression.file == body.file &&
               matches[count].expression.end < body.end) {
            ++count;
        }
        if (operations > 1) {
            result += '\n';
        }
        result += project::patch::body_header(*target, selector, sources);
        result += splice(sources, body, matches.first(count));
        result += '\n';
        if (result.size() > max_bytes) {
            diagnostics.error("E0584", first, "generated patch exceeds 16 MiB");
            return {};
        }
        matches = matches.subspan(count);
    }
    return result;
}

// Run the production patch reader against the exact preview bytes. Never
// stage from live paths or transfer user-controlled filenames to the sandbox.
bool verify(Sources& sources, std::string_view module, std::span<const FileId> files,
            std::span<const Match> matches, const std::string& patch, Diagnostics& diagnostics) {
    TempDirectory stage;
    auto directory = stage.path() / "src";
    std::string path(module);
    std::replace(path.begin(), path.end(), '.', '/');
    if (!path.empty()) {
        directory /= path;
    }
    fs::create_directories(directory);
    auto filename = [&](FileId file) { return directory / (std::to_string(file.value) + ".yugo"); };
    std::string error;
    for (auto file : files) {
        if (!write_file(filename(file), sources.file(file).text, error)) {
            diagnostics.error("E0002", {file, 0, 0}, error);
            return false;
        }
    }
    std::vector<project::PatchOrigin> origins;
    // Keep the generated text out of the caller's snapshot on success. On
    // failure copy the diagnostic sources so they outlive the temporary tree.
    Sources scratch;
    Diagnostics local;
    auto input = scratch.add("<generated.yugopatch>", patch);
    if (!project::apply_structural_patch(stage.path(), input, origins, scratch, local)) {
        merge_diagnostics(local, scratch, diagnostics, sources);
        return false;
    }
    for (auto file : files) {
        auto edits = std::ranges::equal_range(
            matches, file, {}, [](const Match& match) { return match.expression.file; });
        auto text = read_file(filename(file), error, max_bytes);
        auto size = uint32_t(sources.file(file).text.size());
        if (!text || *text != splice(sources, {file, 0, size}, edits)) {
            diagnostics.error("E0589", {file, 0, 0},
                              text ? "generated patch does not reproduce the preview" : error);
            return false;
        }
    }
    return true;
}
} // namespace

std::optional<std::string> generate_patch(Sources& sources, std::string_view module,
                                          std::span<const FileId> files,
                                          std::span<const Match> matches,
                                          Diagnostics& diagnostics) {
    if (diagnostics.has_errors()) {
        return {};
    }
    if (matches.empty()) {
        diagnostics.error("E0589", {}, "cannot generate a patch without matches");
        return {};
    }
    if (matches.size() > detail::max_matches || files.size() > 10000) {
        diagnostics.error("E0584", {}, "patch exceeds rewrite input limits");
        return {};
    }
    if (!module.empty() && !module_path_problem(module).empty()) {
        diagnostics.error("E0589", {}, "expected a dotted module name");
        return {};
    }
    auto patch = render(sources, module, files, matches, diagnostics);
    try {
        if (patch && verify(sources, module, files, matches, *patch, diagnostics)) {
            return patch;
        }
    } catch (const std::runtime_error& error) {
        diagnostics.error("E0002", {}, error.what());
    }
    return {};
}
} // namespace yugo::rewrite
