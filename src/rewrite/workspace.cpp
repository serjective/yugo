#include "workspace.h"
#include "internal.h"
#include "yugo/project.h"
#include "yugo/sha256.h"

#include <algorithm>

namespace yugo::rewrite::workspace {
namespace fs = std::filesystem;

bool local_package(const fs::path& root, Diagnostics& diagnostics) {
    if (!fs::is_regular_file(fs::symlink_status(root / "yugo.toml"))) {
        diagnostics.error("E0591", {},
                          "refactoring requires a local project with a regular yugo.toml");
        return false;
    }
    if (auto cache = user_cache_directory(process_environment)) {
        auto relative = root.lexically_relative(fs::weakly_canonical(*cache / "v1"));
        if (!relative.empty() && *relative.begin() != "..") {
            diagnostics.error("E0591", {}, "cannot refactor the package cache, use --output");
            return false;
        }
    }
    for (auto dir = root; dir != dir.root_path(); dir = dir.parent_path()) {
        if (fs::exists(dir / "yugo-vendor.toml") ||
            (dir.filename() == "patched" && dir.parent_path().filename() == ".yugo")) {
            diagnostics.error("E0591", {}, "cannot refactor imported packages, use --output");
            return false;
        }
    }
    return true;
}

bool local_source(const fs::path& root, const fs::path& path, Diagnostics& diagnostics) {
    // Paths come from list_sources. Reject links even if they resolve back
    // inside src/, and never cross a nested package boundary.
    auto src = root / "src";
    auto relative = path.lexically_relative(src);
    bool safe = !relative.empty() && *relative.begin() != ".." &&
                fs::is_regular_file(fs::symlink_status(path)) && fs::hard_link_count(path) == 1;
    for (auto parent = path.parent_path(); safe && parent != root; parent = parent.parent_path()) {
        safe = fs::is_directory(fs::symlink_status(parent)) && !fs::exists(parent / "yugo.toml");
    }
    if (!safe) {
        diagnostics.error("E0591", {},
                          "expected an unlinked source owned by this project: " + path.string());
    }
    return safe;
}

std::vector<Change> prepare(Sources& sources, std::span<const FileId> inputs,
                            std::span<const Match> matches, Diagnostics& diagnostics,
                            const Configure& recheck) {
    std::vector<Change> changes;
    std::vector<FileId> updated;
    size_t total = 0;
    for (auto file : inputs) {
        auto edits = std::ranges::equal_range(
            matches, file, {}, [](const Match& match) { return match.expression.file; });
        auto next = file;
        if (!edits.empty()) {
            for (const auto& match : edits) {
                if (sources.text(match.expression) == match.replacement) {
                    diagnostics.error("E0592", match.expression,
                                      "rewrite would leave this expression unchanged");
                    return {};
                }
            }
            const auto& input = sources.file(file);
            auto text = detail::splice(sources, {file, 0, uint32_t(input.text.size())}, edits);
            if (text.size() > (16u << 20)) {
                diagnostics.error("E0584", edits.front().expression,
                                  "rewritten file exceeds 16 MiB");
                return {};
            }
            next = sources.add(input.name, std::move(text));
            changes.push_back({file, next, edits});
            // Always parse changed files, including host-inactive files in a
            // mixture of constrained and syntax-only rules.
            Atoms atoms;
            Ast ast;
            auto tokens = lex(next, sources, atoms, diagnostics);
            if (!diagnostics.has_errors()) {
                parse(tokens, sources, atoms, ast, diagnostics);
            }
            if (diagnostics.has_errors()) {
                return {};
            }
        }
        if ((total += sources.file(next).text.size()) > (64u << 20)) {
            diagnostics.error("E0584", {next, 0, 0}, "rewritten sources exceed 64 MiB");
            return {};
        }
        updated.push_back(next);
    }
    if (recheck && !matches.empty() &&
        !detail::check_result(sources, updated, matches.front().rule, diagnostics, recheck)) {
        return {};
    }
    return changes;
}

json::Value describe(const Sources& sources, std::span<const Change> changes,
                     std::string_view digest) {
    auto report = json::Value::object();
    report.set("schemaVersion", 1);
    report.set("previewDigest", digest);
    report.set("positionEncoding", "utf-16");
    auto documents = json::Value::array();
    for (const auto& change : changes) {
        const auto& file = sources.file(change.original);
        auto document = json::Value::object();
        document.set("file", file.name);
        document.set("sha256", sha256_hex(file.text));
        auto position = [&](uint32_t byte) {
            auto p = sources.line_character(change.original, byte, PositionEncoding::Utf16);
            auto value = json::Value::object();
            value.set("line", p.line);
            value.set("character", p.character);
            return value;
        };
        auto edits = json::Value::array();
        for (const auto& match : change.edits) {
            auto range = json::Value::object();
            range.set("start", position(match.expression.begin));
            range.set("end", position(match.expression.end));
            auto edit = json::Value::object();
            edit.set("range", std::move(range));
            edit.set("original", sources.text(match.expression));
            edit.set("newText", match.replacement);
            edits.push(std::move(edit));
        }
        document.set("edits", std::move(edits));
        documents.push(std::move(document));
    }
    report.set("documents", std::move(documents));
    return report;
}

namespace {
bool current(const Sources& sources, FileId id, Diagnostics& diagnostics) {
    const auto& file = sources.file(id);
    std::string problem;
    if (fs::is_regular_file(file.name) &&
        read_file(file.name, problem, file.text.size()) == file.text) {
        return true;
    }
    diagnostics.error("E0590", {id, 0, 0}, "file changed during review, preview the project again");
    return false;
}

bool unchanged(const fs::path& root, std::string_view filter, const Sources& sources, FileId rules,
               std::span<const FileId> inputs, Diagnostics& diagnostics) {
    if (!local_package(root, diagnostics) || !current(sources, rules, diagnostics)) {
        return false;
    }
    std::string problem;
    auto listed = project::list_sources(root, problem, false);
    if (!listed) {
        diagnostics.error("E0590", {}, problem);
        return false;
    }
    for (const auto& module : listed->modules) {
        if (!filter.empty() && filter != (module.name.empty() ? "." : module.name)) {
            continue;
        }
        for (const auto& path : module.files) {
            if (inputs.empty() || path != sources.file(inputs.front()).name) {
                diagnostics.error("E0590", {}, "source list changed, preview the project again");
                return false;
            }
            if (!local_source(root, path, diagnostics) ||
                !current(sources, inputs.front(), diagnostics)) {
                return false;
            }
            inputs = inputs.subspan(1);
        }
    }
    if (!inputs.empty()) {
        diagnostics.error("E0590", {}, "source list changed, preview the project again");
        return false;
    }
    return true;
}
} // namespace

bool apply(const fs::path& root, std::string_view module, const Sources& sources, FileId rules,
           std::span<const FileId> inputs, std::span<const Change> changes,
           Diagnostics& diagnostics) {
    if (changes.empty()) {
        diagnostics.error("E0592", {rules, 0, 0}, "no edits to apply");
        return false;
    }
    // Stage in the package filesystem. Finish all fallible preparation before
    // replacing the first file, and retain backups through the last rename.
    TempDirectory stage(root, ".yugo-rewrite-");
    struct Pending {
        fs::path destination, backup, staged;
    };
    std::vector<Pending> pending;
    for (const auto& change : changes) {
        const auto& file = sources.file(change.original);
        // Mirror the source layout so recovery paths identify their originals.
        auto base = stage.path() / fs::path(file.name).lexically_relative(root);
        fs::create_directories(base.parent_path());
        auto& item =
            pending.emplace_back(file.name, base.string() + ".old", base.string() + ".new");
        auto mode = fs::status(item.destination).permissions();
        std::string error;
        if ((mode & (fs::perms::owner_write | fs::perms::group_write | fs::perms::others_write)) ==
                fs::perms::none ||
            !write_file_atomic(item.staged, sources.file(change.proposed).text, error) ||
            !write_file_atomic(item.backup, file.text, error)) {
            diagnostics.error("E0593", change.edits.front().expression,
                              error.empty() ? "source is read-only" : error);
            return false;
        }
        fs::permissions(item.staged, mode);
        fs::permissions(item.backup, mode);
    }
    if (!unchanged(root, module, sources, rules, inputs, diagnostics)) {
        return false;
    }
    for (size_t i = 0; i < pending.size(); ++i) {
        const auto& item = pending[i];
        std::error_code ec;
        fs::rename(item.staged, item.destination, ec);
        if (!ec) {
            continue;
        }
        auto failure = "cannot replace " + item.destination.string() + ": " + ec.message();
        bool restored = true;
        while (i > 0) {
            const auto& previous = pending[--i];
            fs::rename(previous.backup, previous.destination, ec);
            restored &= !ec;
        }
        if (!restored) {
            auto recovery = stage.path().string() + ".recovery";
            fs::rename(stage.path(), recovery);
            failure += ". Rollback incomplete, backups in " + recovery;
        }
        diagnostics.error("E0593", {}, failure);
        return false;
    }
    return true;
}
} // namespace yugo::rewrite::workspace
