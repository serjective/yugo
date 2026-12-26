#include "patches.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <cctype>
#include <iomanip>
#include <set>
#include <sstream>

namespace yugo::project {
bool forbidden_patch_path(std::string path) {
    if (!unsafe_package_path(path).empty()) {
        return true;
    }
    std::transform(path.begin(), path.end(), path.begin(),
                   [](unsigned char c) { return char(std::tolower(c)); });
    return path == "yugo.toml" || ("/" + path + "/").find("/.git/") != std::string::npos;
}

bool patchable_dependency(const Manifest& manifest, std::string_view alias,
                          const PackageNode& node) {
    // A [replace] entry can resolve a Git alias to a path. Only explicitly
    // declared paths can opt into patches on a local checkout.
    if (node.lock_id.empty()) {
        return false;
    }
    if (!node.identity.starts_with("path:")) {
        return true;
    }
    return std::any_of(manifest.dependencies.begin(), manifest.dependencies.end(),
                       [&](const auto& dependency) {
                           return dependency.alias == alias && dependency.kind == SourceKind::Path;
                       });
}

namespace fs = std::filesystem;

bool publish_patch(const std::filesystem::path& root, const std::string& output,
                   std::string_view text, Diagnostics& diagnostics) {
    if (forbidden_patch_path(output) || !output.ends_with(".yugopatch")) {
        diagnostics.error("E0566", {}, "use a new project-relative .yugopatch output path");
        return false;
    }
    auto path = root;
    for (const auto& part : fs::path(output)) {
        path /= part;
        if (fs::is_symlink(path)) {
            diagnostics.error("E0566", {}, "patch output cannot follow a symbolic link");
            return false;
        }
    }
    fs::create_directories(path.parent_path());
    // An exclusive link publishes a complete new file and cannot overwrite another author.
    TempDirectory stage(path.parent_path(), ".init-");
    auto file = stage.path() / "new";
    std::string error;
    if (!write_file(file, text, error)) {
        diagnostics.error("E0002", {}, error);
        return false;
    }
    std::error_code ec;
    fs::create_hard_link(file, path, ec);
    if (ec) {
        diagnostics.error("E0002", {}, "cannot create " + output + ": " + ec.message());
        return false;
    }
    return true;
}

namespace {

// Never follow a link in a project-supplied patch path.
std::optional<std::string> patch_bytes(const fs::path& root, const std::string& path,
                                       std::string& error) {
    if (forbidden_patch_path(path)) {
        error = "unsafe patch file path";
        return {};
    }
    auto file = root;
    for (const auto& part : fs::path(path)) {
        file /= part;
        if (fs::is_symlink(file)) {
            error = "patch paths cannot contain symbolic links";
            return {};
        }
    }
    if (!fs::is_regular_file(file)) {
        error = "expected a regular patch file";
        return {};
    }
    return read_file(file, error, 16 << 20);
}

// Validate file kinds separately. tree_hash deliberately omits non-regular files.
bool inspect_tree(const fs::path& root, bool native, const fs::path& copy, std::string& error,
                  bool checkout = false, TreeFiles* files = nullptr) {
    size_t count = 0;
    uint64_t total = 0;
    if (fs::is_symlink(root) || !fs::is_directory(root)) {
        error = "expected a source directory";
        return false;
    }
    std::set<std::string> names;
    for (fs::recursive_directory_iterator it(root), end; it != end; ++it) {
        const auto& entry = *it;
        auto relative = entry.path().lexically_relative(root).generic_string();
        auto key = relative;
        std::transform(key.begin(), key.end(), key.begin(),
                       [](unsigned char c) { return char(std::tolower(c)); });
        bool git = key == ".git" || key.ends_with("/.git");
        if (checkout && (git || (!native && (key == "build" || key == "yugo.local.toml" ||
                                             key == "yugo.lock")))) {
            it.disable_recursion_pending();
            continue;
        }
        if (entry.is_symlink() || (!entry.is_regular_file() && !entry.is_directory()) ||
            !unsafe_package_path(relative).empty() || git || !names.insert(key).second) {
            error = "unsafe or colliding source path: " + relative;
            return false;
        }
        if (entry.is_directory()) {
            continue;
        }
        auto size = entry.file_size();
        if (++count > (native ? 100000 : 10000) || size > (native ? 128ull : 16ull) * 1024 * 1024 ||
            (total += size) > (native ? 512ull : 64ull) * 1024 * 1024) {
            error = "patched source exceeds package size limits";
            return false;
        }
        if (files) {
            files->emplace_back(relative, entry.path());
        }
        if (!copy.empty()) {
            auto dest = copy / relative;
            fs::create_directories(dest.parent_path());
            fs::copy_file(entry.path(), dest);
            fs::permissions(dest, fs::perms::owner_write, fs::perm_options::add);
        }
    }
    return true;
}

bool apply_git(const fs::path& stage, std::string_view bytes, std::string& error) {
    // Only regular-file textual additions, edits and deletions. In particular reject
    // symlink creation before Git can process any subsequent hunk.
    if (bytes.find('\0') != bytes.npos) {
        error = "binary patch";
        return false;
    }
    for (auto tail = bytes; !tail.empty();) {
        auto end = tail.find('\n');
        auto line = tail.substr(0, end);
        if (line.starts_with("GIT binary patch") || line.starts_with("Binary files ") ||
            line.starts_with("old mode ") || line.starts_with("new mode ") ||
            line.starts_with("rename ") || line.starts_with("copy ") ||
            (line.starts_with("new file mode ") && line != "new file mode 100644") ||
            (line.starts_with("deleted file mode ") && line != "deleted file mode 100644")) {
            error = "only ordinary text changes, additions and deletions are supported";
            return false;
        }
        tail.remove_prefix(end == tail.npos ? tail.size() : end + 1);
    }
    ProcessOptions options;
    options.directory = fs::canonical(stage);
    options.input = bytes;
    options.inherit_only = std::vector<std::string>{"PATH", "TMPDIR", "SystemRoot"};
    options.environment = {{"GIT_CEILING_DIRECTORIES", options.directory.parent_path().string()},
                           {"GIT_CONFIG_NOSYSTEM", "1"},
                           {"GIT_CONFIG_GLOBAL", "/dev/null"},
                           {"LC_ALL", "C"}};
    options.output_limit = 1 << 20;
    auto result = run_process({process_environment("YUGO_GIT").value_or("git"), "apply",
                               "--whitespace=nowarn", "-p1", "--numstat", "-z", "--apply", "-"},
                              options);
    if (!result.ok() || result.out.empty()) {
        error =
            result.timed_out ? "git apply timed out" : result.error + result.err.substr(0, 4096);
        if (error.empty()) {
            error = "git apply reported no changes";
        }
        return false;
    }
    std::string_view stats = result.out;
    while (!stats.empty()) {
        auto end = stats.find('\0');
        auto line = stats.substr(0, end);
        auto tab = line.rfind('\t');
        if (end == stats.npos || line.starts_with("-") || tab == line.npos ||
            forbidden_patch_path(std::string(line.substr(tab + 1)))) {
            error = "patch targets an unsafe path, binary file or package manifest";
            return false;
        }
        stats.remove_prefix(end + 1);
    }
    return true;
}
} // namespace

bool inspect_checkout(const fs::path& root, bool native, const fs::path& copy, TreeFiles* files,
                      std::string& error) {
    try {
        return inspect_tree(root, native, copy, error, true, files);
    } catch (const fs::filesystem_error& e) {
        error = e.what();
        return false;
    }
}

std::optional<fs::path> prepare_patches(const fs::path& root, const fs::path& upstream,
                                        std::optional<std::string> verified_base,
                                        const std::string& id,
                                        const std::vector<PatchFile>& patches, bool locked,
                                        Lock& lock, Sources& sources, Diagnostics& diagnostics) {
    auto span = patches.front().span;
    auto fail = [&](std::string code, std::string message) -> std::optional<fs::path> {
        diagnostics.error(std::move(code), span, id + ": " + message);
        return {};
    };
    try {
        std::string error;
        bool native = id.starts_with("source:");
        bool checkout = !verified_base;
        if (checkout) {
            // Never let a source walk include the project or our own patch cache.
            auto directory = fs::canonical(upstream);
            auto contains = [&](const fs::path& path) {
                auto relative = fs::weakly_canonical(path).lexically_relative(directory);
                return !relative.empty() && *relative.begin() != "..";
            };
            if (contains(root) || contains(root / "build/.yugo/patched")) {
                return fail("E0566",
                            "a patched path cannot contain the root project or patch cache");
            }
            TreeFiles files;
            if (!inspect_checkout(upstream, native, {}, &files, error)) {
                return fail("E0566", "cannot snapshot local dependency: " + error);
            }
            verified_base = hash_tree_files(files, error);
            if (!verified_base) {
                return fail("E0567", error);
            }
        }
        const auto& base = *verified_base;
        LockedPatches record{base, {}, {}};
        // Only structural edits can be the origin of later compiler diagnostics.
        // Keep potentially large text diffs out of the project's persistent Sources.
        std::vector<FileId> files(patches.size());
        std::vector<std::string> diffs(patches.size());
        size_t total = 0;
        for (size_t i = 0; i < patches.size(); ++i) {
            const auto& patch = patches[i];
            span = patch.span;
            auto bytes = patch_bytes(root, patch.path, error);
            if (!bytes || (total += bytes->size()) > (64u << 20)) {
                return fail("E0566",
                            patch.path + ": " + (bytes ? "patch list exceeds 64 MiB" : error));
            }
            record.digests.push_back((patch.structural() ? "yugo1:" : "git1:") +
                                     sha256_hex(*bytes));
            if (patch.structural()) {
                files[i] = sources.add((root / patch.path).string(), std::move(*bytes));
            } else {
                diffs[i] = std::move(*bytes);
            }
        }
        auto& old = lock.patches[id];
        bool same = old.base == base && old.digests == record.digests;
        if (locked && !same) {
            if (checkout && !old.base.empty() && old.base != base) {
                span = patches.front().span;
                return fail("E0531",
                            "local source files changed and --locked forbids updating "
                            "yugo.lock, review the checkout and run yugoc check without --locked");
            }
            auto changed = std::mismatch(record.digests.begin(), record.digests.end(),
                                         old.digests.begin(), old.digests.end())
                               .first;
            if (changed != record.digests.end()) {
                span = patches[changed - record.digests.begin()].span;
            }
            return fail("E0531", "patch inputs changed and --locked forbids updating yugo.lock");
        }
        std::string key = "yugo-patches-1\n" + base + "\n";
        for (const auto& digest : record.digests) {
            key += digest + "\n";
        }
        auto parent = root / "build/.yugo/patched";
        fs::create_directories(parent);
        auto cache = parent / sha256_hex(key);
        auto target = cache / "tree";
        FileLock guard;
        if (!guard.acquire(cache.string() + ".lock", 30000, error)) {
            return fail("E0567", error);
        }
        auto verified = [&](const std::string& tree) {
            return inspect_tree(target, native, {}, error) && tree_hash(target, error) == tree;
        };
        if (fs::is_symlink(cache)) {
            return fail("E0557", "invalid patch cache directory");
        }
        if (same && fs::exists(target)) {
            // Local inputs were inspected and hashed above. Native archive
            // preparation already checked the original bytes.
            if (!checkout && (!inspect_tree(upstream, native, {}, error) ||
                              (!native && tree_hash(upstream, error) != base))) {
                return fail("E0557", "upstream files differ from the verified tree");
            }
            if (!verified(old.tree)) {
                return fail("E0557", "cached patched sources differ from yugo.lock");
            }
            return target;
        }
        TempDirectory temp(parent, ".stage-");
        auto stage = temp.path() / "tree";
        fs::create_directory(stage);
        if (!inspect_tree(upstream, native, stage, error, checkout) ||
            tree_hash(stage, error) != base) {
            return fail("E0557", error.empty() ? "source changed during patch preparation"
                                               : "cannot copy verified source: " + error);
        }
        std::vector<PatchOrigin> origins;
        for (size_t i = 0; i < patches.size(); ++i) {
            const auto& patch = patches[i];
            span = patch.span;
            if (patch.structural()) {
                diagnostics.context_labels.push_back(
                    {span, "patch " + std::to_string(i + 1) + " for " + id});
                bool applied =
                    apply_structural_patch(stage, files[i], origins, sources, diagnostics);
                diagnostics.context_labels.pop_back();
                if (!applied) {
                    return {};
                }
            } else if (!apply_git(stage, diffs[i], error)) {
                return fail("E0567", "cannot apply patch " + std::to_string(i + 1) + " (" +
                                         patch.path + "): " + error);
            }
            if (!inspect_tree(stage, native, {}, error)) {
                return fail("E0567", "cannot apply patch " + std::to_string(i + 1) + " (" +
                                         patch.path + "): " + error);
            }
        }
        auto tree = tree_hash(stage, error);
        if (!tree || (same && old.tree != *tree)) {
            return fail("E0557", "patched source differs from its recorded result: " + error);
        }
        if (fs::exists(target)) {
            if (!verified(*tree)) {
                return fail("E0557", "cached patched sources differ from reconstructed sources");
            }
        } else {
            // Origin metadata lives outside the source hash. It is only used when the
            // referenced bytes still agree with both the patch and compiled file.
            if (!origins.empty()) {
                std::ostringstream output;
                for (const auto& origin : origins) {
                    auto index =
                        std::find(files.begin(), files.end(), origin.patch.file) - files.begin();
                    output << record.digests[index] << ' ' << origin.patch.begin << ' '
                           << origin.patch.end << ' ' << origin.offset << ' '
                           << std::quoted(origin.path) << '\n';
                }
                if (!write_file(temp.path() / "origins", output.str(), error)) {
                    return fail("E0567", error);
                }
            }
            fs::rename(temp.path(), cache);
        }
        record.tree = *tree;
        old = std::move(record);
        return target;
    } catch (const std::exception& e) {
        return fail("E0567", e.what());
    }
}

void explain_patched_sources(const PackageGraph& graph, const Sources& inputs, Compilation& c) {
    // Keep the compiler independent of the patch format. Relate only diagnostics
    // whose entire primary range is contained in unchanged patch text.
    std::map<std::string, FileId> patches;
    std::vector<Diagnostic> notes;
    for (const auto& package : graph.packages) {
        if (package.upstream.empty()) {
            continue;
        }
        auto path = package.root.parent_path() / "origins";
        std::error_code ec;
        if (!fs::is_regular_file(fs::symlink_status(path, ec))) {
            continue;
        }
        std::string error;
        auto text = read_file(path, error, 16 << 20);
        if (!text) {
            continue;
        }
        if (patches.empty()) {
            for (uint32_t i = 1; i <= inputs.size(); ++i) {
                auto& file = inputs.file(FileId{i});
                if (file.name.ends_with(".yugopatch")) {
                    patches.emplace("yugo1:" + sha256_hex(file.text), FileId{i});
                }
            }
        }
        std::istringstream in(*text);
        std::string digest, relative;
        uint32_t begin, end, offset;
        while (notes.size() < 20 &&
               in >> digest >> begin >> end >> offset >> std::quoted(relative)) {
            if (!patches.contains(digest) || begin >= end ||
                !unsafe_package_path(relative).empty()) {
                continue;
            }
            const auto& input = inputs.file(patches.at(digest));
            if (end > input.text.size()) {
                continue;
            }
            auto file = c.sources.find((package.root / relative).string());
            if (!file) {
                continue;
            }
            std::string_view replacement(input.text.data() + begin, end - begin);
            const auto& source = c.sources.file(file).text;
            if (offset > source.size() ||
                source.compare(offset, replacement.size(), replacement) != 0) {
                // A later Git patch may have moved the block. Avoid guessing if ambiguous.
                auto moved = source.find(replacement);
                if (moved == source.npos || source.find(replacement, moved + 1) != source.npos) {
                    continue;
                }
                offset = uint32_t(moved);
            }
            for (const auto& diagnostic : c.diagnostics.all()) {
                auto span = diagnostic.span;
                if (span.file == file && span.begin >= offset &&
                    span.end <= offset + replacement.size()) {
                    auto patch = c.sources.find(input.name);
                    if (!patch) {
                        patch = c.sources.add(input.name, input.text);
                    }
                    notes.push_back(
                        {Severity::Note,
                         "N0568",
                         replacement.starts_with("{") ? "replacement body supplied here"
                                                      : "declaration supplied here",
                         {patch, begin + span.begin - offset, begin + span.end - offset},
                         {{span, "in patched dependency"}},
                         {},
                         {}});
                    break;
                }
            }
        }
    }
    for (auto& note : notes) {
        c.diagnostics.emit(std::move(note));
    }
}
} // namespace yugo::project
