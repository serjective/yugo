#include "yugo/project.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <mutex>
#include <set>
#include <sys/stat.h>

// Publish immutable cache entries by rename so interrupted fetches cannot expose partial data.
namespace yugo::project {
std::optional<std::vector<TarFile>> read_source_tar(std::string_view, std::string&);
namespace {
constexpr size_t max_files = 10000;
constexpr uint64_t max_file_bytes = 16ull << 20, max_package_bytes = 64ull << 20;

const std::vector<std::string> inherited_environment{
    "PATH",          "HOME",          "USER",        "LOGNAME",         "TMPDIR",
    "SSH_AUTH_SOCK", "SSH_AGENT_PID", "GIT_SSH",     "GIT_SSH_COMMAND", "SSL_CERT_FILE",
    "SSL_CERT_DIR",  "http_proxy",    "https_proxy", "HTTP_PROXY",      "HTTPS_PROXY",
    "no_proxy",      "NO_PROXY",      "all_proxy",   "ALL_PROXY",       "XDG_CONFIG_HOME"};

std::string trimmed(std::string text) {
    while (!text.empty() && (text.back() == '\n' || text.back() == '\r' || text.back() == ' ')) {
        text.pop_back();
    }
    return text;
}
bool hex(std::string_view text) {
    return !text.empty() && std::all_of(text.begin(), text.end(), [](char c) {
        return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f');
    });
}

class CacheIndex final : public PackageIndex {
  public:
    CacheIndex(const CacheOptions& options, Diagnostics& diagnostics)
        : options_(options), diagnostics_(diagnostics), root_(options.directory / "v1") {}

    std::optional<std::vector<Release>> releases(const std::string& url,
                                                 std::string& error) override {
        if (!check_git(error) || !network("list the releases of " + url, error)) {
            return std::nullopt;
        }
        auto listed = git({"ls-remote", "--tags", "--", url}, std::nullopt, 120);
        if (!listed.ok()) {
            error = failure("git ls-remote", listed);
            return std::nullopt;
        }
        // Annotated tags appear twice: the tag object, then `^{}` with its commit.
        std::map<std::string, std::string> commits;
        std::vector<std::string> order;
        size_t start = 0;
        while (start < listed.out.size()) {
            auto end = listed.out.find('\n', start);
            auto line = listed.out.substr(start, end == std::string::npos ? end : end - start);
            start = end == std::string::npos ? listed.out.size() : end + 1;
            auto tab = line.find('\t');
            if (tab == std::string::npos) {
                continue;
            }
            auto commit = line.substr(0, tab);
            auto ref = line.substr(tab + 1);
            bool peeled = ref.ends_with("^{}");
            if (peeled) {
                ref.resize(ref.size() - 3);
            }
            if (!ref.starts_with("refs/tags/v") || !hex(commit)) {
                continue;
            }
            if (!commits.contains(ref)) {
                order.push_back(ref);
            }
            if (peeled || !commits.contains(ref)) {
                commits[ref] = commit;
            }
        }
        std::vector<Release> result;
        for (const auto& ref : order) {
            auto version = Version::parse(std::string_view(ref).substr(11));
            if (!version || std::any_of(result.begin(), result.end(),
                                        [&](const Release& r) { return r.version == *version; })) {
                continue;
            }
            result.push_back({*version, commits[ref]});
        }
        return result;
    }

    std::optional<std::string> commit(const std::string& url, const std::string& rev,
                                      std::string& error) override {
        auto mirror = ensure_mirror(url, error);
        if (!mirror) {
            return std::nullopt;
        }
        FileLock lock;
        if (!lock_source(url, lock, error)) {
            return std::nullopt;
        }
        if (auto found = resolve_rev(*mirror, rev)) {
            return found;
        }
        bool full = rev.size() == 40 || rev.size() == 64;
        std::string refused;
        if (full && fetch_commit(url, *mirror, rev, refused)) {
            return rev;
        }
        if (!refused.empty()) {
            error = refused;
            return std::nullopt;
        }
        if (!fetch_refs(url, *mirror, error)) {
            return std::nullopt;
        }
        if (auto found = resolve_rev(*mirror, rev)) {
            return found;
        }
        error = "no commit of the repository starts with " + rev;
        return std::nullopt;
    }

    std::optional<std::string> manifest(const std::string& url, const std::string& commit,
                                        std::string& error) override {
        if (!valid_commit(commit, error)) {
            return std::nullopt;
        }
        auto cached = root_ / "manifests" / source_key(url) / commit;
        std::string missing;
        if (auto text = read_file(cached, missing, 1 << 20)) {
            return text;
        }
        auto mirror = ensure_commit(url, commit, error);
        if (!mirror) {
            return std::nullopt;
        }
        auto blob = git({"-C", mirror->string(), "cat-file", "blob", commit + ":yugo.toml"},
                        std::nullopt, 120);
        if (!blob.ok()) {
            error = "E0540: commit " + commit.substr(0, 12) + " has no yugo.toml";
            return std::nullopt;
        }
        if (!store(cached, blob.out, error)) {
            return std::nullopt;
        }
        return blob.out;
    }

    std::optional<Files> fetch(const std::string& url, const std::string& commit,
                               std::string& error) override {
        if (!valid_commit(commit, error)) {
            return std::nullopt;
        }
        auto record = root_ / "commits" / source_key(url) / commit;
        std::string missing;
        if (auto tree = read_file(record, missing, 256); tree && valid_tree(*tree)) {
            auto directory = package_directory(*tree);
            std::error_code ec;
            if (std::filesystem::is_directory(directory, ec)) {
                return Files{directory, *tree};
            }
        }
        auto mirror = ensure_commit(url, commit, error);
        if (!mirror) {
            return std::nullopt;
        }
        FileLock lock;
        if (!lock_source(url, lock, error)) {
            return std::nullopt;
        }
        auto staged = stage(error);
        if (!staged) {
            return std::nullopt;
        }
        auto staging = staged->path() / "package";
        if (!export_tree(url, *mirror, commit, staging, error)) {
            return std::nullopt;
        }
        auto tree = tree_hash(staging, error);
        if (!tree) {
            return std::nullopt;
        }
        auto directory = install(staging, *tree, error);
        if (!directory || !store(record, *tree, error)) {
            return std::nullopt;
        }
        return Files{*directory, *tree};
    }

    std::optional<Files> fetch_archive(const std::string& url, const std::string& sha256,
                                       std::string& error) override {
        return fetch_archive_impl(url, sha256, error, true);
    }
    std::optional<Files> fetch_source_archive(const std::string& url, const std::string& sha256,
                                              std::string& error) override {
        return fetch_archive_impl(url, sha256, error, false);
    }
    std::optional<Files> fetch_archive_impl(const std::string& url, const std::string& sha256,
                                            std::string& error, bool require_manifest) {
        if (sha256.size() != 64 || !hex(sha256)) {
            error = "E0553: '" + sha256 + "' is not a SHA-256 checksum";
            return std::nullopt;
        }
        auto record = root_ / "archives" / (sha256 + (require_manifest ? ".tree" : ".source-tree"));
        std::string missing;
        if (auto tree = read_file(record, missing, 256); tree && valid_tree(*tree)) {
            auto directory = package_directory(*tree);
            std::error_code ec;
            if (std::filesystem::is_directory(directory, ec)) {
                return Files{directory, *tree};
            }
        }
        auto archive = root_ / "archives" / sha256;
        std::error_code ec;
        if (!std::filesystem::is_regular_file(archive, ec) || !matches(archive, sha256)) {
            if (!download(url, sha256, archive, error)) {
                return std::nullopt;
            }
        }
        auto image = read_file(archive, error, 256ull << 20);
        if (!image) {
            return std::nullopt;
        }
        if (image->size() >= 2 && static_cast<unsigned char>((*image)[0]) == 0x1F &&
            static_cast<unsigned char>((*image)[1]) == 0x8B) {
            auto unpacked = gunzip(archive, error, require_manifest ? 72ull << 20 : 576ull << 20);
            if (!unpacked) {
                return std::nullopt;
            }
            image = std::move(unpacked);
        }
        auto files = require_manifest ? read_tar(*image, error) : read_source_tar(*image, error);
        if (!files) {
            if (!error.starts_with("E055")) {
                error = "E0555: " + error;
            }
            error.insert(error.find(": ") + 2, url + ": ");
            return std::nullopt;
        }
        if (require_manifest && std::none_of(files->begin(), files->end(), [](const TarFile& file) {
                return file.path == "yugo.toml";
            })) {
            error = "E0540: " + url + " has no yugo.toml at its top level";
            return std::nullopt;
        }
        auto staged = stage(error);
        if (!staged) {
            return std::nullopt;
        }
        auto staging = staged->path() / "package";
        for (const auto& file : *files) {
            auto path = staging / file.path;
            std::filesystem::create_directories(path.parent_path(), ec);
            if (!write_file(path, file.contents, error)) {
                return std::nullopt;
            }
            chmod(path.c_str(), file.executable ? 0555 : 0444);
        }
        auto tree = tree_hash(staging, error);
        if (!tree) {
            return std::nullopt;
        }
        auto directory = install(staging, *tree, error);
        if (!directory || !store(record, *tree, error)) {
            return std::nullopt;
        }
        return Files{*directory, *tree};
    }

  private:
    ProcessResult git(std::vector<std::string> arguments, std::optional<std::string_view> input,
                      unsigned timeout_seconds, size_t output_limit = 64ull << 20) {
        std::vector<std::string> command{options_.git,
                                         "-c",
                                         "protocol.allow=never",
                                         "-c",
                                         "protocol.https.allow=always",
                                         "-c",
                                         "protocol.ssh.allow=always",
                                         "-c",
                                         "protocol.file.allow=always",
                                         "-c",
                                         "core.hooksPath=/dev/null",
                                         "-c",
                                         "core.fsmonitor=false",
                                         "-c",
                                         "credential.interactive=never"};
        command.insert(command.end(), arguments.begin(), arguments.end());
        ProcessOptions process;
        process.timeout_milliseconds = std::min(timeout_seconds, options_.timeout_seconds) * 1000;
        process.output_limit = output_limit;
        process.inherit_only = inherited_environment;
        process.environment = {{"GIT_TERMINAL_PROMPT", "0"},
                               {"GCM_INTERACTIVE", "never"},
                               {"LC_ALL", "C"},
                               {"GIT_ASKPASS", "/usr/bin/false"},
                               {"SSH_ASKPASS", "/usr/bin/false"}};
        process.input = input.value_or(std::string_view{});
        return run_process(command, process);
    }
    static std::string failure(const std::string& what, const ProcessResult& result) {
        if (!result.error.empty()) {
            return "E0551: " + what + " failed: " + result.error;
        }
        if (result.timed_out) {
            return "E0551: " + what + " timed out";
        }
        auto message = trimmed(result.err);
        if (message.size() > 600) {
            message = message.substr(0, 600) + "...";
        }
        return "E0551: " + what + " failed" + (message.empty() ? "" : ": " + message);
    }
    bool check_git(std::string& error) {
        std::lock_guard lock(mutex_);
        if (!git_checked_) {
            git_checked_ = true;
            auto version = git({"--version"}, std::nullopt, 30);
            unsigned major = 0, minor = 0;
            auto text = trimmed(version.out);
            if (!version.ok() ||
                std::sscanf(text.c_str(), "git version %u.%u", &major, &minor) != 2) {
                git_error_ = "E0550: git dependencies need git 2.20 or later, and '" +
                             options_.git + "' " +
                             (version.error.empty() ? "did not report a version"
                                                    : "cannot run: " + version.error);
            } else if (major < 2 || (major == 2 && minor < 20)) {
                git_error_ = "E0550: git dependencies need git 2.20 or later; '" + options_.git +
                             "' is " + text;
            }
        }
        error = git_error_;
        return git_error_.empty();
    }
    bool network(const std::string& what, std::string& error) {
        if (options_.offline) {
            error = "E0554: cannot " + what + " while offline";
            return false;
        }
        if (++network_ > options_.max_network) {
            error = "E0543: resolution needed more than " + std::to_string(options_.max_network) +
                    " network operations";
            return false;
        }
        return true;
    }

    // Commits become git arguments and cache paths, trees cache paths: exact forms only.
    static bool valid_commit(const std::string& commit, std::string& error) {
        if ((commit.size() == 40 || commit.size() == 64) && hex(commit)) {
            return true;
        }
        error = "E0551: '" + commit + "' is not a commit hash";
        return false;
    }
    static bool valid_tree(const std::string& tree) {
        return tree.size() == 75 && tree.starts_with("yt1-sha256:") && hex(tree.substr(11));
    }

    static bool matches(const std::filesystem::path& file, const std::string& sha256) {
        std::string error;
        auto text = read_file(file, error, 256ull << 20);
        return text && sha256_hex(*text) == sha256;
    }
    bool download(const std::string& url, const std::string& sha256,
                  const std::filesystem::path& archive, std::string& error) {
        if (!network("download " + url, error)) {
            return false;
        }
        auto staged = stage(error);
        if (!staged) {
            return false;
        }
        auto target = staged->path() / "archive";
        ProcessOptions process;
        process.timeout_milliseconds = options_.timeout_seconds * 1000 + 30000;
        process.output_limit = 1 << 20;
        process.inherit_only = inherited_environment;
        process.inherit_only->push_back("CURL_CA_BUNDLE");
        process.input = std::string_view{};
        auto fetched = run_process({options_.curl,
                                    "-q",
                                    "--proto",
                                    "=https",
                                    "--proto-redir",
                                    "=https",
                                    "--fail",
                                    "--location",
                                    "--max-redirs",
                                    "5",
                                    "--max-filesize",
                                    "268435456",
                                    "--connect-timeout",
                                    "30",
                                    "--max-time",
                                    std::to_string(options_.timeout_seconds),
                                    "--silent",
                                    "--show-error",
                                    "--output",
                                    target.string(),
                                    "--url",
                                    url},
                                   process);
        if (!fetched.ok()) {
            if (!fetched.error.empty() &&
                fetched.error.find("cannot execute") != std::string::npos) {
                error =
                    "E0550: archive dependencies need curl, and '" + options_.curl + "' cannot run";
            } else {
                error = failure("curl", fetched);
            }
            return false;
        }
        std::string problem;
        auto bytes = read_file(target, problem, 256ull << 20);
        if (!bytes) {
            error = "E0551: " + problem;
            return false;
        }
        auto actual = sha256_hex(*bytes);
        if (actual != sha256) {
            error =
                "E0553: the archive's SHA-256 is " + actual + ", but yugo.toml expects " + sha256;
            return false;
        }
        std::error_code ec;
        std::filesystem::create_directories(archive.parent_path(), ec);
        std::filesystem::rename(target, archive, ec);
        if (ec && !std::filesystem::is_regular_file(archive)) {
            error = "cannot store the archive in " + archive.string() + ": " + ec.message();
            return false;
        }
        return true;
    }
    std::optional<std::string> gunzip(const std::filesystem::path& archive, std::string& error,
                                      size_t output_limit) {
        ProcessOptions process;
        process.timeout_milliseconds = options_.timeout_seconds * 1000;
        process.output_limit = output_limit;
        process.inherit_only = std::vector<std::string>{"PATH"};
        process.input = std::string_view{};
        auto unpacked = run_process({options_.gzip, "-d", "-c", archive.string()}, process);
        if (!unpacked.ok()) {
            if (unpacked.error.find("capture limit") != std::string::npos) {
                error = "E0556: the archive unpacks to more than 72 MiB";
            } else if (unpacked.error.find("cannot execute") != std::string::npos) {
                error = "E0550: .tar.gz archives need gzip, and '" + options_.gzip + "' cannot run";
            } else {
                error = "E0555: the archive is not a valid gzip file";
            }
            return std::nullopt;
        }
        return std::move(unpacked.out);
    }

    std::string source_key(const std::string& url) const {
        return sha256_hex(normalize_source(url)).substr(0, 32);
    }
    std::filesystem::path package_directory(const std::string& tree) const {
        auto hex_part = tree.substr(tree.find(':') + 1);
        return root_ / "pkg" / hex_part;
    }
    bool store(const std::filesystem::path& path, std::string_view text, std::string& error) {
        std::error_code ec;
        std::filesystem::create_directories(path.parent_path(), ec);
        if (ec) {
            error = "cannot create " + path.parent_path().string() + ": " + ec.message();
            return false;
        }
        return write_file_atomic(path, text, error);
    }
    std::optional<TempDirectory> stage(std::string& error) {
        std::error_code ec;
        std::filesystem::create_directories(root_ / "tmp", ec);
        if (ec) {
            error = "cannot create the package cache in " + root_.string() + ": " + ec.message();
            return std::nullopt;
        }
        try {
            return std::optional<TempDirectory>(std::in_place, root_ / "tmp", "stage-");
        } catch (const std::exception& problem) {
            error = problem.what();
            return std::nullopt;
        }
    }
    bool lock_source(const std::string& url, FileLock& lock, std::string& error) {
        std::error_code ec;
        std::filesystem::create_directories(root_ / "locks", ec);
        return lock.acquire(root_ / "locks" / (source_key(url) + ".lock"),
                            options_.timeout_seconds * 1000, error);
    }
    std::optional<std::filesystem::path> install(const std::filesystem::path& staging,
                                                 const std::string& tree, std::string& error) {
        auto directory = package_directory(tree);
        std::error_code ec;
        std::filesystem::create_directories(directory.parent_path(), ec);
        if (std::filesystem::is_directory(directory, ec)) {
            return directory;
        }
        std::filesystem::rename(staging, directory, ec);
        if (ec && !std::filesystem::is_directory(directory)) {
            error = "cannot install the package into " + directory.string() + ": " + ec.message();
            return std::nullopt;
        }
        return directory;
    }

    std::optional<std::filesystem::path> ensure_mirror(const std::string& url, std::string& error) {
        if (!check_git(error)) {
            return std::nullopt;
        }
        auto mirror = root_ / "git" / (source_key(url) + ".git");
        std::error_code ec;
        if (std::filesystem::is_directory(mirror, ec)) {
            return mirror;
        }
        auto staged = stage(error);
        if (!staged) {
            return std::nullopt;
        }
        auto initial = staged->path() / "mirror.git";
        auto made = git({"init", "--quiet", "--bare", initial.string()}, std::nullopt, 60);
        if (!made.ok()) {
            error = failure("git init", made);
            return std::nullopt;
        }
        std::filesystem::create_directories(mirror.parent_path(), ec);
        std::filesystem::rename(initial, mirror, ec);
        if (ec && !std::filesystem::is_directory(mirror)) {
            error = "cannot create " + mirror.string() + ": " + ec.message();
            return std::nullopt;
        }
        return mirror;
    }
    bool has_commit(const std::filesystem::path& mirror, const std::string& commit) {
        return git({"-C", mirror.string(), "cat-file", "-e", commit + "^{commit}"}, std::nullopt,
                   60)
            .ok();
    }
    std::optional<std::string> resolve_rev(const std::filesystem::path& mirror,
                                           const std::string& rev) {
        auto parsed =
            git({"-C", mirror.string(), "rev-parse", "--verify", "--quiet", rev + "^{commit}"},
                std::nullopt, 60);
        auto commit = trimmed(parsed.out);
        if (!parsed.ok() || !hex(commit)) {
            return std::nullopt;
        }
        return commit;
    }
    bool fetch_commit(const std::string& url, const std::filesystem::path& mirror,
                      const std::string& commit, std::string& refused) {
        if (!network("fetch " + url, refused)) {
            return false;
        }
        auto fetched = git({"-C", mirror.string(), "fetch", "--quiet", "--no-tags", "--depth=1",
                            "--", url, commit},
                           std::nullopt, 600);
        return fetched.ok() && has_commit(mirror, commit);
    }
    bool fetch_refs(const std::string& url, const std::filesystem::path& mirror,
                    std::string& error) {
        if (!network("fetch " + url, error)) {
            return false;
        }
        auto fetched = git({"-C", mirror.string(), "fetch", "--quiet", "--", url,
                            "+refs/tags/*:refs/tags/*", "+refs/heads/*:refs/remotes/source/*"},
                           std::nullopt, 600);
        if (!fetched.ok()) {
            error = failure("git fetch", fetched);
            return false;
        }
        return true;
    }
    // The mirror, holding `commit`: fetched by hash, else with every tag and branch (for
    // servers that refuse requests by hash).
    std::optional<std::filesystem::path>
    ensure_commit(const std::string& url, const std::string& commit, std::string& error) {
        auto mirror = ensure_mirror(url, error);
        if (!mirror) {
            return std::nullopt;
        }
        FileLock lock;
        if (!lock_source(url, lock, error)) {
            return std::nullopt;
        }
        if (has_commit(*mirror, commit)) {
            return mirror;
        }
        std::string refused;
        if (fetch_commit(url, *mirror, commit, refused)) {
            return mirror;
        }
        if (!refused.empty()) {
            error = refused;
            return std::nullopt;
        }
        if (!fetch_refs(url, *mirror, error)) {
            return std::nullopt;
        }
        if (!has_commit(*mirror, commit)) {
            error = "E0551: " + url + " has no commit " + commit;
            return std::nullopt;
        }
        return mirror;
    }

    // Export files without checkout so git attributes, filters, and hooks cannot run.
    bool export_tree(const std::string& url, const std::filesystem::path& mirror,
                     const std::string& commit, const std::filesystem::path& destination,
                     std::string& error) {
        auto listed =
            git({"-C", mirror.string(), "ls-tree", "-r", "-z", "-l", "--full-tree", commit},
                std::nullopt, 120);
        if (!listed.ok()) {
            error = failure("git ls-tree", listed);
            return false;
        }
        struct Blob {
            std::string object, path;
            bool executable = false;
            uint64_t size = 0;
        };
        std::vector<Blob> blobs;
        std::set<std::string> folded, directories;
        uint64_t total = 0;
        size_t start = 0;
        while (start < listed.out.size()) {
            auto end = listed.out.find('\0', start);
            if (end == std::string::npos) {
                end = listed.out.size();
            }
            auto entry = std::string_view(listed.out).substr(start, end - start);
            start = end + 1;
            auto tab = entry.find('\t');
            if (tab == std::string_view::npos) {
                continue;
            }
            auto header = entry.substr(0, tab);
            auto path = std::string(entry.substr(tab + 1));
            auto first = header.find(' '), second = header.find(' ', first + 1);
            auto mode = header.substr(0, first);
            auto object =
                std::string(header.substr(second + 1, header.find(' ', second + 1) - second - 1));
            auto size_text = header.substr(header.find_last_of(' ') + 1);
            if (mode == "120000" || mode == "160000") {
                std::lock_guard lock(mutex_);
                diagnostics_.emit({Severity::Warning,
                                   "W0503",
                                   std::string(mode == "120000" ? "symbolic link" : "submodule") +
                                       " '" + path + "' in " + url + " is not part of the package",
                                   {},
                                   {},
                                   {"packages contain regular files only"},
                                   {}});
                continue;
            }
            if (mode != "100644" && mode != "100755") {
                continue;
            }
            if (auto problem = unsafe_package_path(path); !problem.empty()) {
                error = "E0555: " + url + " contains an unsafe path '" + path + "': " + problem;
                return false;
            }
            auto lower = path;
            std::transform(lower.begin(), lower.end(), lower.begin(),
                           [](char c) { return char(std::tolower(c)); });
            if (!folded.insert(lower).second) {
                error = "E0555: " + url + " has two files whose paths differ only in case: '" +
                        path + "'";
                return false;
            }
            for (auto slash = path.find('/'); slash != std::string::npos;
                 slash = path.find('/', slash + 1)) {
                directories.insert(path.substr(0, slash));
            }
            uint64_t size = std::strtoull(std::string(size_text).c_str(), nullptr, 10);
            if (size > max_file_bytes) {
                error = "E0556: '" + path + "' in " + url + " is larger than 16 MiB";
                return false;
            }
            total += size;
            if (blobs.size() >= max_files || total > max_package_bytes) {
                error = "E0556: " + url + " has more than " + std::to_string(max_files) +
                        " files or 64 MiB";
                return false;
            }
            blobs.push_back({object, path, mode == "100755", size});
        }
        for (const auto& blob : blobs) {
            if (directories.contains(blob.path)) {
                error = "E0555: '" + blob.path + "' in " + url + " is both a file and a directory";
                return false;
            }
        }
        std::string request;
        for (const auto& blob : blobs) {
            request += blob.object + "\n";
        }
        auto contents = git({"-C", mirror.string(), "cat-file", "--batch"}, request, 600,
                            total + blobs.size() * 128 + 4096);
        if (!contents.ok()) {
            error = failure("git cat-file", contents);
            return false;
        }
        size_t at = 0;
        std::error_code ec;
        std::filesystem::create_directories(destination, ec);
        for (const auto& blob : blobs) {
            auto newline = contents.out.find('\n', at);
            if (newline == std::string::npos) {
                error = "E0551: git cat-file returned truncated output";
                return false;
            }
            at = newline + 1;
            if (at + blob.size > contents.out.size()) {
                error = "E0551: git cat-file returned truncated output";
                return false;
            }
            auto path = destination / blob.path;
            std::filesystem::create_directories(path.parent_path(), ec);
            if (!write_file(path, std::string_view(contents.out).substr(at, blob.size), error)) {
                return false;
            }
            chmod(path.c_str(), blob.executable ? 0555 : 0444);
            at += blob.size + 1;
        }
        return true;
    }

    CacheOptions options_;
    Diagnostics& diagnostics_;
    std::filesystem::path root_;
    // fetch() runs on several threads: these are shared.
    std::mutex mutex_; // git_checked_, git_error_, diagnostics_
    bool git_checked_ = false;
    std::string git_error_;
    std::atomic<unsigned> network_{0};
};
}

std::string unsafe_package_path(std::string_view path) {
    if (path.empty()) {
        return "the path is empty";
    }
    if (path.size() > 4096) {
        return "the path is longer than 4096 bytes";
    }
    if (path.front() == '/') {
        return "it is absolute";
    }
    for (char c : path) {
        auto byte = static_cast<unsigned char>(c);
        if (byte < 0x20 || byte == 0x7F) {
            return "it contains control characters";
        }
        if (c == '\\' || c == ':') {
            return "it contains '\\' or ':'";
        }
    }
    size_t start = 0;
    while (start <= path.size()) {
        auto end = path.find('/', start);
        auto part = path.substr(start, end == std::string_view::npos ? std::string_view::npos
                                                                     : end - start);
        if (part.empty() || part == "." || part == "..") {
            return "it has an empty, '.' or '..' component";
        }
        if (part.size() > 255) {
            return "a component is longer than 255 bytes";
        }
        if (end == std::string_view::npos) {
            break;
        }
        start = end + 1;
    }
    return {};
}

std::unique_ptr<PackageIndex> cache_index(const CacheOptions& options, Diagnostics& diagnostics) {
    return std::make_unique<CacheIndex>(options, diagnostics);
}
}
