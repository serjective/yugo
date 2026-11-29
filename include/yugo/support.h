#ifndef YUGO_SUPPORT_H
#define YUGO_SUPPORT_H

#include <atomic>
#include <cstdint>
#include <deque>
#include <filesystem>
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace yugo {

template <class Tag> struct Id {
    uint32_t value = 0;
    explicit operator bool() const {
        return value != 0;
    }
    auto operator<=>(const Id&) const = default;
};
using FileId = Id<struct FileTag>;
using Atom = Id<struct AtomTag>;
struct Slice {
    uint32_t begin = 0, count = 0;
};
struct SourceSpan {
    FileId file;
    uint32_t begin = 0, end = 0;
    auto operator<=>(const SourceSpan&) const = default;
};
SourceSpan joined(SourceSpan a, SourceSpan b);

class Atoms {
  public:
    Atom intern(std::string_view text);
    // Stays valid while more atoms are interned: storage never moves its strings.
    std::string_view get(Atom id) const;

  private:
    // A deque, not a vector: growing one would move short strings and invalidate every view
    // that get() returned (the parser holds one across nested parsing that interns).
    std::deque<std::string> strings_{""};
    std::unordered_map<std::string, Atom> ids_;
};

struct SourceFile {
    std::string name, text;
    std::vector<uint32_t> lines;
    std::vector<bool> ascii = {};
};
struct SourcePosition {
    uint32_t line = 1, column = 1;
};
// Editor protocols count columns in code units of one of these encodings. Yugo spans
// are byte offsets, so Utf8 needs no conversion.
enum class PositionEncoding { Utf8, Utf16, Utf32 };
// A 0-based line and code-unit column, as in the Language Server Protocol.
struct LineCharacter {
    uint32_t line = 0, character = 0;
    auto operator<=>(const LineCharacter&) const = default;
};
// Offsets where lines start; \n, \r\n and a lone \r end a line (as in SourceFile::lines).
std::vector<uint32_t> line_starts(std::string_view text);
// The position of a byte offset (clamped to the text). An offset inside a scalar
// snaps to its start; an invalid byte counts as one unit in every encoding.
LineCharacter line_character(std::string_view text, std::span<const uint32_t> lines,
                             uint32_t offset, PositionEncoding encoding);
// The byte offset of a position, or none for a line past the end. A character past
// the line end clamps to it, one inside a scalar (a UTF-16 surrogate pair) snaps to
// the scalar start. offset_at(line_character(o)) == o at every scalar boundary that
// is not inside a line terminator.
std::optional<uint32_t> offset_at(std::string_view text, std::span<const uint32_t> lines,
                                  LineCharacter position, PositionEncoding encoding);
class PathMap {
  public:
    bool add(std::string_view rule);
    std::string apply(std::string_view path) const;
    bool empty() const {
        return rules_.empty();
    }
    const std::vector<std::pair<std::string, std::string>>& rules() const {
        return rules_;
    }

  private:
    std::vector<std::pair<std::string, std::string>> rules_;
};
class Sources {
  public:
    FileId add(std::string name, std::string text);
    const SourceFile& file(FileId id) const;
    std::string output_name(FileId id) const {
        return output_paths_.apply(file(id).name);
    }
    void map_output_paths(PathMap map) {
        output_paths_ = std::move(map);
    }
    const PathMap& output_paths() const {
        return output_paths_;
    }
    std::string_view text(SourceSpan span) const;
    SourcePosition position(SourceSpan span) const;
    FileId find(std::string_view name) const;
    // The one-scalar span at a 1-based line and Unicode-scalar column; a column past
    // the line end clamps to it. None for an unknown file or line.
    std::optional<SourceSpan> locate(FileId file, uint32_t line, uint32_t column) const;
    LineCharacter line_character(FileId file, uint32_t offset, PositionEncoding encoding) const;
    std::optional<uint32_t> offset_at(FileId file, LineCharacter position,
                                      PositionEncoding encoding) const;
    size_t size() const {
        return files_.size() - 1;
    }

  private:
    std::vector<SourceFile> files_{SourceFile{}};
    PathMap output_paths_;
};

enum class Severity { Error, Warning, Note };
struct Label {
    SourceSpan span;
    std::string message;
};
// Fix-its with the same group form one edit that applies together; different groups
// of one diagnostic are alternatives.
struct FixIt {
    SourceSpan span;
    std::string replacement;
    bool machine_applicable = true;
    uint8_t group = 0;
};
// Resource and stage identifiers must remain stable machine-readable strings.
struct ResourceLimit {
    std::string resource, phase, stage, scope, function;
    uint64_t used = 0, limit = 0;
};
struct Diagnostic {
    Severity severity = Severity::Error;
    std::string code, message;
    SourceSpan span;
    std::vector<Label> labels;
    std::vector<std::string> notes;
    std::vector<FixIt> fixes;
    // Rare detail stays off ordinary diagnostic/recursive expression stack frames.
    // Immutable sharing preserves value semantics when a diagnostic is copied.
    std::shared_ptr<const ResourceLimit> resource_limit = {};
};
struct WarningOptions {
    bool enabled = true;
    bool as_errors = false;
    std::vector<std::string> disabled;
    std::vector<std::string> requested;
    size_t limit = 100;
};
struct WarningName {
    std::string_view code, name;
    bool opt_in = false;
};
std::span<const WarningName> warning_names();
std::string_view warning_code(std::string_view name);
bool warning_opt_in(std::string_view code);
std::string warning_name_list();
class Diagnostics {
  public:
    explicit Diagnostics(size_t limit = 20) : limit_(limit ? limit : 1) {}
    void error(std::string code, SourceSpan span, std::string message);
    // Errors and notes are stored immediately. Warnings wait, deduplicated by code and
    // primary range (checks may revisit a body), until publish_warnings().
    void emit(Diagnostic diagnostic);
    void configure(WarningOptions options) {
        warnings_ = std::move(options);
    }
    const WarningOptions& warning_options() const {
        return warnings_;
    }
    bool warning_enabled(std::string_view code) const;
    // Appends pending warnings in source order, after every diagnostic so far, as errors
    // under -Werror. Idempotent; later warnings wait for the next call.
    void publish_warnings();
    size_t warning_count() const {
        return warning_total_;
    }
    // The files of warnings that disabled warning options dropped: a file without
    // published warnings is warning-free only when it is not listed here.
    const std::set<uint32_t>& suppressed_warning_files() const {
        return suppressed_;
    }
    bool has_errors() const {
        return errors_ != 0;
    }
    bool full() const {
        return errors_ >= limit_;
    }
    bool truncated() const {
        return full() || details_truncated_;
    }
    size_t error_count() const {
        return errors_;
    }
    const std::vector<Diagnostic>& all() const {
        return entries_;
    }
    std::string render_text(const Sources& sources) const;
    std::string render_json(const Sources& sources) const;
    std::vector<Label> context_labels;

  private:
    void store(Diagnostic diagnostic);
    size_t limit_, errors_ = 0;
    bool details_truncated_ = false;
    std::vector<Diagnostic> entries_;
    WarningOptions warnings_;
    std::vector<Diagnostic> pending_;
    std::set<std::tuple<std::string, uint32_t, uint32_t, uint32_t>> warned_;
    std::set<uint32_t> suppressed_;
    size_t warning_total_ = 0;
};
// Thrown by long-running analyses when their caller's cancellation flag is set. The
// partial results of a cancelled operation are incomplete and must be discarded.
struct Cancelled {};
inline void check_cancelled(const std::atomic<bool>* flag) {
    if (flag && flag->load(std::memory_order_relaxed)) {
        throw Cancelled{};
    }
}
unsigned utf8_length(std::string_view text, size_t offset);
std::optional<uint32_t> decode_utf8_scalar(std::string_view text);
std::string json_quote(std::string_view text);
std::optional<std::string_view> nearest_spelling(std::string_view name,
                                                 std::span<const std::string_view> candidates,
                                                 size_t limit = 2);
bool glob_match(std::string_view text, std::string_view pattern);
size_t edit_distance(std::string_view a, std::string_view b);
struct ModuleAlias {
    std::string name;
    std::filesystem::path directory;
};
// An -I entry of the form NAME=DIR with NAME a module name (an identifier); none for a plain
// directory (write ./a=b for a directory named "a=b").
std::optional<ModuleAlias> parse_module_alias(std::string_view entry);
std::vector<std::string> codesign_arguments(std::string_view tool, std::string_view identity,
                                            std::string_view entitlements, std::string_view path);
std::optional<std::string> read_file(const std::filesystem::path& path, std::string& error);
// Reads at most `limit` bytes; a larger file is an error, never a partial read.
std::optional<std::string> read_file(const std::filesystem::path& path, std::string& error,
                                     size_t limit);
bool write_file(const std::filesystem::path& path, std::string_view data, std::string& error);
bool write_file_atomic(const std::filesystem::path& path, std::string_view data,
                       std::string& error);
void merge_diagnostics(const Diagnostics& from, const Sources& from_sources, Diagnostics& into,
                       Sources& into_sources);

// An advisory exclusive lock (flock) on a lock file, created when missing. Each FileLock
// opens its own descriptor, so two locks on one path exclude each other across processes
// and across threads of one process. Released by release() or destruction.
class FileLock {
  public:
    FileLock() = default;
    ~FileLock();
    FileLock(FileLock&& other) noexcept;
    FileLock& operator=(FileLock&& other) noexcept;
    bool acquire(const std::filesystem::path& path, unsigned timeout_milliseconds,
                 std::string& error);
    void release();
    bool held() const {
        return fd_ != -1;
    }

  private:
    int fd_ = -1;
};
using EnvironmentLookup = std::function<std::optional<std::string>(std::string_view)>;
std::optional<std::string> process_environment(std::string_view name);
std::optional<std::filesystem::path> user_cache_directory(const EnvironmentLookup& lookup);
// Build products follow the compiler and standard library together; they must never
// fall back to a per-user cache.
std::optional<std::filesystem::path> build_cache_directory(const EnvironmentLookup& lookup,
                                                           const std::filesystem::path& local);

struct ProcessResult {
    int exit_code = -1, signal = 0;
    bool timed_out = false;
    std::string out, err, error;
    bool memory_exceeded = false;
    bool ok() const {
        return error.empty() && !timed_out && signal == 0 && exit_code == 0;
    }
};
using EnvironmentOverrides = std::vector<std::pair<std::string, std::string>>;
struct ProcessOptions {
    unsigned timeout_milliseconds = 30000; // 0 waits without a deadline.
    size_t output_limit = 16 * 1024 * 1024;
    EnvironmentOverrides environment{};
    // When set, only these variables are inherited from this process; `environment`
    // applies on top. Tools that must not see the user's configuration use this.
    std::optional<std::vector<std::string>> inherit_only{};
    // Without input the child inherits stdin; with it (even empty), stdin is a pipe that
    // receives `input` and then closes.
    std::optional<std::string_view> input{};
    std::filesystem::path directory{};
    // Optional resident-memory watchdog for the direct child, sampled while draining
    // its pipes. Exceeding it kills the process group. Not an allocation/sandbox limit.
    uint64_t resident_memory_bytes = 0;
    // Polled alongside deadlines; cancellation kills and reaps the process group.
    std::function<bool()> cancelled{};
    // When set, output goes here as it arrives (`errors` for stderr) instead of being
    // captured, with no capture limit; deadlines and cancellation still apply.
    std::function<void(bool errors, std::string_view bytes)> echo{};
};
// Captured stdout and stderr share an output budget. Timeout or exhaustion kills
// the child process group; no shell interprets args. Without `input` the child
// inherits stdin; with it, stdin is a pipe that receives `input` and then closes.
ProcessResult run_process(const std::vector<std::string>& args, unsigned timeout_seconds = 30,
                          size_t output_limit = 16 * 1024 * 1024,
                          const EnvironmentOverrides& environment = {},
                          std::optional<std::string_view> input = std::nullopt);
ProcessResult run_process(const std::vector<std::string>& args, const ProcessOptions& options);
ProcessResult run_attached(const std::vector<std::string>& args,
                           const EnvironmentOverrides& environment = {},
                           const std::filesystem::path& directory = {});
// An interactive child process: stdin is a pipe the caller writes, stdout and stderr
// are captured under one budget. Every operation has a deadline; destroying a running
// session kills its process group. Writing to a child that closed stdin fails
// without raising SIGPIPE in this process.
class ProcessSession {
  public:
    ProcessSession() = default;
    ~ProcessSession();
    ProcessSession(const ProcessSession&) = delete;
    ProcessSession& operator=(const ProcessSession&) = delete;
    bool start(const std::vector<std::string>& args, const EnvironmentOverrides& environment = {},
               size_t output_limit = 16 * 1024 * 1024);
    // Writes all bytes while draining output. False on timeout, a closed stdin or an
    // exceeded output budget.
    bool write(std::string_view bytes, unsigned timeout_milliseconds = 10000);
    void close_input();
    bool read_until(const std::function<bool(std::string_view out)>& done,
                    unsigned timeout_milliseconds);
    // Closes stdin and waits for the exit and the end of output; kills the process
    // group at the timeout. The result carries everything captured.
    ProcessResult wait(unsigned timeout_milliseconds);
    const std::string& out() const {
        return result_.out;
    }
    const std::string& err() const {
        return result_.err;
    }
    const std::string& error() const {
        return result_.error;
    }

  private:
    void pump(int milliseconds, std::string_view* pending = nullptr);
    void kill_group();
    int pid_ = -1, input_ = -1, output_ = -1, errors_ = -1, status_ = 0;
    bool exited_ = false;
    size_t limit_ = 0;
    ProcessResult result_;
};
void remove_tree(const std::filesystem::path& path, std::error_code& ec);
class TempDirectory {
  public:
    TempDirectory();
    TempDirectory(const std::filesystem::path& parent, std::string_view prefix);
    ~TempDirectory();
    TempDirectory(const TempDirectory&) = delete;
    TempDirectory& operator=(const TempDirectory&) = delete;
    const std::filesystem::path& path() const {
        return path_;
    }

  private:
    std::filesystem::path path_;
};

}
#endif
