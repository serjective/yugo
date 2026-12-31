#ifndef YUGO_BUILD_GRAPH_H
#define YUGO_BUILD_GRAPH_H
#include "yugo/json.h"
#include "yugo/support.h"
#include <atomic>
#include <functional>
#include <map>
#include <mutex>
#include <set>

// Build descriptions contain no frontend or LLVM state. IDs belong to one Graph.
// Scripts publish versioned JSON; validate every reference before executing anything.
namespace yugo::build {
using ActionId = Id<struct ActionTag>;
using TargetId = Id<struct TargetTag>;
struct ArtifactRef {
    ActionId action;
    uint32_t output = 0;
};
struct Action {
    std::string name, kind = "command", directory, pool;
    std::vector<std::string> arguments, inputs, outputs, dependencies;
    EnvironmentOverrides environment;
    std::vector<std::string> inherit;
    std::vector<ActionId> prerequisites;
    std::string depfile, dependency_record;
    unsigned timeout_ms = 300000;
    // Job slots the action holds (`jobs` of an upstream cmake or autotools build, which runs
    // that many tools itself); at most --jobs.
    unsigned jobs = 1;
    bool cache = true, default_target = true;
    // Made by lowering (a native library's objects, a signed link's unsigned product, the
    // FFI receipt): built when needed, left out of `--list`.
    bool generated = false;
    json::Value properties = json::Value::object();
    SourceSpan span;
};
struct TestSuite {
    std::string name, directory;
    std::vector<std::string> arguments, dependencies, resources, labels, runner;
    EnvironmentOverrides environment;
    unsigned timeout_ms = 60000;
    int expected_exit = 0;
    // `skip-exit`: an exit status meaning "cannot run here" (CTest's SKIP_RETURN_CODE, such
    // as 77 when a host lacks a framework); the suite is reported skipped, not failed.
    std::optional<int> skip_exit;
    bool enabled = true, required = true, serial = false;
    // `default = false`: an opt-in suite runs only when a --suite entry names it or one of its
    // labels (a separate test project, such as one that boots an operating system).
    bool default_selected = true;
    // `expect-failure`: any nonzero exit passes (CTest's WILL_FAIL); a signal, a deadline or
    // a program that cannot start still fails, and a zero exit fails.
    bool expect_failure = false;
    std::string unavailable, description;
};
struct DiscoveredSuites {
    std::string lister, prefix;
    uint32_t output = 0;
    json::Value defaults = json::Value::object();
};
struct SuiteSelection {
    std::vector<std::string> include, exclude;
};
struct InstallEntry {
    std::string source, destination;
    // A directory's files to take (globs, `*` any run of characters): a pattern without '/'
    // matches a file's name, one with '/' its path below the directory; `exclude` wins. No
    // `include` takes every file.
    std::vector<std::string> include, exclude;
    std::optional<unsigned> mode;
};
struct Graph {
    std::vector<Action> actions;
    std::vector<TestSuite> tests;
    std::vector<DiscoveredSuites> discovered;
    std::vector<InstallEntry> install;
    std::vector<InstallEntry> publish;
    std::map<std::string, unsigned> pools;
    std::vector<ActionId> order;
    std::map<std::string, ActionId> names;
};
struct Context {
    std::filesystem::path root, directory, publish_directory;
    // [build] publish (or yugo.local.toml's) with its {profile} and {target} tokens; empty
    // for the default rule. A product built for another target than the invocation's is
    // published in that target's directory (publish_directory_for).
    std::string publish_template;
    std::string compiler, cc = "cc", cxx = "c++", ar = "ar", bindgen = "yugo-bindgen";
    // The Clang bindings use, by its resolved path: an upgrade that installs it elsewhere
    // (Homebrew's Cellar/llvm/<version>) changes the bindgen actions' keys.
    std::string clang;
    // Compilers other than the invoking one, as actions name them ("{toolchain:x}/bin/yugoc"),
    // that write dependency records (`--dependency-record`); others write Make rules.
    std::set<std::string> recording_compilers;
    std::string target, profile = "debug", runtime, sysroot, optimization;
    std::string macos_deployment_target;
    std::vector<std::string> compiler_flags;
    std::map<std::string, std::string> paths;
    // A graph can contain Windows products even on a host-target invocation.
    std::string windows_runtime, windows_linker = "lld-link", windows_ar = "llvm-ar";
    std::string windows_x86_runtime;
    bool x86_scalar = false;
    bool windows_ucrt = false;
};
class DigestCache;
struct ExecutionOptions {
    unsigned jobs = 2;
    // Digests shared with the caller (snapshot verification); execute() keeps its own
    // build/.yugo/digests.json cache when unset. The caller saves a shared one.
    DigestCache* digests = nullptr;
    bool explain = false, default_targets = true;
    std::vector<std::string> targets;
    std::function<bool()> cancelled;
    std::function<void(bool errors, std::string_view bytes)> console;
};
struct ExecutionResult {
    bool success = false;
    size_t executed = 0, reused = 0;
    std::map<std::string, std::vector<std::filesystem::path>> artifacts;
    json::Value events = json::Value::array();
};
std::optional<Graph> parse_graph(const Sources& sources, FileId file, Diagnostics& diagnostics);
bool add_discovered_suites(Graph& graph, const DiscoveredSuites& entry, std::string_view text,
                           Diagnostics& diagnostics);
bool validate(Graph& graph, Diagnostics& diagnostics);
json::Value describe(const Graph& graph);
// Lowers typed operations to argv actions. Does not execute tools or write files.
bool lower(Graph& graph, const Context& context, Diagnostics& diagnostics);
ExecutionResult execute(const Graph& graph, const Context& context, const ExecutionOptions& options,
                        Diagnostics& diagnostics, std::ostream& out, std::ostream& err);
std::string expand(std::string text, const Context& context,
                   const std::map<std::string, std::vector<std::filesystem::path>>& artifacts,
                   const std::filesystem::path& output = {});
std::optional<std::vector<size_t>>
select_suites(const Graph& graph, const SuiteSelection& selection, Diagnostics& diagnostics);
bool run_tests(const Graph& graph, const Context& context, const ExecutionResult& built,
               const ExecutionOptions& options, const std::vector<size_t>& suites,
               const std::filesystem::path& report, Diagnostics& diagnostics, std::ostream& out,
               std::ostream& err);
bool install(const Graph& graph, const Context& context, const ExecutionResult& built,
             const std::filesystem::path& prefix, Diagnostics& diagnostics);
// Links each published artifact this build produced at publish_directory/destination, as a
// relative symlink into its action's out/ directory. Only links yugoc published are
// replaced; their paths are recorded in build/.yugo/published.json for `yugoc clean`.
bool publish(const Graph& graph, const Context& context, const ExecutionResult& built,
             Diagnostics& diagnostics);
std::filesystem::path publish_directory_for(const Context& context, const std::string& triple);
std::string published_name(const InstallEntry& entry);
std::filesystem::path published_path(const Graph& graph, const Context& context,
                                     const InstallEntry& entry);
bool archive_package(const std::filesystem::path& root, const std::filesystem::path& output,
                     std::string& error);
// SHA-256 digests of regular files' bytes, kept between builds and reused while a file's
// device, inode, size and modification and status-change times (nanoseconds) are all
// unchanged. A program can set a file's mtime but not its ctime, so restoring an mtime
// after an edit still misses. A file changed within the last two seconds is not kept: a
// second write could leave the same times. Thread-safe; hashing runs outside the lock.
class DigestCache {
  public:
    // Starts from `file` (build/.yugo/digests.json), if it holds a valid cache. A file is
    // kept once unchanged for `settle_ns` (two seconds; tests pass 0).
    explicit DigestCache(std::filesystem::path file = {}, int64_t settle_ns = 2'000'000'000);
    std::optional<std::string> file_digest(const std::filesystem::path& path, std::string& error);
    bool save(std::string& error);

  private:
    struct Entry {
        uint64_t device = 0, inode = 0, size = 0;
        int64_t modified = 0, changed = 0;
        std::string digest;
    };
    std::filesystem::path file_;
    int64_t settle_ns_;
    std::mutex mutex_;
    std::map<std::string, Entry> entries_;
    bool dirty_ = false;
};
bool verify_snapshot(const std::filesystem::path& root, std::string_view expected,
                     std::string& error, DigestCache* digests = nullptr);
std::optional<std::string> directory_inventory(const std::filesystem::path& path,
                                               std::string& error, DigestCache* digests = nullptr);
std::optional<std::string> content_hash(const std::filesystem::path& path, std::string& error,
                                        DigestCache* digests = nullptr);
std::optional<std::vector<std::string>> read_depfile(std::string_view text, std::string& error);
std::optional<std::vector<std::string>> split_arguments(std::string_view text);
// Inputs a dependency record names, beside plain paths (content_hash) and `@directory:`
// (directory_inventory):
// - `@file:PATH`, the SHA-256 of a file's bytes;
// - `@yugo-members:PATH`, a module directory's listing (the sorted names of its regular
//   `.yugo` files; module_listing_hash);
// - `@yugo-directory:PATH`, a recursive module's direct source and child names;
// - `@absent:PATH`, "missing" while nothing exists there and "present" after.
// Any of them is "missing" when PATH does not exist.
std::optional<std::string> input_hash(std::string_view input, std::string& error,
                                      DigestCache* digests = nullptr);
std::string module_listing_hash(const std::vector<std::string>& members);
struct RecordedInput {
    std::string input, value;
};
std::optional<std::vector<RecordedInput>> read_dependency_record(std::string_view text,
                                                                 std::string& error);
}
#endif
