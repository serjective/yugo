#ifndef YUGO_LSP_INTERNAL_H
#define YUGO_LSP_INTERNAL_H
#include "yugo/ide.h"
#include "yugo/json.h"
#include "yugo/lsp.h"
#include "yugo/rpc.h"
#include <chrono>
#include <condition_variable>
#include <deque>
#include <map>
#include <mutex>
#include <pthread.h>
#include <set>

// State fields marked guarded require mutex. Only the analysis thread may touch
// a Compilation or the Analysis that owns it.
namespace yugo::lsp {
using Clock = std::chrono::steady_clock;

constexpr size_t message_limit = size_t{32} << 20;
constexpr size_t response_limit = size_t{16} << 20;
constexpr size_t retained_units = 8;
constexpr size_t import_details = 16;

namespace errors {
constexpr int parse = -32700;
constexpr int invalid_request = -32600;
constexpr int method_not_found = -32601;
constexpr int invalid_params = -32602;
constexpr int internal = -32603;
constexpr int not_initialized = -32002;
constexpr int request_cancelled = -32800;
constexpr int content_modified = -32801;
constexpr int request_failed = -32803;
}

std::string uri_from_path(const std::filesystem::path& path);
std::optional<std::filesystem::path> path_from_uri(std::string_view uri);
json::Value position_json(LineCharacter position);
std::optional<LineCharacter> position_from_json(const json::Value* value);
json::Value range_json(const Sources& sources, SourceSpan span, PositionEncoding encoding);
std::string_view encoding_name(PositionEncoding encoding);
json::Value response(const json::Value& id, json::Value result);
json::Value error_response(const json::Value& id, int code, std::string message);
json::Value notification(std::string method, json::Value params);

struct UnitKey {
    enum class Kind {
        Program,
        Module,
        Project,
        ProjectTests,
        Manifest,
        Dependency,
        Ignored
    } kind = Kind::Program;
    std::string name;
    auto operator<=>(const UnitKey&) const = default;
    bool project() const {
        return kind == Kind::Project || kind == Kind::ProjectTests;
    }
};
struct Document {
    std::string uri;
    std::string name;
    std::optional<std::filesystem::path> path;
    int64_t version = 0;
    std::string text;
    UnitKey unit;
};
struct Settings {
    std::vector<std::filesystem::path> module_paths;
    std::vector<std::filesystem::path> package_roots;
    size_t max_errors = 100;
    unsigned diagnostics_delay = 150;
    CheckDepth depth = CheckDepth::Full;
    std::string docs_base;
    bool code_lens = true;
    bool unnecessary_tag = false;
    std::vector<std::string> enabled_warnings;
};
WarningOptions warning_options(const Settings& settings,
                               const std::vector<std::string>& disabled = {},
                               const std::vector<std::string>& enabled = {});
void apply_settings(Settings& settings, const json::Value& value, const std::filesystem::path& root,
                    std::vector<std::string>& problems);

struct Analysis {
    UnitKey unit;
    uint64_t generation = 0;
    std::unique_ptr<ide::Snapshot> snapshot;
    const Compilation& compilation() const {
        return snapshot->compilation();
    }
    std::vector<FileId> roots;
    std::map<std::string, int64_t> versions;
    std::set<std::string> loaded;
    double milliseconds = 0;
    std::shared_ptr<void> keepalive;
    std::optional<ProjectImports> project_modules;
    std::function<std::optional<ForeignSourceLocation>(std::string_view, uint32_t)> source_origin;
};
struct Unit {
    UnitKey key;
    uint64_t generation = 1;
    bool dirty = true;
    Clock::time_point changed = Clock::now(), used = Clock::now();
    std::set<std::string> loaded;
    std::shared_ptr<Analysis> analysis;
};
// What a build needs, copied under the lock so the build itself runs unlocked.
struct BuildInput {
    UnitKey unit;
    uint64_t generation = 0;
    Settings settings;
    std::vector<std::filesystem::path> roots;
    std::map<std::string, Document> documents;
};
// Null when cancelled or when the unit's program document is no longer open.
std::shared_ptr<Analysis> build_unit(const BuildInput& input, const ServerOptions& options,
                                     const std::atomic<bool>& cancel);
std::string_view unit_kind_name(UnitKey::Kind kind);
std::shared_ptr<Analysis> failed_unit(const BuildInput& input, std::string message);
UnitKey unit_of(const Document& document, const std::vector<std::filesystem::path>& roots,
                const ServerOptions& options);

json::Value diagnostics_json(const Analysis& analysis, const Document& document,
                             const std::map<std::string, std::string>& uris,
                             PositionEncoding encoding, const Settings& settings);

struct Request {
    json::Value id;
    std::string method;
    json::Value params;
};
struct RequestError {
    int code = errors::invalid_params;
    std::string message;
};
enum class Lifecycle { Uninitialized, Running, ShutDown, Exited };
struct Target {
    Document document;
    std::shared_ptr<Analysis> analysis;
    FileId file;
};
using RequestHandler = json::Value (*)(Server::State& state, const Request& request);
const std::map<std::string, RequestHandler, std::less<>>& request_handlers();
json::Value semantic_tokens_legend();
}

namespace yugo::lsp {
struct Server::State {
    std::function<void(const std::string&)> write;
    ServerOptions options;
    std::mutex write_mutex;
    rpc::Framer framer{{4096, message_limit}};
    // Only the receiving thread changes these.
    Lifecycle lifecycle = Lifecycle::Uninitialized;
    bool shutdown = false;
    PositionEncoding encoding = PositionEncoding::Utf16;
    std::filesystem::path root;
    bool watch_files = false;

    std::mutex mutex;
    std::condition_variable wake, idle;
    Settings settings;                                  // (guarded)
    std::map<std::string, Document> documents;          // (guarded) By URI.
    std::map<UnitKey, Unit> units;                      // (guarded)
    std::deque<Request> requests;                       // (guarded)
    std::set<std::string> cancelled;                    // (guarded) Dumped ids of queued requests.
    std::optional<UnitKey> building;                    // (guarded)
    bool busy = false, flush = false, stopping = false; // (guarded)
    std::atomic<bool> cancel_build{false};
    pthread_t worker{};

    void send(const json::Value& message);
    void log(std::string_view line);
    std::vector<std::filesystem::path> roots_locked() const;
    // Receiving thread.
    void dispatch(const json::Value& message);
    void notify(const std::string& method, const json::Value& params);
    void open_document(const json::Value& params);
    void change_document(const json::Value& params);
    void close_document(const json::Value& params);
    void invalidate_locked(const std::string& name, const std::optional<UnitKey>& own);
    void files_changed(const json::Value& params);
    bool has_documents_locked(const UnitKey& unit) const;
    // Analysis thread.
    struct Job {
        std::optional<Request> request;
        UnitKey unit;
    };
    std::optional<Job> pick_locked(bool ignore_delay);
    std::optional<Clock::time_point> due_locked() const;
    bool pending_locked() const;
    void run_worker();
    bool step(bool ignore_delay);
    void run(const Job& job);
    void answer(const Request& request);
    std::shared_ptr<Analysis> ensure(const UnitKey& unit);
    std::shared_ptr<Analysis> build(const UnitKey& unit);
    void publish(const Analysis& analysis);
    Target target(const json::Value& params);
};
}
#endif
