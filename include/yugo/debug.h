#ifndef YUGO_DEBUG_H
#define YUGO_DEBUG_H
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/json.h"
#include "yugo/rpc.h"
#include "yugo/value_source.h"
#include <atomic>
#include <condition_variable>
#include <deque>
#include <functional>
#include <mutex>
#include <set>
#include <thread>
#include <tuple>

namespace yugo::debug {
struct RenderLimits {
    unsigned depth = 8;
    size_t children = 256;
    size_t text = 64 * 1024;
    size_t summary = 240;
    size_t response = 1 << 20;
};
struct RenderedValue {
    std::string name, type, value, path, kind, problem;
    bool expandable = false, truncated = false;
    std::vector<RenderedValue> children;
};
RenderedValue render(const mir::Module& module, const ValueSource& source, std::string name,
                     std::string path, unsigned depth, const RenderLimits& limits = {});
std::string summarize(const mir::Module& module, const ValueSource& source,
                      const RenderLimits& limits = {});
json::Value to_json(const RenderedValue& value);

// Path expressions: `root ( .field | [index] | .* )*`. Fields and indexes look
// through references, owners and guards automatically; `.*` follows one explicitly.
struct PathStep {
    enum class Kind { Field, Index, Target } kind = Kind::Field;
    std::string field;
    uint64_t index = 0;
};
struct Path {
    std::string root;
    std::vector<PathStep> steps;
};
std::optional<Path> parse_path(std::string_view text, std::string& error);
std::string path_text(const Path& path);
std::unique_ptr<ValueSource> resolve(const mir::Module& module, std::unique_ptr<ValueSource> root,
                                     const std::vector<PathStep>& steps, std::string& error);

// Memory of a stopped native target (a process under a debugger, a core file or
// a test image). Reads are bounded by the caller and never fault.
class TargetMemory {
  public:
    virtual ~TargetMemory() = default;
    // Reads exactly `size` bytes at `address`; false when any byte is unreadable.
    virtual bool read(uint64_t address, void* output, size_t size) = 0;
    virtual std::string symbol(uint64_t address) = 0;
};
// A value of MIR `type` stored at `address` in native layout (mir::LayoutTable and
// the runtime control-block ABI). `module`, `layouts` and `memory` must outlive it.
std::unique_ptr<ValueSource> native_value(const mir::Module& module, mir::LayoutTable& layouts,
                                          TargetMemory& memory, mir::TypeId type, uint64_t address);

std::unique_ptr<ValueSource> unavailable(mir::TypeId type, std::string problem);

// Conditions: `path`, `!path`, or `path <op> literal` with ==, !=, <, <=, >, >= and
// integer, Bool, Char or string literals. Evaluation errors never stop the target.
struct Condition {
    Path path;
    std::string op;
    std::string literal;
    bool negated = false;
};
std::optional<Condition> parse_condition(std::string_view text, std::string& error);

enum class StopReason {
    Entry,
    Breakpoint,
    FunctionBreakpoint,
    Step,
    Pause,
    Trap,
    DebugBreak,
    Watch,
    Goto
};
std::string_view stop_reason_name(StopReason reason);
struct SourceBreakpoint {
    uint32_t line = 0;
    std::string condition = {}, hit_condition = {}, log_message = {};
};
struct Breakpoint {
    uint32_t id = 0;
    bool verified = false;
    std::string message;
    FileId file;
    uint32_t line = 0, requested_line = 0;
    SourceBreakpoint source;
    uint64_t hits = 0;
    bool function = false;
};
struct FrameInfo {
    uint64_t id = 0;
    uint32_t thread = 0, index = 0;
    mir::FunctionId function;
    std::string name;
    SourceSpan span;
    uint32_t line = 0, column = 0;
    std::string file;
    bool coroutine = false;
};
struct StopInfo {
    StopReason reason = StopReason::Entry;
    uint32_t thread = 0;
    std::vector<uint32_t> breakpoints;
    std::string text;
    uint64_t time = 0;
    uint64_t epoch = 0;
    FrameInfo frame;
};
struct ThreadInfo {
    uint32_t id = 0;
    std::string name;
    size_t frames = 0;
};
enum class SessionState { Idle, Running, Stopped, Exited };
struct Watch {
    std::string expression;
    Path path;
    uint32_t thread = 0;
    size_t depth = 0; // Frames counted from the outermost, so calls do not rebind it.
    mir::FunctionId function;
    std::optional<std::string> value;
};
struct LaunchOptions {
    std::vector<SourceInput> inputs;
    CompileOptions compile;
    bool stop_on_entry = false;
    bool stop_on_trap = true;
    uint64_t steps = 100000000;
    uint64_t seed = 67;
    uint32_t history = 256;
    std::string system = "deny";
    std::vector<std::string> arguments; // argv[1...]; argv[0] is the first input.
    std::vector<mir::VirtualFile> files;
    std::string input;
    std::optional<mir::Recording> replay;
};
struct ExitInfo {
    int64_t code = 0;
    std::string error;
    SourceSpan trap_span;
    std::vector<mir::TraceFrame> backtrace, history;
    uint64_t steps = 0;
    std::vector<mir::Interpretation::LiveOwner> leaks;
    uint64_t leak_count = 0;
    std::string failure;
    bool exited = false;
};
// Session events, delivered on the target's threads; callbacks must not call back
// into the session synchronously.
struct SessionEvents {
    std::function<void(const StopInfo&)> stopped;
    std::function<void(std::string_view)> output;
    std::function<void(const ExitInfo&)> exited;
    std::function<void(std::string_view)> log;
};
// A debug session over the MIR interpreter. Public methods may be called from any
// one controller thread. Inspection requests run on the stopped interpreter thread.
class Session {
  public:
    explicit Session(SessionEvents events = {});
    ~Session();
    Session(const Session&) = delete;
    Session& operator=(const Session&) = delete;

    bool launch(LaunchOptions options);
    Compilation* compilation() {
        return compilation_.get();
    }
    const Compilation* compilation() const {
        return compilation_.get();
    }
    // The system calls of the session's runs so far (for `--record`); read while
    // the program is stopped or exited.
    const mir::Recording& recording() const {
        return recording_;
    }
    SessionState state() const;
    std::optional<StopInfo> last_stop() const;
    std::optional<ExitInfo> exit_info() const;

    std::vector<Breakpoint> set_breakpoints(const std::string& file,
                                            const std::vector<SourceBreakpoint>& breakpoints);
    std::vector<Breakpoint> set_function_breakpoints(const std::vector<std::string>& names);
    bool set_watches(const std::vector<std::string>& expressions, std::string& error);
    void set_stop_on_trap(bool enabled);

    bool resume(std::string& error);
    bool step_in(uint32_t thread, std::string& error);
    bool step_over(uint32_t thread, std::string& error);
    bool step_out(uint32_t thread, std::string& error);
    void pause();
    // Reverse execution: deterministic re-execution to the previous statement of the
    // thread, the previous breakpoint/watch stop, or an absolute logical time.
    bool step_back(uint32_t thread, std::string& error);
    bool reverse_continue(std::string& error);
    bool go_to_time(uint64_t time, std::string& error);
    bool wait(std::chrono::milliseconds timeout = std::chrono::milliseconds(60000));
    void terminate();

    std::optional<std::vector<ThreadInfo>> threads(std::string& error);
    std::optional<std::vector<FrameInfo>> stack(uint32_t thread, size_t start, size_t count,
                                                std::string& error);
    std::optional<std::vector<RenderedValue>> locals(uint64_t frame, unsigned depth,
                                                     std::string& error);
    std::optional<std::vector<RenderedValue>> globals(unsigned depth, std::string& error);
    std::optional<RenderedValue> evaluate(uint64_t frame, std::string_view expression,
                                          unsigned depth, std::string& error);
    std::optional<std::vector<FrameInfo>> history(uint32_t thread, std::string& error);
    FrameInfo describe(const mir::TraceFrame& frame) const;
    RenderLimits limits;

  private:
    struct Controller;
    friend struct Controller;
    enum class Mode { Launch, Goto, Record };
    struct Start {
        Mode mode = Mode::Launch;
        uint64_t time = 0;
        StopReason reason = StopReason::Goto;
        bool entry = false;
        bool record_stops = false;
        uint32_t record_thread = 0;
    };
    void start(const Start& request);
    void run(bool record);
    void rebuild_sites(Controller& controller);
    template <class Result>
    std::optional<Result> inspect(std::function<Result(mir::Execution&)> task, std::string& error);
    bool resume_with(std::function<void(Controller&)> configure, std::string& error);
    bool step_with(int kind, uint32_t thread, std::string& error);
    bool restart_to(uint64_t time, StopReason reason, std::string& error);
    std::vector<uint64_t> record(uint64_t until, bool stops, uint32_t thread);
    static uint64_t frame_id(const StopInfo& stop, uint32_t thread, size_t index);
    FrameInfo describe_frame(mir::Execution& execution, const StopInfo& stop, uint32_t thread,
                             size_t index);
    std::optional<std::tuple<uint32_t, size_t>> decode_frame(uint64_t id, std::string& error);

    SessionEvents events_;
    std::unique_ptr<Compilation> compilation_;
    LaunchOptions options_;
    std::unique_ptr<mir::SystemHost> system_;
    mir::Recording recording_;
    std::unique_ptr<Controller> controller_;
    std::thread runner_;
    mutable std::mutex mutex_;
    std::condition_variable changed_;
    SessionState state_ = SessionState::Idle;
    std::optional<ExitInfo> exit_;
    std::vector<Breakpoint> breakpoints_;
    std::vector<uint32_t> function_breakpoints_;
    std::vector<Watch> watches_;
    uint32_t next_breakpoint_ = 1;
    uint64_t delivered_ = 0;
    uint64_t epoch_ = 0;     // Stop counter across runs; frame IDs embed it.
};

std::vector<std::filesystem::path>
launch_package_roots(const json::Value& arguments,
                     const std::vector<std::filesystem::path>& server_roots);
class ProtocolServer {
  public:
    // `package_roots` (--package-root) bound embedded files of every launch, beside a
    // launch's own "packageRoots".
    explicit ProtocolServer(std::function<void(const json::Value&)> emit,
                            std::function<ModuleLoadResult(std::string_view)> load_module = {},
                            std::vector<std::filesystem::path> package_roots = {});
    ~ProtocolServer();
    bool handle(std::string_view line);
    json::Value dispatch(const json::Value& request);
    Session& session() {
        return *session_;
    }

  private:
    void event(std::string name, json::Value body);
    std::function<void(const json::Value&)> emit_;
    std::function<ModuleLoadResult(std::string_view)> load_module_;
    std::vector<std::filesystem::path> package_roots_;
    std::unique_ptr<Session> session_;
    std::mutex emit_mutex_;
    bool connected_ = true;
};
struct TraceOptions {
    std::vector<std::string> functions;
    size_t limit = 10000;
    unsigned depth = 1;
    uint64_t steps = 100000000;
    uint64_t seed = 67;
};
mir::Interpretation trace(const Compilation& compilation, const TraceOptions& options,
                          const std::function<void(const json::Value&)>& event);
enum class TraceFormat { Perfetto, Jsonl, Summary };
bool convert_trace(std::istream& input, TraceFormat format, std::ostream& output,
                   std::string& error);
FileId find_source(const Sources& sources, std::string_view file);
class DapServer {
  public:
    DapServer(std::function<void(const std::string&)> write,
              std::function<ModuleLoadResult(std::string_view)> load_module = {},
              std::vector<std::filesystem::path> package_roots = {});
    ~DapServer();
    bool receive(std::string_view bytes);
    json::Value dispatch(const json::Value& request);

  private:
    void send(json::Value message);
    void event(std::string name, json::Value body);
    uint64_t reference(uint64_t frame, std::string path, bool globals);
    json::Value source(FileId file);
    uint32_t client_column(SourceSpan span, uint32_t column) const;
    std::function<void(const std::string&)> write_;
    std::function<ModuleLoadResult(std::string_view)> load_module_;
    std::vector<std::filesystem::path> package_roots_;
    std::unique_ptr<Session> session_;
    rpc::Framer framer_;
    std::mutex send_mutex_;
    int64_t seq_ = 1;
    bool connected_ = true, stop_on_entry_ = false, lines_from_one_ = true,
         columns_from_one_ = true, utf16_ = true;
    std::atomic<bool> configuring_{false};
    struct Reference {
        uint64_t frame = 0;
        std::string path;
        bool globals = false;
    };
    std::vector<Reference> references_;
    std::mutex references_mutex_;
};
json::Value frame_json(const FrameInfo& frame);
json::Value stop_json(const StopInfo& stop, const Session& session);
json::Value exit_json(const ExitInfo& exit, const Session& session);
bool system_launch_options(const json::Value& arguments, LaunchOptions& options,
                           std::string& error);
std::string leak_text(const ExitInfo& exit, const Session& session);
}
#endif
