#include "yugo/debug.h"
#include <charconv>
#include <future>
#include <unordered_map>
#include <unordered_set>

namespace yugo::debug {
namespace {
struct Position {
    mir::FunctionId function;
    uint32_t statement = 0, line = 0;
    size_t depth = 0;
    bool operator==(const Position&) const = default;
};
struct Site {
    uint32_t statement = 0, line = 0, breakpoint = 0;
};
bool visible(const mir::Local& local) {
    switch (local.origin) {
    case mir::LocalOrigin::Source:
    case mir::LocalOrigin::Parameter:
    case mir::LocalOrigin::Capture:
        return !local.name.empty();
    case mir::LocalOrigin::Synthesized:
        return !local.name.empty() && local.name.front() != '$';
    case mir::LocalOrigin::Temporary:
        return false;
    }
    return false;
}
std::optional<int64_t> integer_literal(std::string_view text) {
    int64_t value = 0;
    auto parsed = std::from_chars(text.data(), text.data() + text.size(), value);
    if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size()) {
        return {};
    }
    return value;
}
}
FileId find_source(const Sources& sources, std::string_view file) {
    if (auto id = sources.find(file)) {
        return id;
    }
    std::error_code ec;
    auto wanted = std::filesystem::weakly_canonical(std::string(file), ec);
    FileId suffix;
    unsigned matches = 0;
    for (uint32_t i = 1; i <= sources.size(); ++i) {
        const auto& name = sources.file(FileId{i}).name;
        std::error_code other;
        if (!ec && std::filesystem::weakly_canonical(name, other) == wanted && !other) {
            return FileId{i};
        }
        if (name.size() > file.size() && name.ends_with(file) &&
            name[name.size() - file.size() - 1] == '/') {
            suffix = FileId{i};
            ++matches;
        }
    }
    return matches == 1 ? suffix : FileId{};
}

// Runs on interpreter threads. Configuration changes only while stopped (under the
// session mutex), so the step hot path reads it without locking.
struct Session::Controller final : mir::ExecutionObserver {
    enum class Mode { Run, StepIn, StepOver, StepOut, Goto, Record };
    Session& session;
    const mir::Module& module;
    const Sources& sources;
    Mode mode = Mode::Run;
    uint32_t step_thread = 0;
    size_t step_depth = 0;
    Position step_origin;
    uint64_t goto_time = 0;
    StopReason goto_reason = StopReason::Goto;
    bool stop_on_entry = false, stop_on_trap = true, entered = false;
    std::atomic<bool> pause{false}, terminating{false};
    bool record_stops = false;
    uint32_t record_thread = 0;
    uint64_t record_until = 0;
    std::vector<uint64_t> recorded;
    bool quiet = false;
    uint64_t replay_output = 0;
    uint64_t produced = 0;
    std::unordered_map<uint32_t, std::vector<Site>> sites;
    std::unordered_set<uint32_t> function_stops;
    std::vector<Breakpoint> breakpoints;
    std::vector<Watch> watches;
    std::vector<Position> last;
    std::unordered_map<uint64_t, uint32_t> lines;
    // Stop state, guarded by the session mutex.
    bool stopped = false, resume = false;
    StopInfo stop_info;
    std::deque<std::function<void(mir::Execution&)>> tasks;

    Controller(Session& owner, const mir::Module& program, const Sources& files)
        : session(owner), module(program), sources(files) {}
    uint32_t line(SourceSpan span) {
        if (!span.file) {
            return 0;
        }
        auto key = uint64_t(span.file.value) << 32 | span.begin;
        if (auto found = lines.find(key); found != lines.end()) {
            return found->second;
        }
        auto result = sources.position(span).line;
        lines.emplace(key, result);
        return result;
    }
    bool armed() const {
        return mode != Mode::Run || !sites.empty() || !function_stops.empty() || !watches.empty() ||
               (stop_on_entry && !entered) || pause.load() || terminating.load();
    }
    void step(mir::Execution& execution) override {
        if (!armed()) {
            return;
        }
        if (terminating.load()) {
            execution.abort("terminated by the debugger");
        }
        auto thread = execution.thread();
        // A return point shares its time with the next step, which is where a time leads.
        if (mode == Mode::Goto && execution.time() >= goto_time &&
            !execution.frame(thread, 0).returned) {
            quiet = false;
            mode = Mode::Run;
            halt(execution, goto_reason, thread, {}, {});
            return;
        }
        if (pause.exchange(false)) {
            halt(execution, StopReason::Pause, thread, {}, {});
            return;
        }
        auto frame = execution.frame(thread, 0);
        const auto& function = module.functions[frame.function.value];
        if (!frame.statement || !frame.span.file || function.artificial) {
            return;
        }
        Position here{frame.function, frame.statement, 0, execution.frame_count(thread)};
        if (thread >= last.size()) {
            last.resize(thread + 1);
        }
        auto& previous = last[thread];
        bool statement_changed = previous.function != here.function ||
                                 previous.statement != here.statement ||
                                 previous.depth != here.depth;
        if (!statement_changed && mode != Mode::StepIn && mode != Mode::StepOver) {
            return;
        }
        here.line = line(frame.span);
        if (here == previous) {
            return;
        }
        bool deeper = here.depth > previous.depth || !previous.function;
        // Returning into a statement that is already executing is not a new arrival.
        bool returned = here.depth < previous.depth;
        previous = here;
        if (mode == Mode::Record) {
            if (execution.time() >= record_until) {
                execution.abort("recording complete");
            }
            if (!record_stops && thread == record_thread && !frame.returned) {
                recorded.push_back(execution.time());
            }
        }
        if (quiet && mode != Mode::Record) {
            return;
        }
        if (stop_on_entry && !entered) {
            entered = true;
            halt(execution, StopReason::Entry, thread, {}, {});
            return;
        }
        entered = true;
        if (thread == step_thread) {
            bool stop =
                (mode == Mode::StepIn && here != step_origin) ||
                (mode == Mode::StepOver &&
                 (here.depth < step_depth || (here.depth == step_depth && here != step_origin))) ||
                (mode == Mode::StepOut && here.depth < step_depth);
            if (stop) {
                mode = Mode::Run;
                halt(execution, StopReason::Step, thread, {}, {});
                return;
            }
        }
        if (deeper && function_stops.contains(here.function.value)) {
            stop_or_record(execution, StopReason::FunctionBreakpoint, thread, {}, {});
            return;
        }
        if (auto found = sites.find(here.function.value); found != sites.end() && !returned) {
            std::vector<uint32_t> hit;
            for (const auto& site : found->second) {
                if (site.statement == here.statement && site.line == here.line &&
                    triggers(execution, site.breakpoint)) {
                    hit.push_back(site.breakpoint);
                }
            }
            if (!hit.empty()) {
                stop_or_record(execution, StopReason::Breakpoint, thread, hit, {});
                return;
            }
        }
        for (auto& watch : watches) {
            auto count = execution.frame_count(watch.thread);
            if (watch.thread != thread || count < watch.depth + 1) {
                continue;
            }
            auto index = count - 1 - watch.depth;
            if (execution.frame(thread, index).function != watch.function) {
                continue;
            }
            std::string error;
            auto value = evaluate(execution, thread, index, watch.path, error);
            auto text = value ? summarize(module, *value, session.limits) : "<" + error + ">";
            if (watch.value && *watch.value != text) {
                auto message = watch.expression + " changed from " + *watch.value + " to " + text;
                watch.value = text;
                stop_or_record(execution, StopReason::Watch, thread, {}, message);
                return;
            }
            watch.value = text;
        }
    }
    void stop_or_record(mir::Execution& execution, StopReason reason, uint32_t thread,
                        std::vector<uint32_t> hit, std::string text) {
        if (mode == Mode::Record) {
            if (record_stops) {
                recorded.push_back(execution.time());
            }
            return;
        }
        halt(execution, reason, thread, std::move(hit), std::move(text));
    }
    bool triggers(mir::Execution& execution, uint32_t id) {
        auto& breakpoint = breakpoints.at(id - 1);
        const auto& source = breakpoint.source;
        auto thread = execution.thread();
        if (!source.condition.empty()) {
            std::string error;
            auto condition = parse_condition(source.condition, error);
            if (!condition || !holds(execution, thread, *condition)) {
                return false;
            }
        }
        ++breakpoint.hits;
        if (!source.hit_condition.empty()) {
            std::string_view spec = source.hit_condition;
            std::string op = "==";
            for (std::string_view candidate : {">=", "==", ">", "%"}) {
                if (spec.starts_with(candidate)) {
                    op = candidate;
                    spec.remove_prefix(candidate.size());
                    break;
                }
            }
            while (!spec.empty() && spec.front() == ' ') {
                spec.remove_prefix(1);
            }
            auto count = integer_literal(spec).value_or(0);
            auto hits = static_cast<int64_t>(breakpoint.hits);
            bool due = op == ">="  ? hits >= count
                       : op == ">" ? hits > count
                       : op == "%" ? count > 0 && hits % count == 0
                                   : hits == count;
            if (!due) {
                return false;
            }
        }
        if (!source.log_message.empty()) {
            if (mode != Mode::Record && !quiet && session.events_.log) {
                session.events_.log(interpolate(execution, thread, source.log_message) + "\n");
            }
            return false;
        }
        return true;
    }
    std::string interpolate(mir::Execution& execution, uint32_t thread, std::string_view text) {
        std::string out;
        for (size_t i = 0; i < text.size(); ++i) {
            if (text[i] != '{') {
                out += text[i];
                continue;
            }
            auto close = text.find('}', i);
            if (close == std::string_view::npos) {
                out += text.substr(i);
                break;
            }
            std::string error;
            auto path = parse_path(text.substr(i + 1, close - i - 1), error);
            auto value = path ? evaluate(execution, thread, 0, *path, error) : nullptr;
            out += value ? summarize(module, *value, session.limits) : "<" + error + ">";
            i = close;
        }
        return out;
    }
    bool holds(mir::Execution& execution, uint32_t thread, const Condition& condition) {
        std::string error;
        auto value = evaluate(execution, thread, 0, condition.path, error);
        if (!value || !value->problem().empty()) {
            return false;
        }
        const auto& types = module.types;
        auto type = value->type();
        if (condition.op.empty()) {
            auto bits = value->bits();
            bool truth = bits && *bits != 0;
            return condition.negated ? !truth : truth;
        }
        int compared = 0;
        const auto& literal = condition.literal;
        if (types[type].kind == mir::TypeKind::String) {
            if (literal.size() < 2 || literal.front() != '"' || literal.back() != '"') {
                return false;
            }
            uint64_t size = 0;
            auto text = value->text(session.limits.text, size).value_or("");
            auto expected = literal.substr(1, literal.size() - 2);
            compared = text < expected ? -1 : text > expected ? 1 : 0;
        } else if (auto bits = value->bits()) {
            int64_t expected = 0;
            if (literal == "true" || literal == "false") {
                expected = literal == "true";
            } else if (literal.size() >= 3 && literal.front() == '\'' && literal.back() == '\'') {
                auto scalar =
                    decode_utf8_scalar(std::string_view(literal).substr(1, literal.size() - 2));
                if (!scalar) {
                    return false;
                }
                expected = *scalar;
            } else if (auto parsed = integer_literal(literal)) {
                expected = *parsed;
            } else {
                return false;
            }
            bool is_signed =
                types[type].kind == mir::TypeKind::Integer && types.numeric(type).is_signed;
            if (is_signed) {
                auto shift = 64 - types.numeric(type).bits;
                auto actual = static_cast<int64_t>(*bits << shift) >> shift;
                compared = actual < expected ? -1 : actual > expected ? 1 : 0;
            } else {
                auto want = static_cast<uint64_t>(expected);
                compared = *bits < want ? -1 : *bits > want ? 1 : 0;
            }
        } else if (auto number = value->number()) {
            double expected = 0;
            auto parsed =
                std::from_chars(literal.data(), literal.data() + literal.size(), expected);
            if (parsed.ec != std::errc{}) {
                return false;
            }
            compared = *number < expected ? -1 : *number > expected ? 1 : 0;
        } else {
            return false;
        }
        const auto& op = condition.op;
        return op == "=="   ? compared == 0
               : op == "!=" ? compared != 0
               : op == "<"  ? compared < 0
               : op == "<=" ? compared <= 0
               : op == ">"  ? compared > 0
                            : compared >= 0;
    }
    std::unique_ptr<ValueSource> evaluate(mir::Execution& execution, uint32_t thread, size_t index,
                                          const Path& path, std::string& error) {
        auto root = lookup(execution, thread, index, path.root);
        if (!root) {
            error = "no variable named '" + path.root + "' is visible here";
            return {};
        }
        return resolve(module, std::move(root), path.steps, error);
    }
    std::unique_ptr<ValueSource> lookup(mir::Execution& execution, uint32_t thread, size_t index,
                                        const std::string& name) {
        if (index < execution.frame_count(thread)) {
            auto frame = execution.frame(thread, index);
            const auto& function = module.functions[frame.function.value];
            mir::LocalId best;
            size_t best_depth = 0;
            for (uint32_t i = 1; i < function.locals.size(); ++i) {
                const auto& local = function.locals[i];
                if (local.name != name || !visible(local)) {
                    continue;
                }
                auto depth = scope_depth(function, frame.scope, local.scope);
                if (depth && (!best || *depth > best_depth ||
                              (*depth == best_depth && execution.live(thread, index, {i})))) {
                    best = mir::LocalId{i};
                    best_depth = *depth;
                }
            }
            if (best) {
                return execution.local(thread, index, best);
            }
        }
        for (uint32_t g = 1; g < module.globals.size(); ++g) {
            const auto& global = module.globals[g];
            auto dot = global.name.rfind('.');
            if (global.name == name ||
                (dot != std::string::npos && global.name.substr(dot + 1) == name)) {
                return execution.global(mir::GlobalId{g});
            }
        }
        return {};
    }
    static std::optional<size_t> scope_depth(const mir::Function& function, mir::ScopeId current,
                                             mir::ScopeId scope) {
        if (!scope) {
            return 1;
        }
        std::vector<mir::ScopeId> chain;
        for (auto at = current.value ? current : mir::ScopeId{1}; at;
             at = function.scopes[at.value].parent) {
            chain.push_back(at);
            if (chain.size() > function.scopes.size()) {
                break;
            }
        }
        for (size_t i = 0; i < chain.size(); ++i) {
            if (chain[i] == scope) {
                return chain.size() - i;
            }
        }
        return {};
    }
    void halt(mir::Execution& execution, StopReason reason, uint32_t thread,
              std::vector<uint32_t> hit, std::string text) {
        if (quiet) {
            return;
        }
        StopInfo info;
        {
            std::unique_lock lock(session.mutex_);
            info.reason = reason;
            info.thread = thread;
            info.breakpoints = std::move(hit);
            info.text = std::move(text);
            info.time = execution.time();
            info.epoch = ++session.epoch_;
            size_t reported = 0;
            if (reason == StopReason::DebugBreak && execution.frame_count(thread) > 1 &&
                module.functions[execution.frame(thread, 0).function.value].name ==
                    "debug.breakpoint") {
                reported = 1;
            }
            info.frame = session.describe_frame(execution, info, thread, reported);
            stop_info = info;
            stopped = true;
            resume = false;
            session.state_ = SessionState::Stopped;
            session.changed_.notify_all();
        }
        if (session.events_.stopped) {
            session.events_.stopped(info);
        }
        std::unique_lock lock(session.mutex_);
        while (true) {
            session.changed_.wait(lock, [&] { return resume || !tasks.empty(); });
            if (!tasks.empty()) {
                auto task = std::move(tasks.front());
                tasks.pop_front();
                lock.unlock();
                task(execution);
                lock.lock();
                continue;
            }
            break;
        }
        stopped = false;
        resume = false;
        // The previous position restarts from here, so stepping sees fresh boundaries.
        if (thread < last.size()) {
            auto frame = execution.frame(thread, 0);
            last[thread] = {frame.function, frame.statement, line(frame.span),
                            execution.frame_count(thread)};
        }
        session.changed_.notify_all();
        lock.unlock();
        if (terminating.load()) {
            execution.abort("terminated by the debugger");
        }
    }
    void debug_break(mir::Execution& execution) override {
        if (!quiet && mode != Mode::Record) {
            halt(execution, StopReason::DebugBreak, execution.thread(), {}, {});
        }
    }
    void trap(mir::Execution& execution, std::string_view message) override {
        if (stop_on_trap && !quiet && mode != Mode::Record && !terminating.load()) {
            halt(execution, StopReason::Trap, execution.thread(), {}, std::string(message));
        }
    }
    void output(std::string_view text) override {
        auto begin = produced;
        produced += text.size();
        if (quiet || mode == Mode::Record || produced <= replay_output) {
            return;
        }
        if (begin < replay_output) {
            text.remove_prefix(static_cast<size_t>(replay_output - begin));
        }
        replay_output = produced;
        session.delivered_ = produced;
        if (session.events_.output) {
            session.events_.output(text);
        }
    }
};

Session::Session(SessionEvents events) : events_(std::move(events)) {}
Session::~Session() {
    terminate();
}
SessionState Session::state() const {
    std::lock_guard lock(mutex_);
    return state_;
}
std::optional<StopInfo> Session::last_stop() const {
    std::lock_guard lock(mutex_);
    if (state_ != SessionState::Stopped || !controller_) {
        return {};
    }
    return controller_->stop_info;
}
std::optional<ExitInfo> Session::exit_info() const {
    std::lock_guard lock(mutex_);
    return exit_;
}
std::vector<std::filesystem::path>
launch_package_roots(const json::Value& arguments,
                     const std::vector<std::filesystem::path>& server_roots) {
    auto roots = server_roots;
    if (auto list = arguments.find("packageRoots"); list && list->is_array()) {
        for (const auto& item : list->items()) {
            if (item.is_string() && !item.string().empty()) {
                roots.emplace_back(item.string());
            }
        }
    }
    return roots;
}
bool Session::launch(LaunchOptions options) {
    terminate();
    options_ = std::move(options);
    compilation_ = compile(options_.inputs, options_.compile);
    if (!compilation_->ok()) {
        return false;
    }
    system_.reset();
    recording_ = {};
    std::vector<std::string> argv{options_.inputs.empty() ? "program" : options_.inputs[0].name};
    argv.insert(argv.end(), options_.arguments.begin(), options_.arguments.end());
    if (options_.replay) {
        if (options_.replay->module != mir::module_identity(compilation_->module)) {
            compilation_->diagnostics.error(
                "R0007", {}, "the recording was made from a different program or compiler");
            return false;
        }
        recording_ = *options_.replay;
        options_.seed = recording_.seed;
    } else if (options_.system == "host") {
        system_ = mir::native_host(argv);
    } else if (options_.system == "virtual") {
        mir::VirtualSystemOptions system;
        system.arguments = argv;
        system.files = options_.files;
        system.input = options_.input;
        system_ = std::make_unique<mir::VirtualSystem>(std::move(system));
    }
    recording_.module = mir::module_identity(compilation_->module);
    recording_.seed = options_.seed;
    delivered_ = 0;
    start({Mode::Launch, 0, StopReason::Entry, options_.stop_on_entry});
    return true;
}
void Session::start(const Start& request) {
    auto mode = request.mode;
    auto time = request.time;
    auto reason = request.reason;
    auto controller =
        std::make_unique<Controller>(*this, compilation_->module, compilation_->sources);
    controller->stop_on_trap = options_.stop_on_trap;
    controller->stop_on_entry = request.entry;
    controller->record_stops = request.record_stops;
    controller->record_thread = request.record_thread;
    controller->replay_output = delivered_;
    controller->breakpoints = breakpoints_;
    for (auto& breakpoint : controller->breakpoints) {
        breakpoint.hits = 0;
    }
    rebuild_sites(*controller);
    controller->watches = watches_;
    if (mode == Mode::Goto) {
        controller->mode = Controller::Mode::Goto;
        controller->goto_time = time;
        controller->goto_reason = reason;
        controller->quiet = true;
    } else if (mode == Mode::Record) {
        controller->mode = Controller::Mode::Record;
        controller->record_until = time;
        controller->quiet = true;
    }
    {
        std::lock_guard lock(mutex_);
        controller_ = std::move(controller);
        state_ = SessionState::Running;
        exit_.reset();
    }
    runner_ = std::thread([this, record = mode == Mode::Record] { run(record); });
}
void Session::run(bool record) {
    mir::InterpretOptions interpret;
    interpret.steps = options_.steps;
    interpret.observer = controller_.get();
    interpret.seed = options_.seed;
    interpret.history = options_.history;
    std::unique_ptr<mir::SystemHost> host;
    if (system_ || options_.replay) {
        host = mir::resuming_host(recording_, system_.get());
        interpret.system = host.get();
    }
    auto result = mir::interpret(compilation_->module, interpret);
    ExitInfo info;
    info.code = static_cast<int64_t>(result.result);
    info.error = result.error;
    info.trap_span = result.trap_span;
    info.backtrace = result.backtrace;
    info.history = result.history;
    info.steps = result.steps;
    info.leaks = result.live_owners;
    info.leak_count = result.live_owner_count;
    info.failure = result.code;
    info.exited = result.exited;
    bool report = false;
    {
        std::lock_guard lock(mutex_);
        state_ = SessionState::Exited;
        report = !record && !controller_->terminating.load();
        exit_ = info;
        changed_.notify_all();
    }
    if (report && events_.exited) {
        events_.exited(info);
    }
}
void Session::rebuild_sites(Controller& controller) {
    controller.sites.clear();
    controller.function_stops.clear();
    const auto& module = compilation_->module;
    for (const auto& breakpoint : controller.breakpoints) {
        if (!breakpoint.verified || !breakpoint.line || breakpoint.function) {
            continue;
        }
        for (size_t f = 1; f < module.functions.size(); ++f) {
            const auto& function = module.functions[f];
            if (function.artificial) {
                continue;
            }
            std::unordered_set<uint32_t> statements;
            for (size_t b = 1; b < function.blocks.size(); ++b) {
                auto consider = [&](SourceSpan span, uint32_t statement) {
                    if (statement && span.file == breakpoint.file &&
                        controller.line(span) == breakpoint.line &&
                        statements.insert(statement).second) {
                        controller.sites[static_cast<uint32_t>(f)].push_back(
                            {statement, breakpoint.line, breakpoint.id});
                    }
                };
                for (const auto& in : function.blocks[b].instructions) {
                    consider(in.span, in.statement);
                }
                consider(function.blocks[b].terminator.span,
                         function.blocks[b].terminator.statement);
            }
        }
    }
    for (auto id : function_breakpoints_) {
        controller.function_stops.insert(id);
    }
}
std::vector<Breakpoint> Session::set_breakpoints(const std::string& file,
                                                 const std::vector<SourceBreakpoint>& requested) {
    std::vector<Breakpoint> result;
    if (!compilation_) {
        return result;
    }
    const auto& sources = compilation_->sources;
    auto id = find_source(sources, file);
    std::set<uint32_t> lines;
    if (id) {
        for (const auto& function : compilation_->module.functions) {
            if (function.artificial) {
                continue;
            }
            for (size_t b = 1; b < function.blocks.size(); ++b) {
                for (const auto& in : function.blocks[b].instructions) {
                    if (in.statement && in.span.file == id) {
                        lines.insert(sources.position(in.span).line);
                    }
                }
            }
        }
    }
    std::lock_guard lock(mutex_);
    // Breakpoint i lives at index i - 1 forever; replaced ones are deactivated.
    for (auto& existing : breakpoints_) {
        if (existing.id && existing.file == id && id && !existing.function) {
            existing.verified = false;
            existing.line = 0;
        }
    }
    for (const auto& source : requested) {
        Breakpoint breakpoint;
        breakpoint.id = next_breakpoint_++;
        breakpoint.file = id;
        breakpoint.requested_line = source.line;
        breakpoint.source = source;
        if (!id) {
            breakpoint.message = "the file is not part of this program";
        } else if (auto found = lines.lower_bound(source.line); found != lines.end()) {
            breakpoint.line = *found;
            breakpoint.verified = true;
        } else {
            breakpoint.message = "no code at or after this line";
        }
        std::string error;
        if (!source.condition.empty() && !parse_condition(source.condition, error)) {
            breakpoint.verified = false;
            breakpoint.message = "invalid condition: " + error;
        }
        result.push_back(breakpoint);
    }
    for (auto& breakpoint : result) {
        if (breakpoints_.size() < breakpoint.id) {
            breakpoints_.resize(breakpoint.id);
        }
        breakpoints_[breakpoint.id - 1] = breakpoint;
    }
    if (controller_) {
        auto hits = controller_->breakpoints;
        controller_->breakpoints = breakpoints_;
        for (size_t i = 0; i < hits.size() && i < controller_->breakpoints.size(); ++i) {
            controller_->breakpoints[i].hits = hits[i].hits;
        }
        rebuild_sites(*controller_);
    }
    return result;
}
std::vector<Breakpoint> Session::set_function_breakpoints(const std::vector<std::string>& names) {
    std::vector<Breakpoint> result;
    std::lock_guard lock(mutex_);
    function_breakpoints_.clear();
    if (!compilation_) {
        return result;
    }
    const auto& module = compilation_->module;
    for (auto& existing : breakpoints_) {
        if (existing.function) {
            existing.verified = false;
        }
    }
    for (const auto& name : names) {
        Breakpoint breakpoint;
        breakpoint.id = next_breakpoint_++;
        breakpoint.function = true;
        for (uint32_t f = 1; f < module.functions.size(); ++f) {
            const auto& function = module.functions[f];
            auto base = function.name.substr(function.name.rfind('.', function.name.find('<')) + 1);
            if (!function.artificial && !function.blocks.empty() &&
                (function.name == name || base == name)) {
                function_breakpoints_.push_back(f);
                breakpoint.verified = true;
                if (!breakpoint.file) {
                    breakpoint.file = function.span.file;
                    breakpoint.line = compilation_->sources.position(function.span).line;
                }
            }
        }
        if (!breakpoint.verified) {
            breakpoint.message = "no function named '" + name + "'";
        }
        if (breakpoints_.size() < breakpoint.id) {
            breakpoints_.resize(breakpoint.id);
        }
        breakpoints_[breakpoint.id - 1] = breakpoint;
        result.push_back(breakpoint);
    }
    if (controller_) {
        rebuild_sites(*controller_);
    }
    return result;
}
bool Session::set_watches(const std::vector<std::string>& expressions, std::string& error) {
    std::vector<Watch> watches;
    for (const auto& expression : expressions) {
        auto path = parse_path(expression, error);
        if (!path) {
            return false;
        }
        watches.push_back({expression, *path, 0, 0, {}, {}});
    }
    if (state() == SessionState::Stopped) {
        auto thread = last_stop()->thread;
        auto bound = inspect<std::vector<Watch>>(
            [&](mir::Execution& execution) {
                for (auto& watch : watches) {
                    watch.thread = thread;
                    auto count = execution.frame_count(thread);
                    watch.depth = count ? count - 1 : 0;
                    watch.function = execution.frame(thread, 0).function;
                    std::string problem;
                    auto value = controller_->evaluate(execution, thread, 0, watch.path, problem);
                    watch.value = value ? summarize(compilation_->module, *value, limits)
                                        : "<" + problem + ">";
                }
                return watches;
            },
            error);
        if (!bound) {
            return false;
        }
        watches = std::move(*bound);
    }
    std::lock_guard lock(mutex_);
    watches_ = watches;
    if (controller_) {
        controller_->watches = watches;
    }
    return true;
}
void Session::set_stop_on_trap(bool enabled) {
    std::lock_guard lock(mutex_);
    options_.stop_on_trap = enabled;
    if (controller_) {
        controller_->stop_on_trap = enabled;
    }
}
template <class Result>
std::optional<Result> Session::inspect(std::function<Result(mir::Execution&)> task,
                                       std::string& error) {
    std::promise<Result> promise;
    auto future = promise.get_future();
    {
        std::lock_guard lock(mutex_);
        if (state_ != SessionState::Stopped || !controller_ || !controller_->stopped) {
            error = "the program is not stopped";
            return {};
        }
        controller_->tasks.push_back([&](mir::Execution& execution) {
            try {
                promise.set_value(task(execution));
            } catch (...) {
                promise.set_exception(std::current_exception());
            }
        });
        changed_.notify_all();
    }
    try {
        return future.get();
    } catch (const std::exception& failure) {
        error = failure.what();
        return {};
    }
}
bool Session::resume_with(std::function<void(Controller&)> configure, std::string& error) {
    std::unique_lock lock(mutex_);
    if (state_ != SessionState::Stopped || !controller_ || !controller_->stopped) {
        error = "the program is not stopped";
        return false;
    }
    configure(*controller_);
    controller_->resume = true;
    state_ = SessionState::Running;
    changed_.notify_all();
    return true;
}
bool Session::resume(std::string& error) {
    return resume_with([](Controller& controller) { controller.mode = Controller::Mode::Run; },
                       error);
}
bool Session::step_with(int kind, uint32_t thread, std::string& error) {
    auto origin = inspect<Position>(
        [&](mir::Execution& execution) {
            if (execution.frame_count(thread) == 0) {
                throw std::runtime_error("thread " + std::to_string(thread) + " has no frames");
            }
            auto frame = execution.frame(thread, 0);
            return Position{frame.function, frame.statement, controller_->line(frame.span),
                            execution.frame_count(thread)};
        },
        error);
    if (!origin) {
        return false;
    }
    return resume_with(
        [&](Controller& controller) {
            controller.mode = kind == 0   ? Controller::Mode::StepIn
                              : kind == 1 ? Controller::Mode::StepOver
                                          : Controller::Mode::StepOut;
            controller.step_thread = thread;
            controller.step_depth = origin->depth;
            controller.step_origin = *origin;
        },
        error);
}
bool Session::step_in(uint32_t thread, std::string& error) {
    return step_with(0, thread, error);
}
bool Session::step_over(uint32_t thread, std::string& error) {
    return step_with(1, thread, error);
}
bool Session::step_out(uint32_t thread, std::string& error) {
    return step_with(2, thread, error);
}
void Session::pause() {
    std::lock_guard lock(mutex_);
    if (controller_ && state_ == SessionState::Running) {
        controller_->pause = true;
    }
}
bool Session::wait(std::chrono::milliseconds timeout) {
    std::unique_lock lock(mutex_);
    return changed_.wait_for(lock, timeout, [&] {
        return state_ == SessionState::Exited ||
               (state_ == SessionState::Stopped && controller_ && controller_->stopped);
    });
}
void Session::terminate() {
    {
        std::lock_guard lock(mutex_);
        if (controller_ && state_ != SessionState::Exited && state_ != SessionState::Idle) {
            controller_->terminating = true;
            controller_->resume = true;
            changed_.notify_all();
        }
    }
    if (runner_.joinable()) {
        runner_.join();
    }
}
// Reverse execution: the interpreter is deterministic (fixed seed, cooperative
// scheduling, virtual time), so re-running to a logical time reproduces the state.
bool Session::restart_to(uint64_t time, StopReason reason, std::string& error) {
    if (!compilation_) {
        error = "no program is loaded";
        return false;
    }
    terminate();
    if (time == 0) {
        start({Mode::Launch, 0, StopReason::Entry, true});
    } else {
        start({Mode::Goto, time, reason});
    }
    if (!wait()) {
        error = "re-execution did not reach the requested time";
        return false;
    }
    if (state() != SessionState::Stopped) {
        error = "the program ended before the requested time";
        return false;
    }
    return true;
}
std::vector<uint64_t> Session::record(uint64_t until, bool stops, uint32_t thread) {
    terminate();
    start({Mode::Record, until, StopReason::Goto, false, stops, thread});
    if (runner_.joinable()) {
        runner_.join();
    }
    return controller_->recorded;
}
bool Session::step_back(uint32_t thread, std::string& error) {
    auto stop = last_stop();
    if (!stop) {
        error = "the program is not stopped";
        return false;
    }
    auto times = record(stop->time, false, thread);
    uint64_t target = 0;
    for (auto time : times) {
        if (time < stop->time) {
            target = time;
        }
    }
    return restart_to(target, target ? StopReason::Step : StopReason::Entry, error);
}
bool Session::reverse_continue(std::string& error) {
    auto stop = last_stop();
    if (!stop) {
        error = "the program is not stopped";
        return false;
    }
    auto times = record(stop->time, true, stop->thread);
    uint64_t target = 0;
    for (auto time : times) {
        if (time < stop->time) {
            target = time;
        }
    }
    return restart_to(target, target ? StopReason::Breakpoint : StopReason::Entry, error);
}
bool Session::go_to_time(uint64_t time, std::string& error) {
    return restart_to(time, StopReason::Goto, error);
}
uint64_t Session::frame_id(const StopInfo& stop, uint32_t thread, size_t index) {
    return (stop.epoch << 24) | (uint64_t(thread & 0x3ff) << 14) | (index & 0x3fff);
}
std::optional<std::tuple<uint32_t, size_t>> Session::decode_frame(uint64_t id, std::string& error) {
    auto stop = last_stop();
    if (!stop) {
        error = "the program is not stopped";
        return {};
    }
    if ((id >> 24) != stop->epoch) {
        error = "frame " + std::to_string(id) + " belongs to an earlier stop";
        return {};
    }
    return std::tuple<uint32_t, size_t>{static_cast<uint32_t>((id >> 14) & 0x3ff),
                                        static_cast<size_t>(id & 0x3fff)};
}
std::optional<std::vector<ThreadInfo>> Session::threads(std::string& error) {
    return inspect<std::vector<ThreadInfo>>(
        [&](mir::Execution& execution) {
            std::vector<ThreadInfo> result;
            for (auto thread : execution.threads()) {
                result.push_back({thread, thread ? "thread " + std::to_string(thread) : "main",
                                  execution.frame_count(thread)});
            }
            return result;
        },
        error);
}
FrameInfo Session::describe_frame(mir::Execution& execution, const StopInfo& stop, uint32_t thread,
                                  size_t index) {
    FrameInfo frame;
    if (index >= execution.frame_count(thread)) {
        return frame;
    }
    auto view = execution.frame(thread, index);
    const auto& module = compilation_->module;
    const auto& sources = compilation_->sources;
    frame.id = frame_id(stop, thread, index);
    frame.thread = thread;
    frame.index = static_cast<uint32_t>(index);
    frame.function = view.function;
    frame.name = module.functions[view.function.value].name;
    frame.span = view.span;
    frame.coroutine = view.coroutine;
    if (view.span.file) {
        auto position = sources.position(view.span);
        frame.line = position.line;
        frame.column = position.column;
        frame.file = sources.file(view.span.file).name;
    }
    return frame;
}
FrameInfo Session::describe(const mir::TraceFrame& trace) const {
    FrameInfo frame;
    const auto& module = compilation_->module;
    const auto& sources = compilation_->sources;
    frame.function = trace.function;
    if (trace.function && trace.function.value < module.functions.size()) {
        frame.name = module.functions[trace.function.value].name;
    }
    frame.span = trace.span;
    if (trace.span.file) {
        auto position = sources.position(trace.span);
        frame.line = position.line;
        frame.column = position.column;
        frame.file = sources.file(trace.span.file).name;
    }
    return frame;
}
std::optional<std::vector<FrameInfo>> Session::history(uint32_t thread, std::string& error) {
    return inspect<std::vector<FrameInfo>>(
        [&](mir::Execution& execution) {
            std::vector<FrameInfo> result;
            for (const auto& entry : execution.history(thread)) {
                result.push_back(describe(entry));
                result.back().thread = thread;
            }
            return result;
        },
        error);
}
std::optional<std::vector<FrameInfo>> Session::stack(uint32_t thread, size_t start, size_t count,
                                                     std::string& error) {
    auto stop = last_stop();
    if (!stop) {
        error = "the program is not stopped";
        return {};
    }
    return inspect<std::vector<FrameInfo>>(
        [&](mir::Execution& execution) {
            std::vector<FrameInfo> result;
            auto total = execution.frame_count(thread);
            for (size_t i = start; i < total && result.size() < count && i < 0x3fff; ++i) {
                result.push_back(describe_frame(execution, *stop, thread, i));
            }
            return result;
        },
        error);
}
std::optional<std::vector<RenderedValue>> Session::locals(uint64_t id, unsigned depth,
                                                          std::string& error) {
    auto frame = decode_frame(id, error);
    if (!frame) {
        return {};
    }
    auto [thread, index] = *frame;
    return inspect<std::vector<RenderedValue>>(
        [&, thread = thread, index = index](mir::Execution& execution) {
            std::vector<RenderedValue> result;
            if (index >= execution.frame_count(thread)) {
                throw std::runtime_error("no such frame");
            }
            auto view = execution.frame(thread, index);
            const auto& module = compilation_->module;
            const auto& function = module.functions[view.function.value];
            std::unordered_map<std::string, size_t> shown;
            for (uint32_t i = 1; i < function.locals.size(); ++i) {
                const auto& local = function.locals[i];
                if (!visible(local) ||
                    !Controller::scope_depth(function, view.scope, local.scope)) {
                    continue;
                }
                bool live = execution.live(thread, index, {i});
                if (!live && local.span.file == view.span.file &&
                    local.span.begin > view.span.begin) {
                    continue;
                }
                auto source = execution.local(thread, index, {i});
                if (!source) {
                    continue;
                }
                auto rendered = render(module, *source, local.name, local.name, depth, limits);
                if (!live) {
                    if (auto ended = execution.ended(thread, index, {i})) {
                        const auto& sources = compilation_->sources;
                        auto position = sources.position(ended->span);
                        rendered.problem = (ended->dropped ? "dropped at " : "moved at ") +
                                           sources.file(ended->span.file).name + ":" +
                                           std::to_string(position.line) + ":" +
                                           std::to_string(position.column);
                        rendered.value = "<" + rendered.problem + ">";
                    }
                }
                if (auto found = shown.find(local.name); found != shown.end()) {
                    result[found->second] = std::move(rendered);
                } else {
                    shown[local.name] = result.size();
                    result.push_back(std::move(rendered));
                }
            }
            return result;
        },
        error);
}
std::optional<std::vector<RenderedValue>> Session::globals(unsigned depth, std::string& error) {
    return inspect<std::vector<RenderedValue>>(
        [&](mir::Execution& execution) {
            std::vector<RenderedValue> result;
            const auto& module = compilation_->module;
            for (uint32_t g = 1; g < module.globals.size(); ++g) {
                if (auto source = execution.global(mir::GlobalId{g})) {
                    result.push_back(render(module, *source, module.globals[g].name,
                                            module.globals[g].name, depth, limits));
                }
            }
            return result;
        },
        error);
}
std::optional<RenderedValue> Session::evaluate(uint64_t id, std::string_view expression,
                                               unsigned depth, std::string& error) {
    auto frame = decode_frame(id, error);
    if (!frame) {
        return {};
    }
    auto path = parse_path(expression, error);
    if (!path) {
        return {};
    }
    auto [thread, index] = *frame;
    auto result = inspect<std::optional<RenderedValue>>(
        [&, thread = thread,
         index = index](mir::Execution& execution) -> std::optional<RenderedValue> {
            std::string problem;
            auto value = controller_->evaluate(execution, thread, index, *path, problem);
            if (!value) {
                throw std::runtime_error(problem);
            }
            return render(compilation_->module, *value, std::string(expression), path_text(*path),
                          depth, limits);
        },
        error);
    return result ? *result : std::nullopt;
}
}
