#include "yugo/debug.h"

namespace yugo::debug {
namespace {
constexpr int64_t protocol_version = 1;
struct Failure {
    std::string code, message;
    json::Value data = nullptr;
};
json::Value location_json(const Sources& sources, SourceSpan span) {
    if (!span.file) {
        return nullptr;
    }
    auto position = sources.position(span);
    auto result = json::Value::object();
    result.set("file", sources.file(span.file).name);
    result.set("line", position.line);
    result.set("column", position.column);
    return result;
}
std::string state_name(SessionState state) {
    switch (state) {
    case SessionState::Idle:
        return "idle";
    case SessionState::Running:
        return "running";
    case SessionState::Stopped:
        return "stopped";
    case SessionState::Exited:
        return "exited";
    }
    return "idle";
}
json::Value breakpoint_json(const Breakpoint& breakpoint) {
    auto result = json::Value::object();
    result.set("id", breakpoint.id);
    result.set("verified", breakpoint.verified);
    if (breakpoint.line) {
        result.set("line", breakpoint.line);
    }
    if (!breakpoint.message.empty()) {
        result.set("message", breakpoint.message);
    }
    return result;
}
}
json::Value frame_json(const FrameInfo& frame) {
    auto result = json::Value::object();
    result.set("id", frame.id);
    result.set("thread", frame.thread);
    result.set("index", frame.index);
    result.set("function", frame.name);
    if (!frame.file.empty()) {
        result.set("file", frame.file);
        result.set("line", frame.line);
        result.set("column", frame.column);
    }
    if (frame.coroutine) {
        result.set("async", true);
    }
    return result;
}
json::Value stop_json(const StopInfo& stop, const Session&) {
    auto result = json::Value::object();
    result.set("reason", std::string(stop_reason_name(stop.reason)));
    result.set("thread", stop.thread);
    result.set("time", stop.time);
    if (!stop.breakpoints.empty()) {
        auto& ids = result.set("breakpoints", json::Value::array());
        for (auto id : stop.breakpoints) {
            ids.push(id);
        }
    }
    if (!stop.text.empty()) {
        result.set("text", stop.text);
    }
    if (stop.frame.id) {
        result.set("frame", frame_json(stop.frame));
    }
    return result;
}

bool system_launch_options(const json::Value& arguments, LaunchOptions& options,
                           std::string& error) {
    if (auto system = arguments.string_field("system")) {
        if (*system != "deny" && *system != "host" && *system != "virtual") {
            error = "\"system\" must be deny, host or virtual";
            return false;
        }
        options.system = std::string(*system);
    }
    if (const auto* list = arguments.find("args")) {
        for (const auto& item : list->is_array() ? list->items() : std::vector<json::Value>{}) {
            if (!item.is_string()) {
                error = "\"args\" must be an array of strings";
                return false;
            }
            options.arguments.push_back(item.string());
        }
    }
    options.input = std::string(arguments.string_field("input").value_or(""));
    if (const auto* files = arguments.find("files"); files && files->is_array()) {
        for (const auto& file : files->items()) {
            auto path = file.string_field("path");
            if (!path) {
                error = "each of \"files\" needs a \"path\"";
                return false;
            }
            options.files.push_back(
                {std::string(*path), std::string(file.string_field("contents").value_or(""))});
        }
    }
    if (auto replay = arguments.string_field("replay")) {
        auto text = read_file(std::string(*replay), error);
        auto recording = text ? mir::Recording::parse(*text, error) : std::nullopt;
        if (!recording) {
            error = "R0007: cannot replay " + std::string(*replay) + ": " + error;
            return false;
        }
        options.replay = std::move(*recording);
    }
    return true;
}
json::Value exit_json(const ExitInfo& exit, const Session& session) {
    auto body = json::Value::object();
    body.set("exitCode", exit.code);
    body.set("steps", exit.steps);
    auto trace = [&](const std::vector<mir::TraceFrame>& frames) {
        auto list = json::Value::array();
        for (const auto& frame : frames) {
            auto info = session.describe(frame);
            auto item = json::Value::object();
            item.set("function", info.name);
            if (!info.file.empty()) {
                item.set("file", info.file);
                item.set("line", info.line);
                item.set("column", info.column);
            }
            list.push(std::move(item));
        }
        return list;
    };
    if (exit.exited) {
        body.set("exited", true);
    }
    if (!exit.error.empty()) {
        body.set("error", exit.error);
        body.set("code", exit.failure.empty() ? std::string("R0001") : exit.failure);
        if (auto compilation = session.compilation()) {
            body.set("location", location_json(compilation->sources, exit.trap_span));
        }
        body.set("backtrace", trace(exit.backtrace));
        if (!exit.history.empty()) {
            body.set("history", trace(exit.history));
        }
    }
    if (exit.leak_count) {
        auto& leaks = body.set("leaks", json::Value::object());
        leaks.set("code", "R0008");
        leaks.set("count", exit.leak_count);
        auto& samples = leaks.set("owners", json::Value::array());
        for (const auto& owner : exit.leaks) {
            auto item = json::Value::object();
            item.set("type", owner.type);
            item.set("strong", owner.strong);
            item.set("allocated", trace(owner.allocated));
            samples.push(std::move(item));
        }
    }
    return body;
}

std::string leak_text(const ExitInfo& exit, const Session& session) {
    if (!exit.leak_count) {
        return {};
    }
    std::string text = "warning[R0008]: " + std::to_string(exit.leak_count) +
                       (exit.leak_count == 1 ? " owner was" : " owners were") +
                       " never released (a reference cycle or a leaked value)\n";
    for (const auto& owner : exit.leaks) {
        text += "  " + owner.type + " (strong " + std::to_string(owner.strong) + ")";
        for (size_t i = 0; i < owner.allocated.size(); ++i) {
            auto frame = session.describe(owner.allocated[i]);
            text += (i ? "\n      called from " : " allocated in ") + frame.name;
            if (!frame.file.empty()) {
                text += " at " + frame.file + ":" + std::to_string(frame.line) + ":" +
                        std::to_string(frame.column);
            }
        }
        text += "\n";
    }
    if (exit.leak_count > exit.leaks.size()) {
        text += "  ... and " + std::to_string(exit.leak_count - exit.leaks.size()) + " more\n";
    }
    return text;
}

ProtocolServer::ProtocolServer(std::function<void(const json::Value&)> emit,
                               std::function<ModuleLoadResult(std::string_view)> load_module,
                               std::vector<std::filesystem::path> package_roots)
    : emit_(std::move(emit)), load_module_(std::move(load_module)),
      package_roots_(std::move(package_roots)) {
    SessionEvents events;
    events.stopped = [this](const StopInfo& stop) { event("stopped", stop_json(stop, *session_)); };
    events.output = [this](std::string_view text) {
        auto body = json::Value::object();
        body.set("category", "stdout");
        body.set("output", std::string(text));
        event("output", std::move(body));
    };
    events.log = [this](std::string_view text) {
        auto body = json::Value::object();
        body.set("category", "log");
        body.set("output", std::string(text));
        event("output", std::move(body));
    };
    events.exited = [this](const ExitInfo& exit) {
        event("exited", exit_json(exit, *session_));
        event("terminated", json::Value::object());
    };
    session_ = std::make_unique<Session>(std::move(events));
}
ProtocolServer::~ProtocolServer() {
    session_->terminate();
}
void ProtocolServer::event(std::string name, json::Value body) {
    auto message = json::Value::object();
    message.set("type", "event");
    message.set("event", std::move(name));
    message.set("body", std::move(body));
    std::lock_guard lock(emit_mutex_);
    emit_(message);
}
bool ProtocolServer::handle(std::string_view line) {
    if (line.find_first_not_of(" \t\r") == std::string_view::npos) {
        return connected_;
    }
    auto parsed = json::parse(line);
    json::Value response;
    if (!parsed.value) {
        response = json::Value::object();
        response.set("type", "response");
        response.set("id", nullptr);
        response.set("success", false);
        auto error = json::Value::object();
        error.set("code", "D0001");
        error.set("message", "malformed request: " + parsed.error);
        response.set("error", std::move(error));
    } else {
        response = dispatch(*parsed.value);
    }
    {
        std::lock_guard lock(emit_mutex_);
        emit_(response);
    }
    return connected_;
}
json::Value ProtocolServer::dispatch(const json::Value& request) {
    auto response = json::Value::object();
    response.set("type", "response");
    auto id = request.find("id");
    response.set("id", id ? *id : json::Value(nullptr));
    auto command = request.string_field("command");
    if (command) {
        response.set("command", std::string(*command));
    }
    static const json::Value empty = json::Value::object();
    const auto* found = request.find("arguments");
    const json::Value& arguments = found && found->is_object() ? *found : empty;
    auto fail = [&](Failure failure) {
        response.set("success", false);
        auto error = json::Value::object();
        error.set("code", failure.code);
        error.set("message", failure.message);
        if (!failure.data.is_null()) {
            error.set("data", std::move(failure.data));
        }
        response.set("error", std::move(error));
        return response;
    };
    auto succeed = [&](json::Value body) {
        response.set("success", true);
        response.set("body", std::move(body));
        return response;
    };
    if (!request.is_object() || !command) {
        return fail({"D0001", "a request needs a \"command\" string"});
    }
    auto& session = *session_;
    std::string error;
    auto thread = static_cast<uint32_t>(arguments.integer_field("thread").value_or(0));
    auto depth = static_cast<unsigned>(
        std::clamp<int64_t>(arguments.integer_field("depth").value_or(1), 0, 16));
    auto settled = [&](bool ok) {
        if (!ok) {
            return fail({"D0003", error});
        }
        auto body = json::Value::object();
        if (arguments.bool_field("wait").value_or(false)) {
            session.wait(std::chrono::milliseconds(std::clamp<int64_t>(
                arguments.integer_field("timeoutMs").value_or(60000), 1, 600000)));
        }
        body.set("state", state_name(session.state()));
        if (auto stop = session.last_stop()) {
            body.set("stop", stop_json(*stop, session));
        }
        if (auto exit = session.exit_info(); exit && session.state() == SessionState::Exited) {
            body.set("exitCode", exit->code);
            if (!exit->error.empty()) {
                body.set("error", exit->error);
            }
        }
        return succeed(std::move(body));
    };
    if (*command == "initialize") {
        auto requested = arguments.integer_field("protocolVersion").value_or(protocol_version);
        if (requested != protocol_version) {
            return fail({"D0002", "unsupported protocol version " + std::to_string(requested)});
        }
        auto body = json::Value::object();
        body.set("protocolVersion", protocol_version);
        body.set("schemaVersion", 1);
        auto& capabilities = body.set("capabilities", json::Value::object());
        for (auto name : {"conditionalBreakpoints", "hitConditionalBreakpoints", "logPoints",
                          "functionBreakpoints", "watches", "stepBack", "reverseContinue", "goto",
                          "ownershipValues", "history", "systemHosts", "recordReplay"}) {
            capabilities.set(name, true);
        }
        auto& targets = body.set("targets", json::Value::array());
        targets.push("interpreter");
        return succeed(std::move(body));
    }
    if (*command == "launch") {
        if (auto target = arguments.string_field("target"); target && *target != "interpreter") {
            return fail({"D0006", "this server drives the interpreter; debug native programs "
                                  "with `yugodbg run --native`, `snapshot --native` or lldb-dap"});
        }
        LaunchOptions options;
        if (auto program = arguments.string_field("program")) {
            std::string reason;
            auto text = read_file(std::string(*program), reason);
            if (!text) {
                return fail({"D0007", "cannot read the program: " + reason});
            }
            std::error_code ec;
            auto canonical = std::filesystem::weakly_canonical(std::string(*program), ec);
            options.inputs.push_back({ec ? std::string(*program) : canonical.string(), *text});
        } else if (auto sources = arguments.find("sources"); sources && sources->is_array()) {
            for (const auto& source : sources->items()) {
                options.inputs.push_back(
                    {std::string(source.string_field("name").value_or("main.yugo")),
                     std::string(source.string_field("text").value_or(""))});
            }
        } else {
            return fail({"D0001", "launch needs \"program\" or \"sources\""});
        }
        options.compile.require_main = true;
        options.compile.load_module = load_module_;
        options.compile.load_resource =
            filesystem_resources({}, launch_package_roots(arguments, package_roots_));
        if (arguments.string_field("profile") == "release") {
            options.compile.profile = Profile::Release;
        }
        options.compile.borrow_check = arguments.bool_field("borrowCheck").value_or(true);
        options.stop_on_entry = arguments.bool_field("stopOnEntry").value_or(false);
        options.stop_on_trap = arguments.bool_field("stopOnTrap").value_or(true);
        options.steps = static_cast<uint64_t>(std::clamp<int64_t>(
            arguments.integer_field("steps").value_or(100000000), 1, int64_t{1} << 40));
        options.seed = static_cast<uint64_t>(arguments.integer_field("seed").value_or(67));
        if (std::string problem; !system_launch_options(arguments, options, problem)) {
            return fail({"D0001", problem});
        }
        if (!session.launch(std::move(options))) {
            auto compilation = session.compilation();
            auto diagnostics =
                compilation
                    ? json::parse(compilation->diagnostics.render_json(compilation->sources))
                    : json::ParseResult{};
            return fail({"D0007", "the program did not compile",
                         diagnostics.value ? std::move(*diagnostics.value) : json::Value(nullptr)});
        }
        return settled(true);
    }
    if (*command == "disconnect" || *command == "terminate") {
        session.terminate();
        connected_ = *command != "disconnect";
        return succeed(json::Value::object());
    }
    if (!session.compilation() || !session.compilation()->ok()) {
        return fail({"D0003", "no program is launched"});
    }
    if (*command == "state" || *command == "wait") {
        return settled(true);
    }
    if (*command == "setBreakpoints") {
        auto file = arguments.string_field("file");
        if (!file) {
            return fail({"D0001", "setBreakpoints needs \"file\""});
        }
        std::vector<SourceBreakpoint> requested;
        if (auto list = arguments.find("breakpoints"); list && list->is_array()) {
            for (const auto& item : list->items()) {
                SourceBreakpoint breakpoint;
                breakpoint.line = static_cast<uint32_t>(item.integer_field("line").value_or(0));
                breakpoint.condition = std::string(item.string_field("condition").value_or(""));
                breakpoint.hit_condition =
                    std::string(item.string_field("hitCondition").value_or(""));
                breakpoint.log_message = std::string(item.string_field("logMessage").value_or(""));
                requested.push_back(std::move(breakpoint));
            }
        }
        auto body = json::Value::object();
        auto& list = body.set("breakpoints", json::Value::array());
        for (const auto& breakpoint : session.set_breakpoints(std::string(*file), requested)) {
            list.push(breakpoint_json(breakpoint));
        }
        return succeed(std::move(body));
    }
    if (*command == "setFunctionBreakpoints") {
        std::vector<std::string> names;
        if (auto list = arguments.find("names"); list && list->is_array()) {
            for (const auto& item : list->items()) {
                if (item.is_string()) {
                    names.push_back(item.string());
                }
            }
        }
        auto body = json::Value::object();
        auto& list = body.set("breakpoints", json::Value::array());
        for (const auto& breakpoint : session.set_function_breakpoints(names)) {
            list.push(breakpoint_json(breakpoint));
        }
        return succeed(std::move(body));
    }
    if (*command == "setWatches") {
        std::vector<std::string> expressions;
        if (auto list = arguments.find("expressions"); list && list->is_array()) {
            for (const auto& item : list->items()) {
                if (item.is_string()) {
                    expressions.push_back(item.string());
                }
            }
        }
        if (!session.set_watches(expressions, error)) {
            return fail({"D0004", error});
        }
        return succeed(json::Value::object());
    }
    if (*command == "continue") {
        return settled(session.resume(error));
    }
    if (*command == "next") {
        return settled(session.step_over(thread, error));
    }
    if (*command == "stepIn") {
        return settled(session.step_in(thread, error));
    }
    if (*command == "stepOut") {
        return settled(session.step_out(thread, error));
    }
    if (*command == "stepBack") {
        return settled(session.step_back(thread, error));
    }
    if (*command == "reverseContinue") {
        return settled(session.reverse_continue(error));
    }
    if (*command == "goto") {
        auto time = arguments.integer_field("time");
        if (!time || *time < 0) {
            return fail({"D0001", "goto needs a nonnegative \"time\""});
        }
        return settled(session.go_to_time(static_cast<uint64_t>(*time), error));
    }
    if (*command == "pause") {
        session.pause();
        return settled(true);
    }
    if (*command == "threads") {
        auto threads = session.threads(error);
        if (!threads) {
            return fail({"D0003", error});
        }
        auto body = json::Value::object();
        auto& list = body.set("threads", json::Value::array());
        for (const auto& info : *threads) {
            auto item = json::Value::object();
            item.set("id", info.id);
            item.set("name", info.name);
            item.set("frames", info.frames);
            list.push(std::move(item));
        }
        return succeed(std::move(body));
    }
    if (*command == "history") {
        auto frames = session.history(thread, error);
        if (!frames) {
            return fail({"D0003", error});
        }
        auto body = json::Value::object();
        auto& list = body.set("statements", json::Value::array());
        for (const auto& frame : *frames) {
            list.push(frame_json(frame));
        }
        return succeed(std::move(body));
    }
    if (*command == "stackTrace") {
        auto start =
            static_cast<size_t>(std::max<int64_t>(0, arguments.integer_field("start").value_or(0)));
        auto count = static_cast<size_t>(
            std::clamp<int64_t>(arguments.integer_field("count").value_or(64), 1, 4096));
        auto frames = session.stack(thread, start, count, error);
        if (!frames) {
            return fail({"D0003", error});
        }
        auto body = json::Value::object();
        auto& list = body.set("frames", json::Value::array());
        for (const auto& frame : *frames) {
            list.push(frame_json(frame));
        }
        return succeed(std::move(body));
    }
    auto frame = arguments.integer_field("frame");
    auto values = [&](const std::optional<std::vector<RenderedValue>>& rendered,
                      std::string_view code) {
        if (!rendered) {
            return fail({std::string(code), error});
        }
        auto body = json::Value::object();
        auto& list = body.set("variables", json::Value::array());
        for (const auto& value : *rendered) {
            list.push(to_json(value));
        }
        if (body.dump().size() > session.limits.response) {
            return fail({"D0005", "the response exceeds its size limit; request less depth"});
        }
        return succeed(std::move(body));
    };
    if (*command == "locals") {
        if (!frame) {
            return fail({"D0001", "locals needs \"frame\""});
        }
        return values(session.locals(static_cast<uint64_t>(*frame), depth, error), "D0004");
    }
    if (*command == "globals") {
        return values(session.globals(depth, error), "D0003");
    }
    if (*command == "evaluate") {
        auto expression = arguments.string_field("expression");
        if (!frame || !expression) {
            return fail({"D0001", "evaluate needs \"frame\" and \"expression\""});
        }
        auto value = session.evaluate(static_cast<uint64_t>(*frame), *expression, depth, error);
        if (!value) {
            return fail({"D0004", error});
        }
        auto body = to_json(*value);
        if (body.dump().size() > session.limits.response) {
            return fail({"D0005", "the response exceeds its size limit; request less depth"});
        }
        return succeed(std::move(body));
    }
    return fail({"D0002", "unknown command '" + std::string(*command) + "'"});
}
}
