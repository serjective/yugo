#include "yugo/debug.h"
#include "yugo/rpc.h"
#include "yugo/support.h"

namespace yugo::debug {
namespace {
std::string dap_reason(StopReason reason) {
    switch (reason) {
    case StopReason::Entry:
        return "entry";
    case StopReason::Breakpoint:
    case StopReason::DebugBreak:
        return "breakpoint";
    case StopReason::FunctionBreakpoint:
        return "function breakpoint";
    case StopReason::Step:
        return "step";
    case StopReason::Pause:
        return "pause";
    case StopReason::Trap:
        return "exception";
    case StopReason::Watch:
        return "data breakpoint";
    case StopReason::Goto:
        return "goto";
    }
    return "pause";
}
}

DapServer::DapServer(std::function<void(const std::string&)> write,
                     std::function<ModuleLoadResult(std::string_view)> load_module,
                     std::vector<std::filesystem::path> package_roots)
    : write_(std::move(write)), load_module_(std::move(load_module)),
      package_roots_(std::move(package_roots)) {
    SessionEvents events;
    events.stopped = [this](const StopInfo& stop) {
        {
            std::lock_guard lock(references_mutex_);
            references_.clear();
        }
        // The configuration stop before configurationDone is not the client's.
        if (configuring_.load()) {
            return;
        }
        auto body = json::Value::object();
        body.set("reason", dap_reason(stop.reason));
        body.set("threadId", stop.thread);
        body.set("allThreadsStopped", true);
        if (!stop.text.empty()) {
            body.set("text", stop.text);
            body.set("description", stop.text);
        }
        if (!stop.breakpoints.empty()) {
            auto& ids = body.set("hitBreakpointIds", json::Value::array());
            for (auto id : stop.breakpoints) {
                ids.push(id);
            }
        }
        event("stopped", std::move(body));
    };
    events.output = [this](std::string_view text) {
        auto body = json::Value::object();
        body.set("category", "stdout");
        body.set("output", std::string(text));
        event("output", std::move(body));
    };
    events.log = [this](std::string_view text) {
        auto body = json::Value::object();
        body.set("category", "console");
        body.set("output", std::string(text));
        event("output", std::move(body));
    };
    events.exited = [this](const ExitInfo& exit) {
        if (!exit.error.empty()) {
            auto body = json::Value::object();
            body.set("category", "stderr");
            body.set("output", "runtime error: " + exit.error + "\n");
            event("output", std::move(body));
        }
        if (auto leaks = leak_text(exit, *session_); !leaks.empty()) {
            auto body = json::Value::object();
            body.set("category", "console");
            body.set("output", std::move(leaks));
            event("output", std::move(body));
        }
        auto body = json::Value::object();
        body.set("exitCode", exit.error.empty() ? exit.code : 101);
        event("exited", std::move(body));
        event("terminated", json::Value::object());
    };
    session_ = std::make_unique<Session>(std::move(events));
}
DapServer::~DapServer() {
    session_->terminate();
}
void DapServer::send(json::Value message) {
    std::lock_guard lock(send_mutex_);
    message.set("seq", seq_++);
    write_(rpc::frame(message.dump()));
}
void DapServer::event(std::string name, json::Value body) {
    auto message = json::Value::object();
    message.set("type", "event");
    message.set("event", std::move(name));
    message.set("body", std::move(body));
    send(std::move(message));
}
bool DapServer::receive(std::string_view bytes) {
    framer_.append(bytes);
    std::string body;
    while (connected_) {
        auto status = framer_.next(body);
        if (status == rpc::FrameStatus::NeedMore) {
            break;
        }
        if (status == rpc::FrameStatus::Malformed) {
            // Framing cannot be resynchronized; this is not a DAP client.
            connected_ = false;
            break;
        }
        auto parsed = json::parse(body);
        if (!parsed.value) {
            auto response = json::Value::object();
            response.set("type", "response");
            response.set("request_seq", 0);
            response.set("success", false);
            response.set("command", "");
            response.set("message", "D0001: malformed message: " + parsed.error);
            send(std::move(response));
            continue;
        }
        auto response = dispatch(*parsed.value);
        auto command = parsed.value->string_field("command").value_or("");
        send(std::move(response));
        if (command == "initialize") {
            event("initialized", json::Value::object());
        }
    }
    return connected_;
}
uint64_t DapServer::reference(uint64_t frame, std::string path, bool globals) {
    std::lock_guard lock(references_mutex_);
    references_.push_back({frame, std::move(path), globals});
    return references_.size();
}
json::Value DapServer::source(FileId file) {
    auto result = json::Value::object();
    auto compilation = session_->compilation();
    if (!compilation || !file) {
        return result;
    }
    const auto& name = compilation->sources.file(file).name;
    std::filesystem::path path(name);
    result.set("name", path.filename().string());
    std::error_code ec;
    if (path.is_absolute() && std::filesystem::exists(path, ec)) {
        result.set("path", name);
    } else {
        result.set("sourceReference", file.value);
    }
    return result;
}
// Yugo columns count Unicode scalars; DAP clients default to UTF-16 code units.
uint32_t DapServer::client_column(SourceSpan span, uint32_t column) const {
    auto compilation = session_->compilation();
    if (!compilation || !span.file || !utf16_) {
        return columns_from_one_ ? column : column - 1;
    }
    auto position =
        compilation->sources.line_character(span.file, span.begin, PositionEncoding::Utf16);
    return position.character + (columns_from_one_ ? 1 : 0);
}
json::Value DapServer::dispatch(const json::Value& request) {
    auto response = json::Value::object();
    response.set("type", "response");
    response.set("request_seq", request.integer_field("seq").value_or(0));
    auto command = std::string(request.string_field("command").value_or(""));
    response.set("command", command);
    static const json::Value empty = json::Value::object();
    const auto* found = request.find("arguments");
    const json::Value& arguments = found && found->is_object() ? *found : empty;
    auto fail = [&](std::string code, std::string message) {
        response.set("success", false);
        response.set("message", code + ": " + message);
        return response;
    };
    auto succeed = [&](json::Value body = json::Value::object()) {
        response.set("success", true);
        response.set("body", std::move(body));
        return response;
    };
    auto& session = *session_;
    std::string error;
    auto thread = static_cast<uint32_t>(arguments.integer_field("threadId").value_or(0));
    if (command == "initialize") {
        lines_from_one_ = arguments.bool_field("linesStartAt1").value_or(true);
        columns_from_one_ = arguments.bool_field("columnsStartAt1").value_or(true);
        auto body = json::Value::object();
        for (auto name : {"supportsConfigurationDoneRequest", "supportsFunctionBreakpoints",
                          "supportsConditionalBreakpoints", "supportsHitConditionalBreakpoints",
                          "supportsLogPoints", "supportsStepBack", "supportsEvaluateForHovers",
                          "supportsTerminateRequest", "supportsExceptionInfoRequest",
                          "supportsLoadedSourcesRequest", "supportsDelayedStackTraceLoading"}) {
            body.set(name, true);
        }
        auto& filters = body.set("exceptionBreakpointFilters", json::Value::array());
        auto& trap = filters.push(json::Value::object());
        trap.set("filter", "trap");
        trap.set("label", "Runtime traps");
        trap.set("default", true);
        return succeed(std::move(body));
    }
    if (command == "launch") {
        auto program = arguments.string_field("program");
        if (!program) {
            return fail("D0001", "launch needs \"program\"");
        }
        std::string reason;
        auto text = read_file(std::string(*program), reason);
        if (!text) {
            return fail("D0007", "cannot read the program: " + reason);
        }
        std::error_code ec;
        auto canonical = std::filesystem::weakly_canonical(std::string(*program), ec);
        LaunchOptions options;
        options.inputs.push_back({ec ? std::string(*program) : canonical.string(), *text});
        options.compile.require_main = true;
        options.compile.load_resource =
            filesystem_resources({}, launch_package_roots(arguments, package_roots_));
        std::vector<std::filesystem::path> roots;
        if (auto list = arguments.find("modulePaths"); list && list->is_array()) {
            for (const auto& item : list->items()) {
                if (item.is_string()) {
                    roots.emplace_back(item.string());
                }
            }
        }
        auto loader = load_module_;
        options.compile.load_module = [loader, roots](std::string_view name) {
            for (const auto& root : roots) {
                auto file = root / (std::string(name) + ".yugo");
                std::error_code missing;
                if (std::filesystem::exists(file, missing)) {
                    ModuleLoadResult result;
                    std::string problem;
                    if (auto source = read_file(file, problem)) {
                        result.files.push_back({file.string(), *source});
                    } else {
                        result.error = problem;
                    }
                    return result;
                }
            }
            return loader ? loader(name) : ModuleLoadResult{{}, "no module loader"};
        };
        if (arguments.string_field("profile") == "release") {
            options.compile.profile = Profile::Release;
        }
        options.seed = static_cast<uint64_t>(arguments.integer_field("seed").value_or(67));
        options.steps = static_cast<uint64_t>(std::clamp<int64_t>(
            arguments.integer_field("steps").value_or(100000000), 1, int64_t{1} << 40));
        stop_on_entry_ = arguments.bool_field("stopOnEntry").value_or(false);
        if (std::string problem; !system_launch_options(arguments, options, problem)) {
            return fail("D0001", problem);
        }
        // Configuration happens at an initial stop; configurationDone continues.
        options.stop_on_entry = true;
        configuring_ = true;
        if (!session.launch(std::move(options))) {
            auto compilation = session.compilation();
            auto body = json::Value::object();
            body.set("category", "stderr");
            body.set("output", compilation
                                   ? compilation->diagnostics.render_text(compilation->sources)
                                   : std::string("compilation failed\n"));
            event("output", std::move(body));
            return fail("D0007", "the program did not compile");
        }
        session.wait();
        return succeed();
    }
    if (command == "disconnect" || command == "terminate") {
        session.terminate();
        if (command == "disconnect") {
            connected_ = false;
        } else {
            event("terminated", json::Value::object());
        }
        return succeed();
    }
    if (command == "source") {
        auto reference_id = arguments.integer_field("sourceReference").value_or(0);
        auto compilation = session.compilation();
        if (!compilation || reference_id <= 0 ||
            static_cast<uint64_t>(reference_id) > compilation->sources.size()) {
            return fail("D0004", "unknown source reference");
        }
        auto body = json::Value::object();
        body.set("content",
                 compilation->sources.file(FileId{static_cast<uint32_t>(reference_id)}).text);
        return succeed(std::move(body));
    }
    if (!session.compilation() || !session.compilation()->ok()) {
        return fail("D0003", "no program is launched");
    }
    if (command == "configurationDone") {
        configuring_ = false;
        if (!stop_on_entry_) {
            session.resume(error);
        } else if (auto stop = session.last_stop()) {
            // The initial stop is reported only when the client asked for it.
            auto body = json::Value::object();
            body.set("reason", "entry");
            body.set("threadId", stop->thread);
            body.set("allThreadsStopped", true);
            event("stopped", std::move(body));
        }
        return succeed();
    }
    if (command == "setBreakpoints") {
        const auto* source = arguments.find("source");
        std::string path;
        if (source && source->is_object()) {
            if (auto value = source->string_field("path")) {
                path = std::string(*value);
            } else if (auto id = source->integer_field("sourceReference")) {
                auto compilation = session.compilation();
                if (*id > 0 && static_cast<uint64_t>(*id) <= compilation->sources.size()) {
                    path = compilation->sources.file(FileId{static_cast<uint32_t>(*id)}).name;
                }
            }
        }
        std::vector<SourceBreakpoint> requested;
        if (auto list = arguments.find("breakpoints"); list && list->is_array()) {
            for (const auto& item : list->items()) {
                SourceBreakpoint breakpoint;
                auto line = item.integer_field("line").value_or(0);
                breakpoint.line = static_cast<uint32_t>(lines_from_one_ ? line : line + 1);
                breakpoint.condition = std::string(item.string_field("condition").value_or(""));
                breakpoint.hit_condition =
                    std::string(item.string_field("hitCondition").value_or(""));
                breakpoint.log_message = std::string(item.string_field("logMessage").value_or(""));
                requested.push_back(std::move(breakpoint));
            }
        }
        auto body = json::Value::object();
        auto& list = body.set("breakpoints", json::Value::array());
        for (const auto& breakpoint : session.set_breakpoints(path, requested)) {
            auto item = json::Value::object();
            item.set("id", breakpoint.id);
            item.set("verified", breakpoint.verified);
            if (breakpoint.line) {
                item.set("line", lines_from_one_ ? breakpoint.line : breakpoint.line - 1);
                item.set("source", this->source(breakpoint.file));
            }
            if (!breakpoint.message.empty()) {
                item.set("message", breakpoint.message);
            }
            list.push(std::move(item));
        }
        return succeed(std::move(body));
    }
    if (command == "setFunctionBreakpoints") {
        std::vector<std::string> names;
        if (auto list = arguments.find("breakpoints"); list && list->is_array()) {
            for (const auto& item : list->items()) {
                if (auto name = item.string_field("name")) {
                    names.emplace_back(*name);
                }
            }
        }
        auto body = json::Value::object();
        auto& list = body.set("breakpoints", json::Value::array());
        for (const auto& breakpoint : session.set_function_breakpoints(names)) {
            auto item = json::Value::object();
            item.set("id", breakpoint.id);
            item.set("verified", breakpoint.verified);
            if (!breakpoint.message.empty()) {
                item.set("message", breakpoint.message);
            }
            list.push(std::move(item));
        }
        return succeed(std::move(body));
    }
    if (command == "setExceptionBreakpoints") {
        bool traps = false;
        if (auto list = arguments.find("filters"); list && list->is_array()) {
            for (const auto& item : list->items()) {
                traps |= item.is_string() && item.string() == "trap";
            }
        }
        session.set_stop_on_trap(traps);
        return succeed();
    }
    if (command == "threads") {
        auto body = json::Value::object();
        auto& list = body.set("threads", json::Value::array());
        if (auto threads = session.threads(error)) {
            for (const auto& info : *threads) {
                auto item = json::Value::object();
                item.set("id", info.id);
                item.set("name", info.name);
                list.push(std::move(item));
            }
        } else {
            auto item = json::Value::object();
            item.set("id", 0);
            item.set("name", "main");
            list.push(std::move(item));
        }
        return succeed(std::move(body));
    }
    if (command == "stackTrace") {
        auto start = static_cast<size_t>(
            std::max<int64_t>(0, arguments.integer_field("startFrame").value_or(0)));
        auto levels = arguments.integer_field("levels").value_or(0);
        auto frames =
            session.stack(thread, start, levels > 0 ? static_cast<size_t>(levels) : 1000, error);
        if (!frames) {
            return fail("D0003", error);
        }
        auto total = session.stack(thread, 0, 0x3fff, error);
        auto body = json::Value::object();
        auto& list = body.set("stackFrames", json::Value::array());
        for (const auto& frame : *frames) {
            auto item = json::Value::object();
            item.set("id", frame.id);
            item.set("name", frame.name);
            item.set("line", lines_from_one_ ? frame.line : frame.line - 1);
            item.set("column", client_column(frame.span, frame.column));
            if (frame.span.file) {
                item.set("source", this->source(frame.span.file));
            }
            list.push(std::move(item));
        }
        body.set("totalFrames", total ? total->size() : frames->size());
        return succeed(std::move(body));
    }
    if (command == "scopes") {
        auto frame = static_cast<uint64_t>(arguments.integer_field("frameId").value_or(0));
        auto body = json::Value::object();
        auto& list = body.set("scopes", json::Value::array());
        auto locals = json::Value::object();
        locals.set("name", "Locals");
        locals.set("presentationHint", "locals");
        locals.set("variablesReference", reference(frame, "", false));
        locals.set("expensive", false);
        list.push(std::move(locals));
        auto globals = json::Value::object();
        globals.set("name", "Globals");
        globals.set("variablesReference", reference(frame, "", true));
        globals.set("expensive", false);
        list.push(std::move(globals));
        return succeed(std::move(body));
    }
    if (command == "variables") {
        auto id = arguments.integer_field("variablesReference").value_or(0);
        Reference target;
        {
            std::lock_guard lock(references_mutex_);
            if (id <= 0 || static_cast<size_t>(id) > references_.size()) {
                return fail("D0004", "unknown variables reference");
            }
            target = references_[static_cast<size_t>(id) - 1];
        }
        std::optional<std::vector<RenderedValue>> values;
        if (target.path.empty()) {
            values =
                target.globals ? session.globals(0, error) : session.locals(target.frame, 0, error);
        } else {
            auto value = target.globals ? std::optional<RenderedValue>{}
                                        : session.evaluate(target.frame, target.path, 1, error);
            if (!target.globals && value) {
                values = value->children;
            } else if (target.globals) {
                auto stop = session.last_stop();
                if (stop) {
                    if (auto global = session.evaluate(stop->frame.id, target.path, 1, error)) {
                        values = global->children;
                    }
                }
            }
        }
        if (!values) {
            return fail("D0004", error);
        }
        auto body = json::Value::object();
        auto& list = body.set("variables", json::Value::array());
        for (const auto& value : *values) {
            auto item = json::Value::object();
            item.set("name", value.name);
            item.set("value", value.value);
            item.set("type", value.type);
            item.set("evaluateName", value.path);
            item.set("variablesReference",
                     value.expandable ? reference(target.frame, value.path, target.globals) : 0);
            list.push(std::move(item));
        }
        return succeed(std::move(body));
    }
    if (command == "evaluate") {
        auto expression = arguments.string_field("expression");
        auto frame = arguments.integer_field("frameId");
        if (!expression) {
            return fail("D0001", "evaluate needs \"expression\"");
        }
        uint64_t frame_id = 0;
        if (frame) {
            frame_id = static_cast<uint64_t>(*frame);
        } else if (auto stop = session.last_stop()) {
            frame_id = stop->frame.id;
        }
        auto value = session.evaluate(frame_id, *expression, 0, error);
        if (!value) {
            return fail("D0004", error);
        }
        auto body = json::Value::object();
        body.set("result", value->value);
        body.set("type", value->type);
        body.set("variablesReference",
                 value->expandable ? reference(frame_id, value->path, false) : 0);
        return succeed(std::move(body));
    }
    if (command == "exceptionInfo") {
        auto stop = session.last_stop();
        if (!stop || stop->reason != StopReason::Trap) {
            return fail("D0003", "the program did not stop at a trap");
        }
        auto body = json::Value::object();
        body.set("exceptionId", "trap");
        body.set("description", stop->text);
        body.set("breakMode", "always");
        return succeed(std::move(body));
    }
    auto resumed = [&](bool ok) {
        if (!ok) {
            return fail("D0003", error);
        }
        auto body = json::Value::object();
        body.set("allThreadsContinued", true);
        return succeed(std::move(body));
    };
    if (command == "continue") {
        return resumed(session.resume(error));
    }
    if (command == "next") {
        return resumed(session.step_over(thread, error));
    }
    if (command == "stepIn") {
        return resumed(session.step_in(thread, error));
    }
    if (command == "stepOut") {
        return resumed(session.step_out(thread, error));
    }
    if (command == "stepBack") {
        return resumed(session.step_back(thread, error));
    }
    if (command == "reverseContinue") {
        return resumed(session.reverse_continue(error));
    }
    if (command == "pause") {
        session.pause();
        return succeed();
    }
    if (command == "loadedSources") {
        auto body = json::Value::object();
        auto& list = body.set("sources", json::Value::array());
        auto compilation = session.compilation();
        for (uint32_t i = 1; i <= compilation->sources.size(); ++i) {
            list.push(this->source(FileId{i}));
        }
        return succeed(std::move(body));
    }
    return fail("D0002", "unsupported request '" + command + "'");
}
}
