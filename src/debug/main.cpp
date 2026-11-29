#include "yugo/debug.h"
#include "yugo/driver.h"
#include "yugo/executable.h"
#ifdef YUGO_HAS_LLDB
#include "yugo/native_debugger.h"
#endif
#include <charconv>
#include <fstream>
#include <iostream>
#include <sstream>
#include <unistd.h>

namespace {
using namespace yugo;
using namespace yugo::debug;
constexpr std::string_view usage = R"(Usage: yugodbg [MODE] [options] PROGRAM.yugo...

Modes:
  (none)                 Interactive terminal debugger (type `help`)
  --protocol             JSON-lines protocol on stdin/stdout
  --dap                  Debug Adapter Protocol on stdin/stdout (VS Code, Zed, nvim-dap)
  run [--report=json]    Run; report the exit, or a trap's backtrace with locals
  snapshot --at FILE:LINE[#HIT] [--print PATH,...]
                         Stop at the HIT-th arrival at a line and print values
  trace [--functions NAME,...] [--limit N]
                         Print one JSON line per function entry and exit
  trace convert FILE [--format=perfetto|jsonl|summary] [-o OUT]
                         Convert a yugo.trace log (YUGO_TRACE or `trace` output):
                         Perfetto/Chrome JSON (default) or a per-function summary
  script FILE.jsonl      Execute protocol requests from a file
  --native               With run/snapshot: debug the compiled program (O0, full
                         debug info) under liblldb instead of the interpreter
  --system=deny|host|virtual
                         Interpreter system calls: trap (default), the real system,
                         or a deterministic in-memory system
  --arg VALUE            Append a program argument
  --record FILE          Write the run's system calls as a .yrec recording
  --replay FILE          Replay a .yrec recording instead of a system

Options:
  -I PATH                Search for imported source modules
  --package-root DIR     Let files under DIR embed any file under DIR
  --profile=debug|release
  --seed N               Collection hash seed (default 67; runs are reproducible)
  --steps N              Interpreter step budget (default 100000000)
  --depth N              Rendered value depth for reports (default 2)
  --version              Print the version
)";
struct Options {
    std::string mode;
    std::vector<std::string> inputs;
    std::vector<std::filesystem::path> roots, package_roots;
    std::string at, print, functions, script, report = "json", format = "perfetto", output;
    Profile profile = Profile::Debug;
    uint64_t seed = 67, steps = 100000000, limit = 10000;
    unsigned depth = 2;
    bool native = false;
    std::string system = "deny", record, replay;
    std::vector<std::string> arguments;
};
bool number(std::string_view text, uint64_t& value) {
    auto parsed = std::from_chars(text.data(), text.data() + text.size(), value);
    return parsed.ec == std::errc{} && parsed.ptr == text.data() + text.size();
}
std::optional<Options> parse(int argc, char** argv, std::string& error) {
    Options options;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto value = [&](std::string_view name) -> std::optional<std::string> {
            if (arg == name && i + 1 < argc) {
                return std::string(argv[++i]);
            }
            if (arg.starts_with(std::string(name) + "=")) {
                return arg.substr(name.size() + 1);
            }
            return {};
        };
        if (i == 1 && (arg == "run" || arg == "snapshot" || arg == "trace" || arg == "script")) {
            options.mode = arg;
            if (arg == "script") {
                if (i + 1 >= argc) {
                    error = "script needs a file";
                    return {};
                }
                options.script = argv[++i];
            }
            if (arg == "trace" && i + 1 < argc && std::string_view(argv[i + 1]) == "convert") {
                if (i + 2 >= argc) {
                    error = "trace convert needs a file";
                    return {};
                }
                options.mode = "convert";
                options.script = argv[i + 2];
                i += 2;
            }
        } else if (arg == "--native") {
            options.native = true;
        } else if (arg.starts_with("--system=")) {
            options.system = arg.substr(9);
            if (options.system != "deny" && options.system != "host" &&
                options.system != "virtual") {
                error = "--system must be deny, host or virtual";
                return {};
            }
        } else if (auto v = value("--arg")) {
            options.arguments.push_back(*v);
        } else if (auto v = value("--record")) {
            options.record = *v;
        } else if (auto v = value("--replay")) {
            options.replay = *v;
        } else if (arg == "--protocol") {
            options.mode = "protocol";
        } else if (arg == "--dap") {
            options.mode = "dap";
        } else if (arg == "--help" || arg == "-h") {
            options.mode = "help";
        } else if (arg == "--version") {
            options.mode = "version";
        } else if (auto v = value("-I")) {
            options.roots.emplace_back(*v);
        } else if (arg.starts_with("-I") && arg.size() > 2) {
            options.roots.emplace_back(arg.substr(2));
        } else if (auto v = value("--package-root")) {
            options.package_roots.emplace_back(*v);
        } else if (auto v = value("--at")) {
            options.at = *v;
        } else if (auto v = value("--print")) {
            options.print = *v;
        } else if (auto v = value("--functions")) {
            options.functions = *v;
        } else if (auto v = value("--report")) {
            options.report = *v;
        } else if (auto v = value("--format")) {
            options.format = *v;
        } else if (auto v = value("-o")) {
            options.output = *v;
        } else if (auto v = value("--profile")) {
            options.profile = *v == "release" ? Profile::Release : Profile::Debug;
        } else if (auto v = value("--seed"); v && !number(*v, options.seed)) {
            error = "--seed needs an integer";
            return {};
        } else if (auto v = value("--steps"); v && !number(*v, options.steps)) {
            error = "--steps needs an integer";
            return {};
        } else if (auto v = value("--limit"); v && !number(*v, options.limit)) {
            error = "--limit needs an integer";
            return {};
        } else if (auto v = value("--depth")) {
            uint64_t depth = 0;
            if (!number(*v, depth) || depth > 16) {
                error = "--depth must be between 0 and 16";
                return {};
            }
            options.depth = static_cast<unsigned>(depth);
        } else if (arg.starts_with("-") && !arg.starts_with("--seed") &&
                   !arg.starts_with("--steps") && !arg.starts_with("--limit")) {
            error = "unknown option '" + arg + "'";
            return {};
        } else if (!arg.starts_with("-")) {
            options.inputs.push_back(arg);
        }
    }
    return options;
}
std::vector<std::string> split(std::string_view text, char separator) {
    std::vector<std::string> parts;
    size_t start = 0;
    while (start <= text.size()) {
        auto end = text.find(separator, start);
        auto part = text.substr(start, end == std::string_view::npos ? text.npos : end - start);
        if (!part.empty()) {
            parts.emplace_back(part);
        }
        if (end == std::string_view::npos) {
            break;
        }
        start = end + 1;
    }
    return parts;
}
LaunchOptions launch_options(const Options& options, const std::string& executable,
                             std::string& error) {
    LaunchOptions launch;
    for (const auto& input : options.inputs) {
        auto text = read_file(input, error);
        if (!text) {
            return {};
        }
        std::error_code ec;
        auto canonical = std::filesystem::canonical(input, ec);
        launch.inputs.push_back({ec ? input : canonical.string(), std::move(*text)});
    }
    launch.compile.require_main = true;
    launch.compile.profile = options.profile;
    launch.compile.load_module = [roots = options.roots, executable](std::string_view name) {
        return discover_module(name, roots, executable);
    };
    launch.compile.load_resource = filesystem_resources({}, options.package_roots);
    launch.seed = options.seed;
    launch.steps = options.steps;
    launch.system = options.system;
    launch.arguments = options.arguments;
    if (!options.replay.empty()) {
        auto text = read_file(options.replay, error);
        auto recording = text ? mir::Recording::parse(*text, error) : std::nullopt;
        if (!recording) {
            error = "R0007: cannot replay " + options.replay + ": " + error;
            return {};
        }
        launch.replay = std::move(*recording);
    }
    return launch;
}
void save_recording(const Options& options, const Session& session) {
    if (options.record.empty()) {
        return;
    }
    std::string error;
    if (!write_file(options.record, session.recording().serialize(), error)) {
        std::cerr << "yugodbg: cannot write recording: " << error << '\n';
    }
}
json::Value exit_json(Session& session) {
    auto exit = session.exit_info();
    return exit ? debug::exit_json(*exit, session) : json::Value::object();
}
json::Value frames_with_locals(Session& session, uint32_t thread, unsigned depth) {
    auto frames = json::Value::array();
    std::string error;
    auto stack = session.stack(thread, 0, 64, error);
    if (!stack) {
        return frames;
    }
    for (const auto& frame : *stack) {
        auto item = frame_json(frame);
        auto& locals = item.set("locals", json::Value::array());
        if (auto values = session.locals(frame.id, depth, error)) {
            for (const auto& value : *values) {
                locals.push(to_json(value));
            }
        }
        frames.push(std::move(item));
    }
    return frames;
}
int print_compile_failure(Session& session) {
    auto compilation = session.compilation();
    if (compilation) {
        std::cerr << compilation->diagnostics.render_text(compilation->sources);
    }
    return 1;
}
int run_report(const Options& options, const std::string& executable) {
    std::string output, error;
    SessionEvents events;
    events.output = [&](std::string_view text) { output += text; };
    Session session(events);
    auto launch = launch_options(options, executable, error);
    if (!error.empty()) {
        std::cerr << "yugodbg: " << error << '\n';
        return 1;
    }
    if (!session.launch(std::move(launch))) {
        return print_compile_failure(session);
    }
    auto report = json::Value::object();
    report.set("schemaVersion", 1);
    report.set("kind", "yugo.debug.run");
    session.wait(std::chrono::milliseconds(600000));
    if (auto stop = session.last_stop(); stop && stop->reason == StopReason::Trap) {
        auto& trap = report.set("trap", json::Value::object());
        trap.set("message", stop->text);
        trap.set("thread", stop->thread);
        trap.set("time", stop->time);
        trap.set("frames", frames_with_locals(session, stop->thread, options.depth));
        if (auto globals = session.globals(options.depth, error)) {
            auto& list = trap.set("globals", json::Value::array());
            for (const auto& value : *globals) {
                list.push(to_json(value));
            }
        }
        session.resume(error);
        session.wait(std::chrono::milliseconds(600000));
    }
    report.set("exit", exit_json(session));
    constexpr size_t tail = 64 * 1024;
    report.set("output", output.size() > tail ? output.substr(output.size() - tail) : output);
    report.set("outputTruncated", output.size() > tail);
    std::cout << report.dump() << '\n';
    save_recording(options, session);
    auto exit = session.exit_info();
    return exit && exit->error.empty() ? static_cast<int>(exit->code & 255) : 101;
}
#ifdef YUGO_HAS_LLDB
std::optional<NativeLaunchOptions> native_options(const Options& options,
                                                  const std::string& executable,
                                                  const TempDirectory& directory) {
    std::string error;
    auto launch = launch_options(options, executable, error);
    if (!error.empty()) {
        std::cerr << "yugodbg: " << error << '\n';
        return {};
    }
    NativeLaunchOptions native;
    native.inputs = std::move(launch.inputs);
    native.compile = std::move(launch.compile);
    native.directory = directory.path();
    native.build.compiler = executable;
    return native;
}
bool load_native(NativeDebugger& native, NativeLaunchOptions options, json::Value& document) {
    std::string error;
    if (native.load(std::move(options), error)) {
        return true;
    }
    if (auto compilation = native.compilation(); compilation && !compilation->ok()) {
        std::cerr << compilation->diagnostics.render_text(compilation->sources);
    }
    document.set("error", error);
    std::cout << document.dump() << '\n';
    return false;
}
json::Value native_exit(const NativeDebugger& native) {
    auto result = json::Value::object();
    if (auto exit = native.exit_info()) {
        result.set("exitCode", exit->code);
        if (!exit->error.empty()) {
            result.set("error", exit->error);
        }
    }
    return result;
}
json::Value native_frames(NativeDebugger& native, uint32_t thread, unsigned depth) {
    auto frames = json::Value::array();
    std::string error;
    if (auto stack = native.stack(thread, 0, 64, error)) {
        for (const auto& frame : *stack) {
            auto item = frame_json(frame);
            auto& locals = item.set("locals", json::Value::array());
            if (auto values = native.locals(frame.id, depth, error)) {
                for (const auto& value : *values) {
                    locals.push(to_json(value));
                }
            }
            frames.push(std::move(item));
        }
    }
    return frames;
}
int run_native(const Options& options, const std::string& executable) {
    TempDirectory directory;
    auto launch = native_options(options, executable, directory);
    if (!launch) {
        return 1;
    }
    auto report = json::Value::object();
    report.set("schemaVersion", 1);
    report.set("kind", "yugo.debug.run");
    report.set("target", "native");
    NativeDebugger native;
    if (!load_native(native, std::move(*launch), report)) {
        return 1;
    }
    std::string error;
    if (!native.run(error)) {
        report.set("error", error);
        std::cout << report.dump() << '\n';
        return 1;
    }
    for (int stops = 0; native.state() == SessionState::Stopped && stops < 1024; ++stops) {
        auto stop = native.last_stop();
        if (stop && stop->reason == StopReason::Trap && !report.find("trap")) {
            auto& trap = report.set("trap", json::Value::object());
            trap.set("message", stop->text);
            trap.set("thread", stop->thread);
            trap.set("frames", native_frames(native, stop->thread, options.depth));
        }
        if (!native.resume(error)) {
            break;
        }
    }
    native.terminate();
    report.set("exit", native_exit(native));
    constexpr size_t tail = 64 * 1024;
    auto output = native.output();
    report.set("output", output.size() > tail ? output.substr(output.size() - tail) : output);
    report.set("outputTruncated", output.size() > tail);
    std::cout << report.dump() << '\n';
    auto exit = native.exit_info();
    return exit && exit->error.empty() ? static_cast<int>(exit->code & 255) : 101;
}
int snapshot_native(const Options& options, const std::string& executable, std::string file,
                    uint32_t line, uint64_t hit) {
    TempDirectory directory;
    auto launch = native_options(options, executable, directory);
    if (!launch) {
        return 1;
    }
    auto document = json::Value::object();
    document.set("schemaVersion", 1);
    document.set("kind", "yugo.debug.snapshot");
    document.set("target", "native");
    NativeDebugger native;
    if (!load_native(native, std::move(*launch), document)) {
        return 1;
    }
    auto set = native.set_breakpoints(file, {{line}});
    if (set.empty() || !set[0].verified) {
        document.set("error", set.empty() ? "no breakpoint" : set[0].message);
        std::cout << document.dump() << '\n';
        return 1;
    }
    std::string error;
    bool running = native.run(error);
    uint64_t hits = 0;
    while (running && native.state() == SessionState::Stopped) {
        auto stop = native.last_stop();
        if (stop && stop->reason == StopReason::Breakpoint && ++hits == hit) {
            break;
        }
        running = native.resume(error);
    }
    auto stop = native.last_stop();
    if (!running || native.state() != SessionState::Stopped || !stop) {
        document.set("error", running ? "the program did not reach the location" : error);
        document.set("exit", native_exit(native));
        std::cout << document.dump() << '\n';
        return 1;
    }
    document.set("frame", frame_json(stop->frame));
    auto& values = document.set("values", json::Value::array());
    if (options.print.empty()) {
        if (auto locals = native.locals(stop->frame.id, options.depth, error)) {
            for (const auto& value : *locals) {
                values.push(to_json(value));
            }
        }
    } else {
        for (const auto& path : split(options.print, ',')) {
            if (auto value = native.evaluate(stop->frame.id, path, options.depth, error)) {
                values.push(to_json(*value));
            } else {
                auto failure = json::Value::object();
                failure.set("path", path);
                failure.set("problem", error);
                values.push(std::move(failure));
            }
        }
    }
    std::cout << document.dump() << '\n';
    native.terminate();
    return 0;
}
#endif
int snapshot(const Options& options, const std::string& executable) {
    auto hash = options.at.find('#');
    auto location = options.at.substr(0, hash);
    auto colon = location.rfind(':');
    uint64_t line = 0, hit = 1;
    if (colon == std::string::npos || !number(location.substr(colon + 1), line) ||
        (hash != std::string::npos && !number(options.at.substr(hash + 1), hit)) || !hit) {
        std::cerr << "yugodbg: --at needs FILE:LINE[#HIT]\n";
        return 1;
    }
    if (options.native) {
#ifdef YUGO_HAS_LLDB
        return snapshot_native(options, executable, location.substr(0, colon),
                               static_cast<uint32_t>(line), hit);
#else
        std::cerr << "yugodbg: this build has no native target (liblldb was not found)\n";
        return 1;
#endif
    }
    std::string error;
    Session session;
    auto launch = launch_options(options, executable, error);
    if (!error.empty()) {
        std::cerr << "yugodbg: " << error << '\n';
        return 1;
    }
    launch.stop_on_entry = true;
    if (!session.launch(std::move(launch))) {
        return print_compile_failure(session);
    }
    session.wait();
    SourceBreakpoint breakpoint;
    breakpoint.line = static_cast<uint32_t>(line);
    breakpoint.hit_condition = std::to_string(hit);
    auto set = session.set_breakpoints(location.substr(0, colon), {breakpoint});
    auto document = json::Value::object();
    document.set("schemaVersion", 1);
    document.set("kind", "yugo.debug.snapshot");
    if (set.empty() || !set[0].verified) {
        document.set("error", set.empty() ? "no breakpoint" : set[0].message);
        std::cout << document.dump() << '\n';
        return 1;
    }
    session.resume(error);
    session.wait(std::chrono::milliseconds(600000));
    auto stop = session.last_stop();
    if (!stop || stop->reason != StopReason::Breakpoint) {
        document.set("error", "the program did not reach the location");
        document.set("exit", exit_json(session));
        std::cout << document.dump() << '\n';
        return 1;
    }
    document.set("time", stop->time);
    document.set("frame", frame_json(stop->frame));
    auto& values = document.set("values", json::Value::array());
    if (options.print.empty()) {
        if (auto locals = session.locals(stop->frame.id, options.depth, error)) {
            for (const auto& value : *locals) {
                values.push(to_json(value));
            }
        }
    } else {
        for (const auto& path : split(options.print, ',')) {
            if (auto value = session.evaluate(stop->frame.id, path, options.depth, error)) {
                values.push(to_json(*value));
            } else {
                auto failure = json::Value::object();
                failure.set("path", path);
                failure.set("problem", error);
                values.push(std::move(failure));
            }
        }
    }
    std::cout << document.dump() << '\n';
    session.terminate();
    return 0;
}
int trace_mode(const Options& options, const std::string& executable) {
    std::string error;
    auto launch = launch_options(options, executable, error);
    if (!error.empty()) {
        std::cerr << "yugodbg: " << error << '\n';
        return 1;
    }
    auto compilation = compile(launch.inputs, launch.compile);
    if (!compilation->ok()) {
        std::cerr << compilation->diagnostics.render_text(compilation->sources);
        return 1;
    }
    TraceOptions trace_options;
    trace_options.functions = split(options.functions, ',');
    trace_options.limit = options.limit;
    trace_options.seed = options.seed;
    trace_options.steps = options.steps;
    auto begin = json::Value::object();
    begin.set("event", "begin");
    begin.set("kind", "yugo.trace");
    begin.set("schemaVersion", 1);
    begin.set("clock", "steps");
    begin.set("target", "interpreter");
    std::cout << begin.dump() << '\n';
    auto result = trace(*compilation, trace_options,
                        [](const json::Value& event) { std::cout << event.dump() << '\n'; });
    auto end = json::Value::object();
    end.set("event", "end");
    end.set("reason", result.ok() ? "exit" : "trap");
    end.set("exitCode", result.ok() ? static_cast<int64_t>(result.result) : 101);
    if (!result.error.empty()) {
        end.set("message", result.error);
    }
    end.set("time", result.steps);
    std::cout << end.dump() << '\n';
    return result.ok() ? static_cast<int>(result.result & 255) : 101;
}
int protocol(std::istream& input, const Options& options, const std::string& executable) {
    ProtocolServer server(
        [](const json::Value& message) { std::cout << message.dump() << '\n'
                                                   << std::flush; },
        [roots = options.roots, executable](std::string_view name) {
            return discover_module(name, roots, executable);
        },
        options.package_roots);
    for (std::string line; std::getline(input, line);) {
        if (!server.handle(line)) {
            break;
        }
    }
    return 0;
}
void print_value(const RenderedValue& value, unsigned indent = 0) {
    std::cout << std::string(indent * 2, ' ') << value.name << ": " << value.type << " = "
              << value.value << '\n';
    for (const auto& child : value.children) {
        print_value(child, indent + 1);
    }
}
int repl(const Options& options, const std::string& executable) {
    std::mutex print;
    SessionEvents events;
    events.output = [&](std::string_view text) {
        std::lock_guard lock(print);
        std::cout << text << std::flush;
    };
    events.log = events.output;
    Session session(events);
    std::string error;
    auto launch = launch_options(options, executable, error);
    if (!error.empty()) {
        std::cerr << "yugodbg: " << error << '\n';
        return 1;
    }
    launch.stop_on_entry = true;
    if (!session.launch(std::move(launch))) {
        return print_compile_failure(session);
    }
    uint32_t thread = 0;
    size_t frame = 0;
    auto show_stop = [&] {
        session.wait(std::chrono::milliseconds(600000));
        std::lock_guard lock(print);
        if (auto stop = session.last_stop()) {
            thread = stop->thread;
            frame = 0;
            std::cout << "stopped (" << stop_reason_name(stop->reason) << ")"
                      << (stop->text.empty() ? "" : ": " + stop->text) << " at " << stop->frame.name
                      << " " << stop->frame.file << ":" << stop->frame.line << ":"
                      << stop->frame.column << " [time " << stop->time << "]\n";
        } else if (auto exit = session.exit_info()) {
            std::cout << "exited with " << exit->code
                      << (exit->error.empty() ? "" : " (" + exit->error + ")") << '\n'
                      << leak_text(*exit, session);
        }
    };
    auto current_frame = [&]() -> std::optional<FrameInfo> {
        auto stack = session.stack(thread, frame, 1, error);
        if (!stack || stack->empty()) {
            return {};
        }
        return stack->front();
    };
    show_stop();
    std::cout << "(yugodbg) " << std::flush;
    for (std::string line; std::getline(std::cin, line); std::cout << "(yugodbg) " << std::flush) {
        std::istringstream words(line);
        std::string command, argument;
        words >> command;
        std::getline(words >> std::ws, argument);
        error.clear();
        bool ok = true;
        if (command.empty()) {
            continue;
        }
        if (command == "q" || command == "quit") {
            break;
        } else if (command == "help") {
            std::cout << "b FILE:LINE [if COND] | b FUNCTION | c | n | s | finish | back | rc |\n"
                         "goto TIME | bt | history [N] | frame N | thread N | p PATH | locals |\n"
                         "globals | watch PATH | threads | q\n";
        } else if (command == "b" || command == "break") {
            auto condition = argument.find(" if ");
            SourceBreakpoint breakpoint;
            if (condition != std::string::npos) {
                breakpoint.condition = argument.substr(condition + 4);
                argument = argument.substr(0, condition);
            }
            auto colon = argument.rfind(':');
            uint64_t number_line = 0;
            if (colon != std::string::npos && number(argument.substr(colon + 1), number_line)) {
                breakpoint.line = static_cast<uint32_t>(number_line);
                for (const auto& set :
                     session.set_breakpoints(argument.substr(0, colon), {breakpoint})) {
                    std::cout << "breakpoint " << set.id
                              << (set.verified ? " at line " + std::to_string(set.line)
                                               : ": " + set.message)
                              << '\n';
                }
            } else {
                for (const auto& set : session.set_function_breakpoints({argument})) {
                    std::cout << "breakpoint " << set.id
                              << (set.verified ? " at " + argument : ": " + set.message) << '\n';
                }
            }
        } else if (command == "c" || command == "continue") {
            ok = session.resume(error);
            if (ok)
                show_stop();
        } else if (command == "n" || command == "next") {
            ok = session.step_over(thread, error);
            if (ok)
                show_stop();
        } else if (command == "s" || command == "step") {
            ok = session.step_in(thread, error);
            if (ok)
                show_stop();
        } else if (command == "finish") {
            ok = session.step_out(thread, error);
            if (ok)
                show_stop();
        } else if (command == "back") {
            ok = session.step_back(thread, error);
            if (ok)
                show_stop();
        } else if (command == "rc") {
            ok = session.reverse_continue(error);
            if (ok)
                show_stop();
        } else if (command == "goto") {
            uint64_t time = 0;
            ok = number(argument, time) && session.go_to_time(time, error);
            if (ok)
                show_stop();
        } else if (command == "bt") {
            if (auto stack = session.stack(thread, 0, 256, error)) {
                for (const auto& item : *stack) {
                    std::cout << (item.index == frame ? "* " : "  ") << "#" << item.index << " "
                              << item.name << " at " << item.file << ":" << item.line << ":"
                              << item.column << '\n';
                }
            } else {
                ok = false;
            }
        } else if (command == "history") {
            uint64_t count = 16;
            ok = argument.empty() || number(argument, count);
            auto history = ok ? session.history(thread, error) : std::nullopt;
            if (ok && history) {
                auto begin = history->size() - std::min<size_t>(history->size(), count);
                for (size_t i = begin; i < history->size(); ++i) {
                    const auto& item = (*history)[i];
                    std::cout << "  " << item.name << " at " << item.file << ":" << item.line << ":"
                              << item.column << '\n';
                }
            } else {
                ok = false;
            }
        } else if (command == "frame") {
            uint64_t index = 0;
            ok = number(argument, index);
            frame = static_cast<size_t>(index);
        } else if (command == "thread") {
            uint64_t index = 0;
            ok = number(argument, index);
            thread = static_cast<uint32_t>(index);
            frame = 0;
        } else if (command == "threads") {
            if (auto threads = session.threads(error)) {
                for (const auto& item : *threads) {
                    std::cout << (item.id == thread ? "* " : "  ") << item.id << " " << item.name
                              << " (" << item.frames << " frames)\n";
                }
            } else {
                ok = false;
            }
        } else if (command == "p" || command == "print" || command == "locals") {
            auto current = current_frame();
            if (!current) {
                ok = false;
            } else if (command == "locals") {
                if (auto values = session.locals(current->id, 1, error)) {
                    for (const auto& value : *values) {
                        print_value(value);
                    }
                } else {
                    ok = false;
                }
            } else if (auto value = session.evaluate(current->id, argument, 1, error)) {
                print_value(*value);
            } else {
                ok = false;
            }
        } else if (command == "globals") {
            if (auto values = session.globals(1, error)) {
                for (const auto& value : *values) {
                    print_value(value);
                }
            } else {
                ok = false;
            }
        } else if (command == "watch") {
            ok = session.set_watches(split(argument, ','), error);
        } else {
            ok = false;
            error = "unknown command '" + command + "' (try `help`)";
        }
        if (!ok) {
            std::cout << "error: " << (error.empty() ? "invalid arguments" : error) << '\n';
        }
    }
    if (session.state() == SessionState::Exited) {
        save_recording(options, session);
    }
    session.terminate();
    return 0;
}
}

int main(int argc, char** argv) {
    std::string error;
    auto options = parse(argc, argv, error);
    if (!options) {
        std::cerr << "yugodbg: " << error << '\n';
        return 1;
    }
    if (options->mode == "version") {
        std::cout << "yugodbg 0.1.0\n";
        return 0;
    }
    if (options->mode == "help") {
        std::cout << usage;
        return 0;
    }
    auto executable = current_executable(argc ? argv[0] : "");
    if (options->mode == "protocol") {
        return protocol(std::cin, *options, executable);
    }
    if (options->mode == "dap") {
        DapServer server([](const std::string& bytes) { std::cout << bytes << std::flush; },
                         [roots = options->roots, executable](std::string_view name) {
                             return discover_module(name, roots, executable);
                         },
                         options->package_roots);
        // Clients keep stdin open, so every read is handled as soon as it arrives.
        rpc::read_stream(STDIN_FILENO,
                         [&](std::string_view bytes) { return server.receive(bytes); });
        return 0;
    }
    if (options->mode == "convert") {
        auto format = options->format == "perfetto"  ? std::optional(TraceFormat::Perfetto)
                      : options->format == "jsonl"   ? std::optional(TraceFormat::Jsonl)
                      : options->format == "summary" ? std::optional(TraceFormat::Summary)
                                                     : std::nullopt;
        std::ifstream input(options->script);
        if (!format || !input) {
            std::cerr << "yugodbg: "
                      << (format ? "cannot read " + options->script
                                 : "--format must be perfetto, jsonl or summary")
                      << '\n';
            return 1;
        }
        std::ofstream file;
        if (!options->output.empty()) {
            file.open(options->output, std::ios::binary);
            if (!file) {
                std::cerr << "yugodbg: cannot write " << options->output << '\n';
                return 1;
            }
        }
        std::string error;
        if (!convert_trace(input, *format, options->output.empty() ? std::cout : file, error)) {
            std::cerr << "yugodbg: " << options->script << ": " << error << '\n';
            return 1;
        }
        return 0;
    }
    if (options->mode == "script") {
        std::ifstream input(options->script);
        if (!input) {
            std::cerr << "yugodbg: cannot read " << options->script << '\n';
            return 1;
        }
        return protocol(input, *options, executable);
    }
    if (options->inputs.empty()) {
        std::cerr << "yugodbg: no program; use --help for usage\n";
        return 1;
    }
    if (options->mode == "run" && options->native) {
#ifdef YUGO_HAS_LLDB
        return run_native(*options, executable);
#else
        std::cerr << "yugodbg: this build has no native target (liblldb was not found)\n";
        return 1;
#endif
    }
    if (options->mode == "run") {
        return run_report(*options, executable);
    }
    if (options->mode == "snapshot") {
        return snapshot(*options, executable);
    }
    if (options->mode == "trace") {
        return trace_mode(*options, executable);
    }
    return repl(*options, executable);
}
