#include "yugo/test_runner.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/system_host.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <mutex>
#include <ostream>
#include <sstream>
#include <thread>

namespace yugo {
namespace {
using Clock = std::chrono::steady_clock;
double elapsed(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::string take_last_line(std::string& text) {
    auto end = text.find_last_not_of('\n');
    if (end == std::string::npos) {
        return {};
    }
    auto begin = text.rfind('\n', end);
    begin = begin == std::string::npos ? 0 : begin + 1;
    auto line = text.substr(begin, end + 1 - begin);
    text.erase(begin);
    return line;
}
void remove_runtime_lines(std::string& text) {
    std::string kept;
    std::istringstream lines(text);
    for (std::string line; std::getline(lines, line);) {
        if (!contains(line, ": runtime error[R")) {
            kept += line + "\n";
        }
    }
    if (!text.empty() && text.back() != '\n' && !kept.empty()) {
        kept.pop_back();
    }
    text = std::move(kept);
}
Diagnostic failure(std::string code, std::string message, SourceSpan span,
                   std::vector<std::string> notes = {}) {
    return {Severity::Error, std::move(code), std::move(message), span, {}, std::move(notes), {}};
}
void relocate(Diagnostic& diagnostic, const Compilation& c, const mir::TestCase& test) {
    auto in_test_module = [&](SourceSpan span) {
        if (!span.file || span.file.value >= c.file_scopes.size()) {
            return false;
        }
        return c.source_modules[c.file_scopes[span.file.value].module.value].name == "test";
    };
    if (!in_test_module(diagnostic.span)) {
        return;
    }
    for (size_t i = 0; i < diagnostic.labels.size(); ++i) {
        if (!in_test_module(diagnostic.labels[i].span)) {
            diagnostic.span = diagnostic.labels[i].span;
            diagnostic.labels.erase(diagnostic.labels.begin(),
                                    diagnostic.labels.begin() + static_cast<ptrdiff_t>(i) + 1);
            return;
        }
    }
    diagnostic.labels.push_back({test.span, "raised by this test"});
}
void settle_trap(TestResult& result, const mir::TestCase& test, Diagnostic trap) {
    if (!test.traps) {
        result.outcome = TestOutcome::Failed;
        result.failure = std::move(trap);
    } else if (!contains(trap.message, *test.traps)) {
        result.outcome = TestOutcome::Failed;
        auto expected = std::move(trap);
        expected.code = "R0005";
        expected.labels.insert(expected.labels.begin(), {test.span, "the test expected it"});
        expected.message = "expected a trap containing \"" + *test.traps +
                           "\", but the test trapped with: " + expected.message;
        result.failure = std::move(expected);
    }
}
void settle_return(TestResult& result, const mir::TestCase& test, uint64_t status,
                   std::string error_line) {
    if (test.reports_result && status == 102) {
        result.outcome = TestOutcome::Failed;
        result.failure = failure("R0004", "the test returned .err: " + error_line, test.span);
    } else if (status != 0) {
        result.outcome = TestOutcome::Failed;
        result.failure =
            failure("R0001", "the test exited with status " + std::to_string(status), test.span);
    } else if (test.traps) {
        result.outcome = TestOutcome::Failed;
        result.failure = failure("R0005",
                                 "the test returned without trapping; it expected a trap "
                                 "containing \"" +
                                     *test.traps + "\"",
                                 test.span);
    }
}
TestResult interpret_test(const Compilation& c, const mir::TestCase& test,
                          const TestRunOptions& options) {
    TestResult result;
    mir::VirtualSystemOptions system_options;
    system_options.arguments = {options.program};
    system_options.arguments.insert(system_options.arguments.end(), options.arguments.begin(),
                                    options.arguments.end());
    // Every test has a fresh virtual file system, so one directory name serves them all.
    system_options.environment = {"YUGO_TEST_DIRECTORY=/yugo-test"};
    mir::VirtualSystem system(std::move(system_options));
    // Directory-aware hosts require the scratch directory to exist, just like native runs.
    (void)system.mkdir(-1, "/yugo-test", 0700);
    mir::InterpretOptions interpret;
    interpret.entry = test.entry;
    interpret.steps = options.steps;
    interpret.system = &system;
    interpret.verified = true;
    interpret.seed = 67;
    auto run = mir::interpret(c.module, interpret);
    result.out = std::move(run.output);
    if (!run.ok()) {
        Diagnostic trap = failure(run.code.empty() ? "R0001" : run.code, run.error, run.trap_span);
        for (size_t i = 1; i < run.backtrace.size() && trap.labels.size() < 15; ++i) {
            const auto& frame = run.backtrace[i];
            const auto& caller = c.module.functions[frame.function.value].name;
            if (!contains(caller, "$")) {
                trap.labels.push_back({frame.span, "called from " + caller});
            }
        }
        relocate(trap, c, test);
        if (run.resource_limit) {
            // A budget is not a trap the program raised: it never satisfies `traps:`.
            if (contains(run.error, "step limit")) {
                trap.notes.push_back("raise the budget with --test-steps");
            }
            result.outcome = TestOutcome::Failed;
            result.failure = std::move(trap);
        } else {
            settle_trap(result, test, std::move(trap));
        }
    } else {
        auto line = test.reports_result && run.result == 102 ? take_last_line(result.out) : "";
        settle_return(result, test, run.result, std::move(line));
    }
    if (run.live_owner_count) {
        Diagnostic leak{Severity::Warning,
                        "R0008",
                        std::to_string(run.live_owner_count) + " owner" +
                            (run.live_owner_count == 1 ? " was" : "s were") + " never released",
                        test.span,
                        {},
                        {},
                        {}};
        for (const auto& owner : run.live_owners) {
            if (!owner.allocated.empty() && leak.labels.size() < 15) {
                leak.labels.push_back(
                    {owner.allocated.front().span, owner.type + " allocated here"});
            }
        }
        if (options.fail_on_leaks && result.outcome == TestOutcome::Passed) {
            leak.severity = Severity::Error;
            result.outcome = TestOutcome::Failed;
            result.failure = std::move(leak);
        } else {
            result.warning = std::move(leak);
        }
    }
    return result;
}
void trim_runner_frames(CrashReport& report) {
    for (size_t i = 0; i < report.frames.size(); ++i) {
        auto& symbols = report.frames[i].symbols;
        auto dispatcher = std::find_if(symbols.begin(), symbols.end(), [](const auto& symbol) {
            return contains(symbol.function, "main$tests");
        });
        if (dispatcher != symbols.end()) {
            symbols.erase(dispatcher, symbols.end());
            report.frames.resize(symbols.empty() ? i : i + 1);
            break;
        }
    }
    for (auto& frame : report.frames) {
        std::erase_if(frame.symbols,
                      [](const auto& symbol) { return contains(symbol.function, "$report"); });
    }
    std::erase_if(report.frames, [](const CrashFrame& frame) { return frame.symbols.empty(); });
}
bool sign_test_binary(Compilation& c, const std::filesystem::path& executable,
                      const TestRunOptions& options) {
#ifndef __APPLE__
    (void)executable;
    c.diagnostics.error("E0001", {},
                        "test entitlements need a macOS host; '" + options.entitlements +
                            "' cannot be applied here");
    return false;
#else
    std::error_code ec;
    if (!std::filesystem::is_regular_file(options.entitlements, ec)) {
        c.diagnostics.error("E0002", {},
                            "cannot read test entitlements '" + options.entitlements + "'");
        return false;
    }
    auto signing = run_process(
        codesign_arguments("/usr/bin/codesign", "-", options.entitlements, executable.string()),
        60);
    if (!signing.ok()) {
        c.diagnostics.error("E0306", {},
                            "the test binary could not be signed with '" + options.entitlements +
                                "': " + signing.error + signing.err);
        return false;
    }
    return true;
#endif
}
struct NativeBinary {
    std::filesystem::path executable, directory;
    std::string dsymutil;
    std::mutex symbolizing; // dsymutil runs once per binary.
};
TestResult run_native_test(const Compilation& c, const mir::TestCase& test, size_t index,
                           const TestRunOptions& options, NativeBinary& binary) {
    TestResult result;
    auto report_path = binary.directory / ("crash-" + std::to_string(index) + ".json");
    auto scratch = binary.directory / ("test-" + std::to_string(index));
    std::error_code ignored;
    std::filesystem::create_directory(scratch, ignored);
    // Inherited tracing would apply to every test.
    EnvironmentOverrides environment{{"YUGO_TEST_INDEX", std::to_string(index)},
                                     {"YUGO_TEST_DIRECTORY", scratch.string()},
                                     {"YUGO_CRASH_REPORT", report_path.string()},
                                     {"YUGO_TRACE", ""}};
    std::vector<std::string> command{binary.executable.string()};
    command.insert(command.end(), options.arguments.begin(), options.arguments.end());
    auto run = run_process(command, options.timeout_seconds, options.output_limit, environment,
                           std::string_view{});
    std::filesystem::remove_all(scratch, ignored);
    result.out = std::move(run.out);
    result.err = std::move(run.err);
    std::optional<CrashReport> crash;
    if (std::string error; auto text = read_file(report_path, error)) {
        crash = read_crash_report(*text, error);
        std::filesystem::remove(report_path, ignored);
    }
    if (run.timed_out) {
        result.outcome = TestOutcome::Failed;
        result.failure = failure("E0302",
                                 "the test exceeded its " +
                                     std::to_string(options.timeout_seconds) + " s deadline",
                                 test.span, {"raise it with --test-timeout"});
        return result;
    }
    if (!run.error.empty()) {
        result.outcome = TestOutcome::Failed;
        result.failure = failure("E0306", "the test could not run: " + run.error, test.span);
        return result;
    }
    if (crash) {
        remove_runtime_lines(result.err);
        if (test.traps && contains(crash->message, *test.traps)) {
            return result;
        }
        {
            std::lock_guard lock(binary.symbolizing);
            std::string error;
            symbolize_crash(*crash, binary.executable, binary.dsymutil, error);
        }
        name_crash_frames(*crash, c.module);
        trim_runner_frames(*crash);
        auto trap = crash_diagnostic(*crash, c.sources);
        relocate(trap, c, test);
        if (!trap.span.file) {
            trap.span = test.span;
        }
        settle_trap(result, test, std::move(trap));
        return result;
    }
    if (run.signal) {
        result.outcome = TestOutcome::Failed;
        result.failure = failure(
            "R0002", "the test was terminated by signal " + std::to_string(run.signal), test.span);
        return result;
    }
    if (run.exit_code == 101) {
        std::string message = "the test trapped";
        std::istringstream lines(result.err);
        for (std::string line; std::getline(lines, line);) {
            if (auto at = line.find(": runtime error[R"); at != std::string::npos) {
                auto colon = line.find("]: ", at);
                message = colon == std::string::npos ? line : line.substr(colon + 3);
            }
        }
        remove_runtime_lines(result.err);
        settle_trap(result, test, failure("R0001", message, test.span));
        return result;
    }
    auto line = test.reports_result && run.exit_code == 102 ? take_last_line(result.err) : "";
    settle_return(result, test, static_cast<uint64_t>(run.exit_code), std::move(line));
    return result;
}
unsigned worker_count(unsigned jobs, size_t tests) {
    unsigned count = jobs ? jobs : std::thread::hardware_concurrency();
    count = std::clamp(count, 1u, 64u);
    return static_cast<unsigned>(std::min<size_t>(count, std::max<size_t>(tests, 1)));
}
std::string pad(const std::string& name, size_t width) {
    return name + std::string(width > name.size() ? width - name.size() : 0, ' ');
}
std::string duration_text(double milliseconds) {
    char buffer[32];
    if (milliseconds < 1000) {
        std::snprintf(buffer, sizeof buffer, "%.0f ms", milliseconds);
    } else {
        std::snprintf(buffer, sizeof buffer, "%.2f s", milliseconds / 1000);
    }
    return buffer;
}
std::string render(const Diagnostic& diagnostic, const Sources& sources, bool json) {
    Diagnostics single(16);
    single.emit(diagnostic);
    single.publish_warnings();
    if (!json) {
        return single.render_text(sources);
    }
    auto document = single.render_json(sources);
    while (!document.empty() && document.back() == '\n') {
        document.pop_back();
    }
    return document;
}
std::string capped(const std::string& text, size_t limit, bool& truncated) {
    truncated = text.size() > limit;
    return truncated ? text.substr(0, limit) : text;
}
const char* outcome_name(TestOutcome outcome) {
    return outcome == TestOutcome::Passed   ? "passed"
           : outcome == TestOutcome::Failed ? "failed"
                                            : "skipped";
}
}

bool TestRun::ok() const {
    return std::none_of(results.begin(), results.end(), [](const TestResult& result) {
        return result.outcome == TestOutcome::Failed;
    });
}
std::vector<size_t> select_tests(const mir::Module& module, const TestRunOptions& options) {
    std::vector<size_t> selected;
    for (size_t i = 0; i < module.tests.size(); ++i) {
        const auto& name = module.tests[i].name;
        bool matches =
            options.filters.empty() ||
            std::any_of(options.filters.begin(), options.filters.end(),
                        [&](const std::string& filter) {
                            return options.exact ? name == filter : contains(name, filter);
                        });
        if (matches) {
            selected.push_back(i);
        }
    }
    return selected;
}
std::optional<TestRun> run_tests(Compilation& c, const TestRunOptions& options,
                                 const std::function<void(const TestResult&)>& reported) {
    auto start = Clock::now();
    TestRun run;
    auto selected = select_tests(c.module, options);
    run.filtered_out = c.module.tests.size() - selected.size();
    std::vector<size_t> runnable;
    for (auto index : selected) {
        if (!c.module.tests[index].skip || options.include_skipped) {
            runnable.push_back(index);
        }
    }
    std::optional<TempDirectory> directory;
    std::unique_ptr<NativeBinary> binary;
    if (options.mode == TestMode::Native && !runnable.empty()) {
#ifndef YUGO_HAS_LLVM
        c.diagnostics.error(
            "E0300", {}, "this compiler was built without LLVM; run tests with --test --interpret");
        return std::nullopt;
#endif
        directory.emplace();
        auto build = options.build;
        build.output = directory->path() / "tests";
        // The scratch object stays readable for symbolizing failures.
        build.keep_object = true;
        auto built = build_executable(c, build);
        if (!built.success) {
            return std::nullopt;
        }
        if (!options.entitlements.empty() && !sign_test_binary(c, built.executable, options)) {
            return std::nullopt;
        }
        binary = std::make_unique<NativeBinary>();
        binary->executable = built.executable;
        binary->directory = directory->path();
        binary->dsymutil = options.build.dsymutil;
    } else if (options.mode == TestMode::Interpreter && !runnable.empty()) {
        Diagnostics verification;
        if (!mir::verify(c.module, verification)) {
            for (const auto& diagnostic : verification.all()) {
                c.diagnostics.emit(diagnostic);
            }
            return std::nullopt;
        }
    }
    std::vector<std::optional<TestResult>> results(selected.size());
    std::mutex mutex;
    std::condition_variable ready;
    std::atomic<size_t> next{0};
    auto work = [&](size_t position) {
        auto index = selected[position];
        const auto& test = c.module.tests[index];
        TestResult result;
        auto begin = Clock::now();
        if (test.skip && !options.include_skipped) {
            result.outcome = TestOutcome::Skipped;
        } else {
            try {
                result = options.mode == TestMode::Native
                             ? run_native_test(c, test, index, options, *binary)
                             : interpret_test(c, test, options);
            } catch (const std::exception& error) {
                result.outcome = TestOutcome::Failed;
                result.failure = failure(
                    "E0306", std::string("the test could not run: ") + error.what(), test.span);
            }
        }
        result.index = index;
        result.name = test.name;
        result.milliseconds = elapsed(begin);
        std::lock_guard lock(mutex);
        results[position] = std::move(result);
        ready.notify_all();
    };
    // A new binary's first execution is slow on some hosts (code signature assessment):
    // the first test runs alone so the others start from a warm image.
    if (binary && !selected.empty()) {
        work(next++);
    }
    std::vector<std::thread> workers;
    for (unsigned w = 0; w < worker_count(options.jobs, selected.size()); ++w) {
        workers.emplace_back([&] {
            for (size_t position; (position = next++) < selected.size();) {
                work(position);
            }
        });
    }
    for (size_t position = 0; position < selected.size(); ++position) {
        std::unique_lock lock(mutex);
        ready.wait(lock, [&] { return results[position].has_value(); });
        auto result = std::move(*results[position]);
        lock.unlock();
        if (reported) {
            reported(result);
        }
        run.results.push_back(std::move(result));
    }
    for (auto& worker : workers) {
        worker.join();
    }
    run.milliseconds = elapsed(start);
    return run;
}
int run_test_command(Compilation& c, const TestRunOptions& options, bool list, bool json,
                     std::ostream& out) {
    auto selected = select_tests(c.module, options);
    if (list) {
        if (json) {
            out << "{\"schemaVersion\":1,\"type\":\"list\",\"tests\":[";
            for (size_t i = 0; i < selected.size(); ++i) {
                const auto& test = c.module.tests[selected[i]];
                out << (i ? "," : "") << "{\"name\":" << json_quote(test.name)
                    << ",\"index\":" << selected[i];
                if (test.skip) {
                    out << ",\"skipReason\":" << json_quote(*test.skip);
                }
                out << '}';
            }
            out << "]}\n";
        } else {
            for (auto index : selected) {
                const auto& test = c.module.tests[index];
                out << test.name << (test.skip ? " (skipped: " + *test.skip + ")" : "") << '\n';
            }
        }
        return 0;
    }
    size_t width = 0;
    for (auto index : selected) {
        width = std::max(width, c.module.tests[index].name.size());
    }
    auto jobs = worker_count(options.jobs, selected.size());
    if (json) {
        out << "{\"schemaVersion\":1,\"type\":\"plan\",\"mode\":"
            << (options.mode == TestMode::Native ? "\"native\"" : "\"interpreter\"")
            << ",\"tests\":" << selected.size()
            << ",\"filteredOut\":" << c.module.tests.size() - selected.size()
            << ",\"jobs\":" << jobs << "}\n"
            << std::flush;
    } else {
        out << "running " << selected.size() << " test" << (selected.size() == 1 ? "" : "s") << '\n'
            << std::flush;
    }
    auto report = [&](const TestResult& result) {
        if (json) {
            const auto& test = c.module.tests[result.index];
            auto position = c.sources.position(test.span);
            out << "{\"type\":\"result\",\"index\":" << result.index
                << ",\"name\":" << json_quote(result.name)
                << ",\"outcome\":" << json_quote(outcome_name(result.outcome))
                << ",\"durationMs\":" << static_cast<uint64_t>(result.milliseconds)
                << ",\"location\":{\"file\":"
                << (test.span.file ? json_quote(c.sources.file(test.span.file).name) : "null")
                << ",\"begin\":" << test.span.begin << ",\"end\":" << test.span.end
                << ",\"line\":" << position.line << ",\"column\":" << position.column << '}';
            if (result.outcome == TestOutcome::Skipped && test.skip) {
                out << ",\"skipReason\":" << json_quote(*test.skip);
            }
            if (result.failure) {
                out << ",\"failure\":" << render(*result.failure, c.sources, true);
            }
            if (result.warning) {
                out << ",\"warning\":" << render(*result.warning, c.sources, true);
            }
            for (auto [key, text] : {std::pair{"stdout", &result.out}, {"stderr", &result.err}}) {
                if (!text->empty()) {
                    bool truncated = false;
                    out << ",\"" << key << "\":" << json_quote(capped(*text, 1 << 20, truncated));
                    if (truncated) {
                        out << ",\"" << key << "Truncated\":true";
                    }
                }
            }
            out << "}\n" << std::flush;
            return;
        }
        out << "test " << pad(result.name, width) << " ... ";
        if (result.outcome == TestOutcome::Skipped) {
            out << "skipped (" << *c.module.tests[result.index].skip << ")\n" << std::flush;
            return;
        }
        out << (result.outcome == TestOutcome::Passed ? "ok" : "FAILED") << " ("
            << duration_text(result.milliseconds) << ")"
            << (result.warning ? ", " + result.warning->message : "") << '\n'
            << std::flush;
    };
    auto run = run_tests(c, options, report);
    if (!run) {
        return 1;
    }
    size_t passed = 0, failed = 0, skipped = 0;
    for (const auto& result : run->results) {
        (result.outcome == TestOutcome::Passed   ? passed
         : result.outcome == TestOutcome::Failed ? failed
                                                 : skipped) += 1;
    }
    if (json) {
        out << "{\"type\":\"summary\",\"passed\":" << passed << ",\"failed\":" << failed
            << ",\"skipped\":" << skipped << ",\"filteredOut\":" << run->filtered_out
            << ",\"durationMs\":" << static_cast<uint64_t>(run->milliseconds)
            << ",\"ok\":" << (run->ok() ? "true" : "false") << "}\n";
    } else {
        bool warnings = false;
        for (const auto& result : run->results) {
            if (result.warning) {
                if (!warnings) {
                    out << "\nwarnings:\n";
                    warnings = true;
                }
                out << "--- " << result.name << " ---\n"
                    << render(*result.warning, c.sources, false);
            }
        }
        if (failed) {
            out << "\nfailures:\n";
            for (const auto& result : run->results) {
                if (result.outcome != TestOutcome::Failed) {
                    continue;
                }
                out << "--- " << result.name << " ---\n";
                if (result.failure) {
                    out << render(*result.failure, c.sources, false);
                }
                for (const auto* text : {&result.out, &result.err}) {
                    bool truncated = false;
                    auto shown = capped(*text, 64 << 10, truncated);
                    out << shown;
                    if (!shown.empty() && shown.back() != '\n') {
                        out << '\n';
                    }
                    if (truncated) {
                        out << "(output truncated)\n";
                    }
                }
            }
        }
        char total[32];
        std::snprintf(total, sizeof total, "%.2f s", run->milliseconds / 1000);
        out << "\ntest result: " << (run->ok() ? "ok" : "FAILED") << ". " << passed << " passed; "
            << failed << " failed; " << skipped << " skipped; " << run->filtered_out
            << " filtered out (" << total << ")\n";
    }
    return run->ok() ? 0 : 101;
}
}
