#include "debug_support.h"
#include "yugo/interpreter.h"
#include "yugo/json.h"

using namespace yugo;

namespace {
constexpr std::string_view ohrid_source = R"(func divide(_ lake: Int, _ depth: Int) -> Int {
    return lake / depth
}
func measure(_ depth: Int) -> Int {
    return divide(67, depth) + 1
}
func main() -> Int {
    return measure(0)
}
)";
#ifdef YUGO_HAS_LLVM
struct Crash {
    ProcessResult run;
    std::optional<CrashReport> report;
    std::string raw;
};
Crash crash(Compilation& c, const std::filesystem::path& directory, unsigned optimization,
            EnvironmentOverrides environment = {}) {
    // Every build gets a fresh path: relinking over an executable that just ran can
    // leave macOS with a stale code-signature cache entry, and the next launch is
    // killed with SIGKILL.
    static unsigned builds = 0;
    auto binary = debug_test::debug_binary(*&c, directory, DebugInfoLevel::Lines, optimization,
                                           "balkan" + std::to_string(++builds));
    auto path = directory / "report.json";
    std::filesystem::remove(path);
    environment.push_back({"YUGO_CRASH_REPORT", path.string()});
    Crash result;
    result.run = run_process({binary.string()}, 60, 1 << 20, environment);
    std::string error;
    if (auto text = read_file(path, error)) {
        result.raw = *text;
        result.report = read_crash_report(*text, error);
        INFO(error);
        REQUIRE(result.report);
        CHECK(symbolize_crash(*result.report, binary, {}, error));
        INFO(error);
        name_crash_frames(*result.report, c.module);
    }
    return result;
}
bool has_function(const CrashReport& report, std::string_view name) {
    for (const auto& frame : report.frames) {
        for (const auto& symbol : frame.symbols) {
            if (symbol.function == name) {
                return true;
            }
        }
    }
    return false;
}
#endif
}

TEST_CASE("interpreter traps carry a bounded backtrace", "[debugging][crash]") {
    auto c = debug_test::compile(std::string(ohrid_source), {}, "ohrid.yugo");
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    REQUIRE_FALSE(result.ok());
    CHECK(result.error == "division by zero");
    REQUIRE(result.backtrace.size() == 3);
    std::vector<std::string> names;
    for (const auto& frame : result.backtrace) {
        names.push_back(c->module.functions[frame.function.value].name);
    }
    CHECK(names == std::vector<std::string>{"Main.divide", "Main.measure", "Main.main"});
    CHECK(c->sources.position(result.backtrace[0].span).line == 2);
    CHECK(c->sources.position(result.backtrace[1].span).line == 5);
    CHECK(c->sources.position(result.backtrace[2].span).line == 8);
    CHECK(result.backtrace[0].span == result.trap_span);

    auto deep =
        debug_test::compile("func dive(_ depth: Int) -> Int {\n    return dive(depth + 1)\n}\n"
                            "func main() -> Int {\n    return dive(0)\n}\n");
    REQUIRE(deep->ok());
    auto overflow = mir::interpret(deep->module);
    CHECK(overflow.error == "interpreter call depth exceeded");
    CHECK(overflow.backtrace.size() == 64);
}
TEST_CASE("interpreter memory errors keep their location and frames", "[debugging][crash]") {
    auto c = debug_test::compile(R"(unsafe module
import raw
func peek(_ pointer: *mut Int) -> Int {
    return pointer.pointee
}
func main() -> Int {
    var slot = raw.uninit<Int>()
    return peek(raw.uninit_pointer<Int>(&slot))
}
)",
                                 {}, "kotor.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    REQUIRE_FALSE(result.ok());
    CHECK(result.error.find("uninitialized") != std::string::npos);
    REQUIRE(result.trap_span.file);
    CHECK(c->sources.position(result.trap_span).line == 4);
    REQUIRE(result.backtrace.size() == 2);
    CHECK(c->sources.position(result.backtrace[1].span).line == 8);
}
TEST_CASE("the interpret CLI renders called-from labels", "[debugging][crash]") {
    TempDirectory directory;
    auto source = directory.path() / "ohrid.yugo";
    std::string error;
    REQUIRE(write_file(source, std::string(ohrid_source), error));
    std::ostringstream out, err;
    std::vector<std::string> arguments{"--interpret", "--diagnostics=json", source.string()};
    CHECK(run_driver(arguments, out, err) == 101);
    auto parsed = json::parse(err.str());
    REQUIRE(parsed.value);
    const auto& diagnostic = parsed.value->find("diagnostics")->items().at(0);
    CHECK(diagnostic.string_field("code") == "R0001");
    const auto& labels = diagnostic.find("labels")->items();
    REQUIRE(labels.size() == 2);
    CHECK(labels[0].string_field("message") == "called from Main.measure");
    CHECK(labels[0].find("range")->integer_field("line") == 5);
    CHECK(labels[1].string_field("message") == "called from Main.main");
}
TEST_CASE("crash reports parse and reject malformed records", "[debugging][crash]") {
    std::string error;
    auto report = read_crash_report(
        R"({"schemaVersion":1,"kind":"yugo.crash","code":"R0002","message":"fatal signal SIGSEGV",)"
        R"("location":null,"signal":{"name":"SIGSEGV","number":11,"faultAddress":"0x43"},)"
        R"("thread":67,"image":{"path":"/tmp/nis","slide":"0x1000","identity":"ab"},)"
        R"("frames":[{"pc":"0x2000","kind":"fault"},{"pc":"0x3000","kind":"return"}],)"
        R"("truncated":true})",
        error);
    INFO(error);
    REQUIRE(report);
    CHECK(report->code == "R0002");
    CHECK(report->signal == "SIGSEGV");
    CHECK(report->fault == 0x43);
    CHECK(report->thread == 67);
    CHECK(report->slide == 0x1000);
    REQUIRE(report->frames.size() == 2);
    CHECK(report->frames[0].fault);
    CHECK_FALSE(report->frames[1].fault);
    CHECK(report->truncated);
    for (std::string_view bad :
         {"[]", R"({"schemaVersion":2,"kind":"yugo.crash","frames":[]})",
          R"({"schemaVersion":1,"kind":"other","frames":[]})",
          R"({"schemaVersion":1,"kind":"yugo.crash"})",
          R"({"schemaVersion":1,"kind":"yugo.crash","frames":[{"pc":"12"}]})"}) {
        INFO(bad);
        CHECK_FALSE(read_crash_report(bad, error));
    }
    Sources sources;
    auto text = crash_frames_text(*report);
    CHECK(text.find("#0 0x2000") != std::string::npos);
    CHECK(text.find("truncated") != std::string::npos);
    auto diagnostic = crash_diagnostic(*report, sources);
    CHECK(diagnostic.code == "R0002");
    CHECK(diagnostic.notes.front() == "signal SIGSEGV");
}
#ifdef YUGO_HAS_LLVM
TEST_CASE("native traps write symbolized crash reports at O0 and O2", "[debugging][crash]") {
    auto c = debug_test::compile(std::string(ohrid_source), {}, "ohrid.yugo");
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        INFO("O" << optimization);
        TempDirectory directory;
        auto result = crash(*c, directory.path(), optimization);
        CHECK(result.run.exit_code == 101);
        CHECK(result.run.err.find("ohrid.yugo:2:12: runtime error[R0001]: division by zero") !=
              std::string::npos);
        REQUIRE(result.report);
        CHECK(result.report->code == "R0001");
        CHECK(result.report->message == "division by zero");
        CHECK(result.report->file == "ohrid.yugo");
        CHECK(result.report->line == 2);
        CHECK(result.report->column == 12);
        CHECK(result.report->signal.empty());
        CHECK_FALSE(result.report->truncated);
        size_t symbols = 0;
        for (const auto& frame : result.report->frames) {
            symbols += frame.symbols.size();
        }
        CHECK(symbols >= 3);
        CHECK((has_function(*result.report, "Main.divide") ||
               has_function(*result.report, "divide")));
        CHECK(has_function(*result.report, "Main.main"));
        auto diagnostic = crash_diagnostic(*result.report, c->sources);
        CHECK(diagnostic.code == "R0001");
        REQUIRE(diagnostic.span.file);
        CHECK(c->sources.position(diagnostic.span).line == 2);
        CHECK_FALSE(diagnostic.labels.empty());
        if (optimization == 0) {
            REQUIRE(diagnostic.labels.size() >= 2);
            CHECK(c->sources.position(diagnostic.labels[0].span).line == 5);
            CHECK(diagnostic.labels[0].message == "called from Main.measure");
            CHECK(c->sources.position(diagnostic.labels[1].span).line == 8);
        }
    }
}
TEST_CASE("fatal signals and stack overflows are classified and reported", "[debugging][crash]") {
    auto wild = debug_test::compile(R"(unsafe module
import raw
import target
func probe(_ pointer: *mut Int) -> Int {
    return pointer.pointee
}
func main() -> Int {
    const if target.is_x86_64 {
        // Crossing the canonical-address boundary gives Linux a zero si_addr.
        return probe(raw.from_address<Int>(0x67_0000_0000))
    } else {
        var slot = raw.zeroed<Int>()
        let base = raw.uninit_pointer<Int>(&slot)
        return probe(raw.offset<Int>(base, by: 1 << 36))
    }
}
)",
                                    {}, "sarajevo.yugo");
    REQUIRE(wild->ok());
    TempDirectory directory;
    auto segv = crash(*wild, directory.path(), 0);
    CHECK(segv.run.signal == 11);
    CHECK(segv.run.err.find("runtime error[R0002]: fatal signal SIGSEGV at address 0x") !=
          std::string::npos);
    REQUIRE(segv.report);
    CHECK(segv.report->code == "R0002");
    CHECK(segv.report->signal == "SIGSEGV");
    CHECK(segv.report->fault != 0);
    REQUIRE_FALSE(segv.report->frames.empty());
    CHECK(segv.report->frames[0].fault);
    REQUIRE_FALSE(segv.report->frames[0].symbols.empty());
    CHECK(segv.report->frames[0].symbols[0].function == "Main.probe");
    CHECK(segv.report->frames[0].symbols[0].line == 5);

    auto deep = debug_test::compile(
        "func dive(_ depth: Int) -> Int {\n    let floor = [depth, depth, depth, depth]\n"
        "    return dive(depth + 1) + floor[0]\n}\nfunc main() -> Int {\n    return dive(0)\n}\n",
        {}, "ohrid.yugo");
    REQUIRE(deep->ok());
    auto overflow = crash(*deep, directory.path(), 0);
    INFO("signal " << overflow.run.signal << " exit " << overflow.run.exit_code << " timed out "
                   << overflow.run.timed_out << " error " << overflow.run.error << " stderr "
                   << overflow.run.err);
    CHECK(overflow.run.signal != 0);
    CHECK(overflow.run.err.find("runtime error[R0003]: stack overflow") != std::string::npos);
    REQUIRE(overflow.report);
    CHECK(overflow.report->code == "R0003");
    CHECK(overflow.report->frames.size() == 64);
    CHECK(crash_frames_text(*overflow.report).find("repeats") != std::string::npos);
    for (auto severity : {Severity::Error, Severity::Note}) {
        auto diagnostic = crash_diagnostic(*overflow.report, deep->sources, severity);
        CHECK(diagnostic.message == "stack overflow in Main.dive");
    }
    overflow.report->frames.front().symbols.clear();
    CHECK(crash_diagnostic(*overflow.report, deep->sources).message == "stack overflow");
}
TEST_CASE("YUGO_BACKTRACE prints raw frames and worker traps report their thread",
          "[debugging][crash]") {
    auto c = debug_test::compile(R"(import core
func work(_ depth: Int) -> Int {
    return 67 / depth
}
func main() -> Int {
    let worker = core.spawn(work, 0)
    return core.join(consume worker)
}
)",
                                 {}, "zagreb.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TempDirectory directory;
    auto result = crash(*c, directory.path(), 0, {{"YUGO_BACKTRACE", "1"}});
    CHECK(result.run.exit_code == 101);
    CHECK(result.run.err.find("note: backtrace (symbolize with `yugoc --symbolize`):") !=
          std::string::npos);
    CHECK(result.run.err.find("  #0 0x") != std::string::npos);
    CHECK(result.run.err.find("note: image ") != std::string::npos);
    REQUIRE(result.report);
    CHECK(result.report->line == 3);
    CHECK(has_function(*result.report, "Main.work"));
    CHECK_FALSE(has_function(*result.report, "Main.main"));
    auto quiet = crash(*c, directory.path(), 0, {{"YUGO_BACKTRACE", "0"}});
    CHECK(quiet.run.err.find("note: backtrace") == std::string::npos);
}
TEST_CASE("run and symbolize CLIs render crash reports", "[debugging][crash]") {
    TempDirectory directory;
    auto source = directory.path() / "ohrid.yugo";
    std::string error;
    REQUIRE(write_file(source, std::string(ohrid_source), error));
    {
        std::ostringstream out, err;
        std::vector<std::string> arguments{"--run", source.string()};
        CHECK(run_driver(arguments, out, err) == 101);
        CHECK(err.str().find("note[R0001]: backtrace of the runtime failure") != std::string::npos);
        CHECK(err.str().find("note: called from Main.measure") != std::string::npos);
        CHECK(err.str().find("frame #0 Main.divide") != std::string::npos);
    }
    {
        std::ostringstream out, err;
        std::vector<std::string> arguments{"--run", "--diagnostics=json", source.string()};
        CHECK(run_driver(arguments, out, err) == 101);
        auto parsed = json::parse(err.str());
        REQUIRE(parsed.value);
        const auto& diagnostic = parsed.value->find("diagnostics")->items().at(0);
        CHECK(diagnostic.string_field("code") == "R0001");
        CHECK(diagnostic.string_field("message") == "division by zero");
        CHECK(diagnostic.find("range")->integer_field("line") == 2);
        CHECK(diagnostic.find("labels")->items().size() >= 2);
    }
    auto c = debug_test::compile(std::string(ohrid_source), {}, source.string());
    REQUIRE(c->ok());
    auto binary = debug_test::debug_binary(*c, directory.path());
    auto report = directory.path() / "ohrid.json";
    run_process({binary.string()}, 60, 1 << 20, {{"YUGO_CRASH_REPORT", report.string()}});
    {
        std::ostringstream out, err;
        std::vector<std::string> arguments{"--symbolize", report.string()};
        CHECK(run_driver(arguments, out, err) == 0);
        INFO(err.str());
        CHECK(out.str().find("R0001: division by zero at " + source.string() + ":2:12") !=
              std::string::npos);
        CHECK(out.str().find("ohrid.yugo:5:") != std::string::npos);
    }
    {
        std::ostringstream out, err;
        std::vector<std::string> arguments{"--symbolize", (directory.path() / "missing").string()};
        CHECK(run_driver(arguments, out, err) == 1);
        CHECK(err.str().find("E0002") != std::string::npos);
    }
}
#endif
TEST_CASE("failed scalar assertions report both operands", "[debugging][crash]") {
    struct Case {
        std::string declarations, condition, message;
    };
    std::vector<Case> cases = {
        {"let first = 8 * 8", "first == 67", "first == 67 (left: 64, right: 67)"},
        {"let debt = -3", "debt > 0", "debt > 0 (left: -3, right: 0)"},
        {"let count: UInt = 67", "count < 7", "count < 7 (left: 67, right: 7)"},
        {"let open = false", "open == true", "open == true (left: false, right: true)"},
        {"let letter: Char = 'ş'", "letter != 'ş'", "letter != 'ş' (left: 'ş', right: 'ş')"},
        {"let ratio = 0.5", "ratio >= 6.7", "ratio >= 6.7 (left: 0.5, right: 6.7000000000000002)"},
        {"let narrow: f32 = 0.5", "narrow == 0.25", "narrow == 0.25 (left: 0.5, right: 0.25)"},
    };
    for (const auto& [declarations, condition, message] : cases) {
        auto source = "func main() -> Int {\n    " + declarations + "\n    assert(" + condition +
                      ")\n    return 0\n}\n";
        INFO(source);
        auto c = debug_test::compile(source, {}, "edirne.yugo");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto interpreted = mir::interpret(c->module);
        CHECK(interpreted.error == "assertion failed: " + message);
        CHECK(c->sources.position(interpreted.trap_span).line == 3);
#ifdef YUGO_HAS_LLVM
        TempDirectory directory;
        for (unsigned optimization : {0u, 2u}) {
            auto binary =
                debug_test::debug_binary(*c, directory.path(), DebugInfoLevel::None, optimization,
                                         "edirne" + std::to_string(optimization));
            auto run = run_process({binary.string()}, 60);
            CHECK(run.exit_code == 101);
            CHECK(run.err ==
                  "edirne.yugo:3:5: runtime error[R0001]: assertion failed: " + message + "\n");
        }
#endif
    }
    auto c = debug_test::compile("func main() -> Int {\n    let flag = false\n    assert(flag)\n"
                                 "    return 0\n}\n",
                                 {}, "edirne.yugo");
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).error == "assertion failed");
}
