#include "debug_support.h"
#include "yugo/debug.h"
#include <sstream>

using namespace yugo;
using namespace yugo::debug;

namespace {
constexpr std::string_view kapadokya_source = R"(import core
import debug
func balloon(_ count: Int) -> Int {
    var height = 0
    for flight in 0..<count {
        debug.trace("kapadokya")
        height += flight
    }
    return height
}
@trace
func landing(_ height: Int) -> Int {
    return height + 61
}
func main() -> Int {
    let basket = core.shared(3)
    return landing(balloon(basket.pointee + 1)) - 67
}
)";
std::vector<json::Value> lines(const std::string& text) {
    std::vector<json::Value> result;
    std::istringstream input(text);
    for (std::string line; std::getline(input, line);) {
        auto parsed = json::parse(line);
        INFO(line);
        REQUIRE(parsed.value);
        result.push_back(std::move(*parsed.value));
    }
    return result;
}
size_t count(const std::vector<json::Value>& events, std::string_view kind,
             std::string_view function = {}) {
    size_t result = 0;
    for (const auto& event : events) {
        if (event.string_field("event") == kind &&
            (function.empty() || event.string_field("function") == function ||
             event.string_field("name") == function)) {
            ++result;
        }
    }
    return result;
}
std::string interpreter_log(const Compilation& compilation) {
    std::string log = "{\"event\":\"begin\",\"kind\":\"yugo.trace\",\"schemaVersion\":1,"
                      "\"clock\":\"steps\",\"target\":\"interpreter\"}\n";
    TraceOptions options;
    trace(compilation, options, [&](const json::Value& event) { log += event.dump() + "\n"; });
    return log;
}
}

TEST_CASE("interpreter traces carry marks and convert to timelines and summaries",
          "[debugging][trace]") {
    auto compilation = debug_test::compile(std::string(kapadokya_source), {}, "kapadokya.yugo");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto log = interpreter_log(*compilation);
    auto events = lines(log);
    CHECK(count(events, "mark", "kapadokya") == 4);
    CHECK(count(events, "enter", "Main.balloon") == 1);
    CHECK(count(events, "exit", "Main.landing") == 1);

    std::istringstream summary_input(log);
    std::ostringstream summary_output;
    std::string error;
    REQUIRE(convert_trace(summary_input, TraceFormat::Summary, summary_output, error));
    auto summary = json::parse(summary_output.str());
    REQUIRE(summary.value);
    CHECK(summary.value->string_field("kind") == "yugo.trace.summary");
    CHECK(summary.value->string_field("clock") == "steps");
    CHECK(summary.value->find("marks")->integer_field("kapadokya") == 4);
    bool found = false;
    for (const auto& function : summary.value->find("functions")->items()) {
        if (function.string_field("function") == "Main.balloon") {
            found = true;
            CHECK(function.integer_field("calls") == 1);
            CHECK(function.find("self")->number() > 0);
            CHECK(function.find("total")->number() >= function.find("self")->number());
        }
    }
    CHECK(found);

    std::istringstream perfetto_input(log);
    std::ostringstream perfetto_output;
    REQUIRE(convert_trace(perfetto_input, TraceFormat::Perfetto, perfetto_output, error));
    auto timeline = json::parse(perfetto_output.str(), {.bytes = 16 << 20, .depth = 64});
    INFO(timeline.error);
    REQUIRE(timeline.value);
    size_t begins = 0, ends = 0, instants = 0;
    for (const auto& event : timeline.value->find("traceEvents")->items()) {
        auto phase = event.string_field("ph");
        begins += phase == "B";
        ends += phase == "E";
        instants += phase == "i";
    }
    CHECK(begins == ends);
    CHECK(begins >= 3);
    CHECK(instants == 4);
}

TEST_CASE("trace conversion rejects malformed logs and repairs truncated ones",
          "[debugging][trace]") {
    std::string error;
    std::ostringstream output;
    std::istringstream empty("");
    CHECK_FALSE(convert_trace(empty, TraceFormat::Summary, output, error));
    CHECK(error == "the log is empty");
    std::istringstream headless("{\"event\":\"enter\",\"function\":\"Main.main\",\"time\":1}\n");
    CHECK_FALSE(convert_trace(headless, TraceFormat::Summary, output, error));
    CHECK(error == "line 1: the log has no begin record");
    std::istringstream foreign("{\"event\":\"begin\",\"kind\":\"other\",\"schemaVersion\":1}\n");
    CHECK_FALSE(convert_trace(foreign, TraceFormat::Summary, output, error));
    CHECK(error.find("not a yugo.trace v1 log") != std::string::npos);
    std::istringstream broken(
        "{\"event\":\"begin\",\"kind\":\"yugo.trace\",\"schemaVersion\":1}\n{");
    CHECK_FALSE(convert_trace(broken, TraceFormat::Summary, output, error));
    CHECK(error.starts_with("line 2:"));
    std::istringstream wrapped(
        "{\"event\":\"begin\",\"kind\":\"yugo.trace\",\"schemaVersion\":1,\"clock\":\"ns\"}\n"
        "{\"event\":\"exit\",\"function\":\"Main.lost\",\"thread\":0,\"time\":5}\n"
        "{\"event\":\"enter\",\"function\":\"Main.ohrid\",\"thread\":1,\"time\":10}\n"
        "{\"event\":\"end\",\"reason\":\"trap\",\"exitCode\":101,\"time\":77}\n");
    std::ostringstream summary;
    REQUIRE(convert_trace(wrapped, TraceFormat::Summary, summary, error));
    auto document = json::parse(summary.str());
    REQUIRE(document.value);
    const auto& functions = document.value->find("functions")->items();
    REQUIRE(functions.size() == 1);
    CHECK(functions[0].string_field("function") == "Main.ohrid");
    CHECK(functions[0].find("total")->number() == 67);
}

#ifdef YUGO_HAS_LLVM
namespace {
struct NativeTrace {
    ProcessResult run;
    std::vector<json::Value> events;
    bool written = false;
};
NativeTrace native_trace(std::string_view source, bool functions, bool counters,
                         unsigned optimization) {
    CompileOptions options;
    options.target.runtime = counters ? RuntimeFlavor::Instrumented : RuntimeFlavor::Native;
    auto compilation = debug_test::compile(std::string(source), options, "kapadokya.yugo");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    TempDirectory directory;
    BuildOptions build;
    build.output = directory.path() / "kapadokya";
    build.backend.optimization = optimization;
    build.backend.instrument_functions = functions;
    auto built = build_executable(*compilation, build);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(built.success);
    auto log = directory.path() / "trace.jsonl";
    NativeTrace result;
    result.run =
        run_process({built.executable.string()}, 60, 1 << 20, {{"YUGO_TRACE", log.string()}});
    std::string error;
    if (auto text = read_file(log, error)) {
        result.written = true;
        result.events = lines(*text);
    }
    return result;
}
}

TEST_CASE("instrumented native programs write traces and runtime counters", "[debugging][trace]") {
    for (unsigned optimization : {0u, 2u}) {
        INFO("O" << optimization);
        auto traced = native_trace(kapadokya_source, true, true, optimization);
        CHECK(traced.run.exit_code == 0);
        REQUIRE(traced.written);
        REQUIRE(traced.events.size() > 4);
        CHECK(traced.events.front().string_field("kind") == "yugo.trace");
        CHECK(traced.events.front().string_field("target") == "native");
        CHECK(traced.events.back().string_field("event") == "end");
        CHECK(traced.events.back().integer_field("exitCode") == 0);
        CHECK(count(traced.events, "enter", "Main.balloon") == 1);
        CHECK(count(traced.events, "exit", "Main.balloon") == 1);
        CHECK(count(traced.events, "enter", "Main.main") == 1);
        CHECK(count(traced.events, "mark", "kapadokya") == 4);
        std::map<std::string, int64_t> counters;
        for (const auto& event : traced.events) {
            if (event.string_field("event") == "counter") {
                counters[std::string(*event.string_field("name"))] = *event.integer_field("value");
            }
        }
        CHECK(counters["allocations"] >= 1);
        CHECK(counters["allocations"] == counters["deallocations"]);
        CHECK(counters["sharedReleases"] >= 1);
        CHECK(count(traced.events, "leaks") == 0);
    }
    auto marked = native_trace(kapadokya_source, false, false, 0);
    REQUIRE(marked.written);
    CHECK(count(marked.events, "enter", "Main.landing") == 1);
    CHECK(count(marked.events, "enter", "Main.balloon") == 0);
    CHECK(count(marked.events, "enter", "Main.main") == 0);
    CHECK(count(marked.events, "mark", "kapadokya") == 4);
    CHECK(count(marked.events, "counter") == 0);
    auto plain = native_trace("func main() -> Int {\n    return 67\n}\n", false, false, 0);
    CHECK(plain.run.exit_code == 67);
    CHECK_FALSE(plain.written);
}

TEST_CASE("native traces end at traps and report leaked allocations", "[debugging][trace]") {
    auto trapped = native_trace(R"(func divide(_ lake: Int, _ depth: Int) -> Int {
    return lake / depth
}
func main() -> Int {
    return divide(67, 0)
}
)",
                                true, false, 0);
    CHECK(trapped.run.exit_code == 101);
    REQUIRE(trapped.written);
    CHECK(count(trapped.events, "enter", "Main.divide") == 1);
    CHECK(count(trapped.events, "exit", "Main.divide") == 0);
    CHECK(trapped.events.back().string_field("reason") == "trap");
    CHECK(trapped.events.back().string_field("message") == "division by zero");
    auto leaked = native_trace(R"(import core
struct Halka {
    let next: Kutu<Optional<Shared<Halka>>>
}
func main() -> Int {
    let arch = core.shared(Halka(next: core.kutu<Optional<Shared<Halka>>>(.none)))
    let writer = core.write_kutu(arch.pointee.next)
    writer.pointee = .some(arch)
    drop(writer)
    return 67
}
)",
                               false, true, 0);
    CHECK(leaked.run.exit_code == 67);
    REQUIRE(leaked.written);
    REQUIRE(count(leaked.events, "leaks") == 1);
    for (const auto& event : leaked.events) {
        if (event.string_field("event") == "leaks") {
            CHECK(event.string_field("code") == "R0008");
            CHECK(event.integer_field("live") >= 2);
        }
    }
}
#endif
#ifdef YUGO_HAS_LLVM
TEST_CASE("debug.dump writes values through static reflection", "[debugging][trace]") {
    auto c = debug_test::compile(R"(import debug
struct Pazar: Reflectable {
    let stalls: Int
    let open: Bool
    let small: u8
    let pair: (Int, Bool)
}
struct Kapali {
    let stalls: Int
}
func main() -> Int {
    let pazar = Pazar(stalls: 67, open: true, small: 7, pair: (-1, false))
    debug.dump(pazar)
    let kapali = Kapali(stalls: 1)
    debug.dump(kapali)
    let label: StaticString = "bursa"
    debug.dump(label)
    return 0
}
)",
                                 {}, "pazar.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TempDirectory directory;
    for (unsigned optimization : {0u, 2u}) {
        auto binary =
            debug_test::debug_binary(*c, directory.path(), DebugInfoLevel::None, optimization,
                                     "pazar" + std::to_string(optimization));
        auto run = run_process({binary.string()}, 60);
        CHECK(run.exit_code == 0);
        CHECK(run.err == "Main.Pazar { stalls: 67, open: true, small: 7, pair: (-1, false) }\n"
                         "<Main.Kapali>\n\"bursa\"\n");
    }
}
#endif
