#include "debug_support.h"
#include "yugo/debug.h"
#include <set>

using namespace yugo;
using namespace yugo::debug;

namespace {
constexpr std::string_view sofra_source = R"(import core
enum Kahve {
    case turkish(Int)
    case bosnian
}
struct Sofra {
    let dishes: Int
    let name: StaticString
}
func serve(_ count: Int) -> Int {
    var total = 0
    for plate in 0..<count {
        total += plate
    }
    return total
}
func main() -> Int {
    let shared = core.shared(Sofra(dishes: 3, name: "mostar"))
    let weak = core.downgrade(shared)
    let order = Kahve.turkish(5)
    let result: Result<Int, StaticString> = .err("prazno")
    let letter: Char = 'ç'
    let tuple = (1, "kotor")
    let array = [4, 5, 6]
    var buffer = core.buffer<Int>(capacity: 4)
    buffer.append(60)
    buffer.append(7)
    let kutu = core.kutu(67)
    let total = serve(4)
    return total + 61
}
)";
LaunchOptions options_for(std::string_view source, std::string name = "sofra.yugo") {
    LaunchOptions options;
    options.inputs.push_back({std::move(name), std::string(source)});
    options.compile.require_main = true;
    options.compile.load_module = debug_test::example_library;
    return options;
}
struct Driver {
    std::string output, log;
    std::vector<StopInfo> stops;
    std::optional<ExitInfo> exit;
    std::mutex mutex;
    Session session;
    Driver()
        : session(SessionEvents{[this](const StopInfo& stop) {
                                    std::lock_guard lock(mutex);
                                    stops.push_back(stop);
                                },
                                [this](std::string_view text) {
                                    std::lock_guard lock(mutex);
                                    output += text;
                                },
                                [this](const ExitInfo& info) {
                                    std::lock_guard lock(mutex);
                                    exit = info;
                                },
                                [this](std::string_view text) {
                                    std::lock_guard lock(mutex);
                                    log += text;
                                }}) {}
    StopInfo stop() {
        REQUIRE(session.wait());
        auto current = session.last_stop();
        INFO((session.exit_info() ? session.exit_info()->error : std::string()));
        REQUIRE(current);
        return *current;
    }
    StopInfo launch(LaunchOptions options) {
        options.stop_on_entry = true;
        bool launched = session.launch(std::move(options));
        auto compilation = session.compilation();
        INFO((compilation ? compilation->diagnostics.render_text(compilation->sources) : ""));
        REQUIRE(launched);
        return stop();
    }
    std::string value(const StopInfo& stop, std::string_view path) {
        std::string error;
        auto rendered = session.evaluate(stop.frame.id, path, 0, error);
        INFO(path << ": " << error);
        REQUIRE(rendered);
        return rendered->value;
    }
    std::map<std::string, std::string> locals(const StopInfo& stop) {
        std::string error;
        auto values = session.locals(stop.frame.id, 0, error);
        INFO(error);
        REQUIRE(values);
        std::map<std::string, std::string> result;
        for (const auto& value : *values) {
            result[value.name] = value.value;
        }
        return result;
    }
    void resume() {
        std::string error;
        INFO(error);
        REQUIRE(session.resume(error));
    }
};
} // namespace

TEST_CASE("sessions stop at breakpoints and render ownership-aware values",
          "[debugging][debugger]") {
    Driver driver;
    auto entry = driver.launch(options_for(sofra_source));
    CHECK(entry.reason == StopReason::Entry);
    CHECK(entry.frame.name == "Main.main");
    CHECK(entry.frame.line == 18);
    auto set = driver.session.set_breakpoints("sofra.yugo", {{29}});
    REQUIRE(set.size() == 1);
    CHECK(set[0].verified);
    CHECK(set[0].line == 29);
    driver.resume();
    auto stop = driver.stop();
    CHECK(stop.reason == StopReason::Breakpoint);
    CHECK(stop.breakpoints == std::vector<uint32_t>{set[0].id});
    CHECK(stop.frame.line == 29);
    auto locals = driver.locals(stop);
    CHECK(locals["shared"] ==
          "Shared(strong: 1, weak: 2) Main.Sofra { dishes: 3, name: \"mostar\" }");
    CHECK(locals["weak"] == "Weak(strong: 1, weak: 2) Main.Sofra { dishes: 3, name: \"mostar\" }");
    CHECK(locals["order"] == ".turkish(5)");
    CHECK(locals["result"] == ".err(\"prazno\")");
    CHECK(locals["letter"] == "'ç'");
    CHECK(locals["tuple"] == "(1, \"kotor\")");
    CHECK(locals["array"] == "[4, 5, 6]");
    CHECK(locals["buffer"] ==
          "core.Buffer<i64> { storage_: Storage(count: 2, capacity: 4) [60, 7] }");
    CHECK(locals["kutu"] == "Kutu(unborrowed) 67");
    CHECK(locals["total"] == "<not live>");
    CHECK(driver.value(stop, "shared.name") == "\"mostar\"");
    CHECK(driver.value(stop, "shared.value.dishes") == "3");
    CHECK(driver.value(stop, "shared.strong") == "1");
    CHECK(driver.value(stop, "weak.*.name") == "\"mostar\"");
    CHECK(driver.value(stop, "buffer.storage_[1]") == "7");
    CHECK(driver.value(stop, "array[2]") == "6");
    CHECK(driver.value(stop, "order[0]") == "5");
    CHECK(driver.value(stop, "tuple.1") == "\"kotor\"");
    std::string error;
    CHECK_FALSE(driver.session.evaluate(stop.frame.id, "array[9]", 0, error));
    CHECK(error.find("out of range") != std::string::npos);
    CHECK_FALSE(driver.session.evaluate(stop.frame.id, "shared.chef", 0, error));
    CHECK(error == "no field 'chef'");
    CHECK_FALSE(driver.session.evaluate(stop.frame.id, "bosnia", 0, error));
    CHECK(error.find("no variable named 'bosnia'") != std::string::npos);
    CHECK_FALSE(driver.session.evaluate(stop.frame.id + (1ull << 24), "array", 0, error));
    CHECK(error.find("earlier stop") != std::string::npos);
    auto rendered = driver.session.evaluate(stop.frame.id, "shared", 2, error);
    REQUIRE(rendered);
    REQUIRE(rendered->children.size() == 3);
    CHECK(rendered->children[2].path == "shared.value");
    CHECK(rendered->children[2].children[1].path == "shared.value.name");
    driver.resume();
    REQUIRE(driver.session.wait());
    REQUIRE(driver.session.exit_info());
    CHECK(driver.session.exit_info()->code == 67);
    CHECK(driver.session.exit_info()->error.empty());
}
TEST_CASE("stepping moves by statement into, over and out of calls", "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(sofra_source));
    driver.session.set_breakpoints("sofra.yugo", {{29}});
    driver.resume();
    auto at_call = driver.stop();
    std::string error;
    REQUIRE(driver.session.step_in(0, error));
    auto inside = driver.stop();
    CHECK(inside.reason == StopReason::Step);
    CHECK(inside.frame.name == "Main.serve");
    CHECK(inside.frame.line == 11);
    REQUIRE(driver.session.step_over(0, error));
    auto loop = driver.stop();
    CHECK(loop.frame.line == 12);
    REQUIRE(driver.session.step_over(0, error));
    CHECK(driver.stop().frame.line == 13);
    CHECK(driver.value(driver.stop(), "plate") == "0");
    REQUIRE(driver.session.step_out(0, error));
    auto back_in_main = driver.stop();
    CHECK(back_in_main.frame.name == "Main.main");
    CHECK(back_in_main.frame.line == 29);
    REQUIRE(driver.session.step_over(0, error));
    auto after = driver.stop();
    CHECK(after.frame.line == 30);
    CHECK(driver.value(after, "total") == "6");
    CHECK(at_call.time < inside.time);
}
TEST_CASE("conditions, hit counts and logpoints control breakpoints", "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(sofra_source));
    SourceBreakpoint conditional{13, "plate == 2", "", ""};
    SourceBreakpoint logging{14, "", "", "plate={plate} total={total}"};
    auto set = driver.session.set_breakpoints("sofra.yugo", {conditional, logging});
    REQUIRE(set.size() == 2);
    CHECK(set[1].verified);
    CHECK(set[1].line == 15);
    driver.resume();
    auto stop = driver.stop();
    CHECK(stop.reason == StopReason::Breakpoint);
    CHECK(driver.value(stop, "plate") == "2");
    CHECK(driver.value(stop, "total") == "1");
    auto rejected = driver.session.set_breakpoints("sofra.yugo", {{13, "plate ==", "", ""}});
    CHECK_FALSE(rejected[0].verified);
    CHECK(rejected[0].message.find("invalid condition") != std::string::npos);
    driver.session.set_breakpoints("sofra.yugo", {{13, "", ">=1", ""}});
    driver.resume();
    auto counted = driver.stop();
    CHECK(driver.value(counted, "plate") == "3");
    auto missing = driver.session.set_breakpoints("ohrid.yugo", {{2}});
    CHECK_FALSE(missing[0].verified);
    CHECK(missing[0].message == "the file is not part of this program");
    auto beyond = driver.session.set_breakpoints("sofra.yugo", {{400}});
    CHECK_FALSE(beyond[0].verified);
}
TEST_CASE("logpoints report without stopping", "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(sofra_source));
    driver.session.set_breakpoints("sofra.yugo", {{13, "", "", "plate={plate} total={total}"}});
    driver.resume();
    REQUIRE(driver.session.wait());
    REQUIRE(driver.session.exit_info());
    CHECK(driver.session.exit_info()->code == 67);
    CHECK(driver.log == "plate=0 total=0\nplate=1 total=0\nplate=2 total=1\nplate=3 total=3\n");
}
TEST_CASE("function breakpoints and watches stop at entries and changes", "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(sofra_source));
    auto set = driver.session.set_function_breakpoints({"serve", "Main.missing"});
    REQUIRE(set.size() == 2);
    CHECK(set[0].verified);
    CHECK_FALSE(set[1].verified);
    driver.resume();
    auto entry = driver.stop();
    CHECK(entry.reason == StopReason::FunctionBreakpoint);
    CHECK(entry.frame.name == "Main.serve");
    driver.session.set_function_breakpoints({});
    std::string error;
    REQUIRE(driver.session.step_over(0, error));
    driver.stop();
    REQUIRE(driver.session.set_watches({"total"}, error));
    driver.resume();
    auto changed = driver.stop();
    CHECK(changed.reason == StopReason::Watch);
    CHECK(changed.text == "total changed from 0 to 1");
    driver.resume();
    CHECK(driver.stop().text == "total changed from 1 to 3");
    CHECK_FALSE(driver.session.set_watches({"total["}, error));
}
TEST_CASE("reverse execution replays deterministically to earlier positions",
          "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(sofra_source));
    driver.session.set_breakpoints("sofra.yugo", {{13}});
    driver.resume();
    auto first = driver.stop();
    driver.resume();
    auto second = driver.stop();
    CHECK(driver.value(second, "plate") == "1");
    std::string error;
    REQUIRE(driver.session.step_back(0, error));
    auto previous = driver.stop();
    CHECK(previous.frame.line == 12);
    CHECK(previous.time < second.time);
    CHECK(driver.value(previous, "plate") == "0");
    REQUIRE(driver.session.reverse_continue(error));
    auto hit = driver.stop();
    CHECK(hit.reason == StopReason::Breakpoint);
    CHECK(hit.time == first.time);
    CHECK(driver.value(hit, "plate") == "0");
    REQUIRE(driver.session.go_to_time(second.time, error));
    auto again = driver.stop();
    CHECK(again.time == second.time);
    CHECK(again.frame.line == 13);
    CHECK(driver.value(again, "plate") == "1");
    driver.session.set_breakpoints("sofra.yugo", {});
    driver.resume();
    REQUIRE(driver.session.wait());
    CHECK(driver.session.exit_info()->code == 67);
    CHECK(driver.output.empty());
    Driver replay;
    replay.launch(options_for(sofra_source));
    replay.session.set_breakpoints("sofra.yugo", {{13}});
    replay.resume();
    CHECK(replay.stop().time == first.time);
}
TEST_CASE("traps and debug breakpoints stop with the failing frame intact",
          "[debugging][debugger]") {
    Driver driver;
    auto entry = driver.launch(options_for(R"(import debug
func divide(_ lake: Int, _ depth: Int) -> Int {
    debug.breakpoint()
    return lake / depth
}
func main() -> Int {
    print(66)
    return divide(67, 0)
}
)",
                                           "ohrid.yugo"));
    driver.resume();
    auto pause = driver.stop();
    CHECK(pause.reason == StopReason::DebugBreak);
    CHECK(pause.frame.name == "Main.divide");
    driver.resume();
    auto trap = driver.stop();
    CHECK(trap.reason == StopReason::Trap);
    CHECK(trap.text == "division by zero");
    CHECK(trap.frame.line == 4);
    CHECK(driver.value(trap, "depth") == "0");
    std::string error;
    auto stack = driver.session.stack(0, 0, 10, error);
    REQUIRE(stack);
    REQUIRE(stack->size() == 2);
    CHECK((*stack)[1].name == "Main.main");
    CHECK((*stack)[1].line == 8);
    driver.resume();
    REQUIRE(driver.session.wait());
    REQUIRE(driver.session.exit_info());
    CHECK(driver.session.exit_info()->error == "division by zero");
    CHECK(driver.output == "66\n");
    CHECK(entry.time == 0);
}
TEST_CASE("the flight recorder keeps the latest statements of a failing thread",
          "[debugging][debugger]") {
    auto compilation = debug_test::compile(R"(import core
func tally(_ count: Int) -> Int {
    var bazaar = 0
    for stall in 0..<count {
        bazaar += stall
    }
    return bazaar
}
func main() -> Int {
    let sum = tally(67)
    let zero = sum - sum
    return sum / zero
}
)",
                                           {}, "carsija.yugo");
    REQUIRE(compilation);
    REQUIRE_FALSE(compilation->diagnostics.has_errors());
    const auto& sources = compilation->sources;
    auto line = [&](SourceSpan span) { return sources.position(span).line; };
    mir::InterpretOptions options;
    options.history = 8;
    auto run = mir::interpret(compilation->module, options);
    CHECK(run.error == "division by zero");
    REQUIRE(run.history.size() == 8);
    CHECK(line(run.history.back().span) == 12);
    CHECK(line(run.history[run.history.size() - 2].span) == 11);
    CHECK(line(run.history[run.history.size() - 3].span) == 10);
    CHECK(debug_test::find_function(compilation->module, "Main.tally") ==
          &compilation->module.functions[run.history[run.history.size() - 5].function.value]);
    options.history = 0;
    CHECK(mir::interpret(compilation->module, options).history.empty());
    options.history = 100000;
    CHECK(mir::interpret(compilation->module, options).history.size() < 4097);
}
TEST_CASE("dead locals say where they were moved or dropped", "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(R"(import core
func keep(_ value: Unique<Int>) -> Int {
    return value.pointee
}
func main() -> Int {
    let cevapi = core.unique(67)
    let burek = core.unique(3)
    let kept = keep(consume cevapi)
    drop(burek)
    return kept - 67
}
)",
                              "bascarsija.yugo"));
    driver.session.set_breakpoints("bascarsija.yugo", {{10}});
    driver.resume();
    auto stop = driver.stop();
    REQUIRE(stop.frame.line == 10);
    auto locals = driver.locals(stop);
    CHECK(locals["kept"] == "67");
    CHECK(locals["cevapi"].starts_with("<moved at bascarsija.yugo:8:"));
    CHECK(locals["burek"].starts_with("<dropped at bascarsija.yugo:9:"));
    std::string error;
    auto values = driver.session.locals(stop.frame.id, 0, error);
    REQUIRE(values);
    for (const auto& value : *values) {
        if (value.name == "cevapi") {
            CHECK(value.problem.starts_with("moved at"));
        }
    }
}
TEST_CASE("exits report owners that were never released (R0008)", "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(R"(import core
import sync
struct Halka {
    let next: Kutu<Optional<sync.Shared<Halka>>>
}
func mostar_bridge() {
    let arch = sync.shared(Halka(next: core.kutu<Optional<sync.Shared<Halka>>>(.none)))
    let writer = core.write_kutu(arch.pointee.next)
    writer.pointee = .some(arch)
    drop(writer)
}
let global_bridge: sync.Shared<Int> = sync.shared(67)
func main() -> Int {
    mostar_bridge()
    let released = sync.shared(66)
    return released.pointee + global_bridge.pointee - 133
}
)",
                              "mostar.yugo"));
    driver.resume();
    REQUIRE(driver.session.wait());
    auto exit = driver.session.exit_info();
    REQUIRE(exit);
    CHECK(exit->error.empty());
    CHECK(exit->code == 0);
    CHECK(exit->leak_count == 2);
    REQUIRE(exit->leaks.size() == 2);
    std::set<std::string> types;
    for (const auto& owner : exit->leaks) {
        types.insert(owner.type);
        REQUIRE(owner.allocated.size() >= 2);
        auto caller = driver.session.describe(owner.allocated[1]);
        CHECK(caller.name == "Main.mostar_bridge");
        CHECK(caller.line == 7);
        CHECK(owner.strong == 1);
    }
    CHECK(types == std::set<std::string>{"sync.Shared<Main.Halka>",
                                         "Kutu<Optional<sync.Shared<Main.Halka>>>"});
    auto text = leak_text(*exit, driver.session);
    CHECK(text.starts_with("warning[R0008]: 2 owners were never released"));
    CHECK(text.find("called from Main.mostar_bridge at mostar.yugo:7:") != std::string::npos);
    auto document = exit_json(*exit, driver.session);
    REQUIRE(document.find("leaks"));
    CHECK(document.find("leaks")->string_field("code") == "R0008");
}
TEST_CASE("interpreter threads are listed and inspected separately", "[debugging][debugger]") {
    Driver driver;
    driver.launch(options_for(R"(import core
func work(_ seed: Int) -> Int {
    let doubled = seed * 2
    return doubled + 1
}
func main() -> Int {
    let worker = core.spawn(work, 33)
    return core.join(consume worker)
}
)",
                              "zagreb.yugo"));
    driver.session.set_breakpoints("zagreb.yugo", {{4}});
    driver.resume();
    auto stop = driver.stop();
    CHECK(stop.thread != 0);
    CHECK(stop.frame.name == "Main.work");
    CHECK(driver.value(stop, "doubled") == "66");
    std::string error;
    auto threads = driver.session.threads(error);
    REQUIRE(threads);
    REQUIRE(threads->size() == 2);
    CHECK((*threads)[0].name == "main");
    auto main_stack = driver.session.stack(0, 0, 10, error);
    REQUIRE(main_stack);
    CHECK(main_stack->front().name == "core.join<i64>");
    CHECK(main_stack->back().name == "Main.main");
    driver.resume();
    REQUIRE(driver.session.wait());
    CHECK(driver.session.exit_info()->code == 67);
}
TEST_CASE("path expressions and conditions parse strictly", "[debugging][debugger]") {
    std::string error;
    auto path = parse_path("sofra.dishes[3].*.name", error);
    REQUIRE(path);
    CHECK(path->root == "sofra");
    REQUIRE(path->steps.size() == 4);
    CHECK(path->steps[1].kind == PathStep::Kind::Index);
    CHECK(path->steps[1].index == 3);
    CHECK(path->steps[2].kind == PathStep::Kind::Target);
    CHECK(path_text(*path) == "sofra.dishes[3].*.name");
    for (std::string_view bad : {"", "[1]", "a.", "a[", "a[-1]", "a[x]", "a b", "a..b"}) {
        INFO(bad);
        CHECK_FALSE(parse_path(bad, error));
    }
    auto condition = parse_condition("plate >= 2", error);
    REQUIRE(condition);
    CHECK(condition->op == ">=");
    CHECK(condition->literal == "2");
    CHECK(parse_condition("!done", error)->negated);
    CHECK_FALSE(parse_condition("!a == 1", error));
    CHECK_FALSE(parse_condition("a <", error));
}
TEST_CASE("the JSON-lines protocol serves requests, events and errors",
          "[debugging][debugger][protocol]") {
    std::vector<json::Value> messages;
    std::mutex mutex;
    ProtocolServer server(
        [&](const json::Value& message) {
            std::lock_guard lock(mutex);
            messages.push_back(message);
        },
        debug_test::example_library);
    auto request = [&](std::string line) -> json::Value {
        {
            std::lock_guard lock(mutex);
            messages.clear();
        }
        server.handle(line);
        std::lock_guard lock(mutex);
        for (auto it = messages.rbegin(); it != messages.rend(); ++it) {
            if (it->string_field("type") == "response") {
                return *it;
            }
        }
        return {};
    };
    auto initialize =
        request(R"({"id":1,"command":"initialize","arguments":{"protocolVersion":1}})");
    CHECK(initialize.bool_field("success") == true);
    CHECK(initialize.find("body")->integer_field("protocolVersion") == 1);
    CHECK(request("{").find("error")->string_field("code") == "D0001");
    CHECK(request(R"({"id":2,"command":"initialize","arguments":{"protocolVersion":9}})")
              .find("error")
              ->string_field("code") == "D0002");
    CHECK(request(R"({"id":3,"command":"continue"})").find("error")->string_field("code") ==
          "D0003");
    auto broken = request(
        R"({"id":4,"command":"launch","arguments":{"sources":[{"name":"x.yugo","text":"func main() -> Int { return nope }"}]}})");
    CHECK(broken.find("error")->string_field("code") == "D0007");
    CHECK(broken.find("error")->find("data")->find("diagnostics")->items().size() == 1);
    json::Value sources = json::Value::array();
    auto& file = sources.push(json::Value::object());
    file.set("name", "sofra.yugo");
    file.set("text", std::string(sofra_source));
    auto launch = json::Value::object();
    launch.set("id", 5);
    launch.set("command", "launch");
    auto& arguments = launch.set("arguments", json::Value::object());
    arguments.set("sources", sources);
    arguments.set("stopOnEntry", true);
    arguments.set("wait", true);
    auto launched = request(launch.dump());
    INFO(launched.dump());
    REQUIRE(launched.bool_field("success") == true);
    CHECK(launched.find("body")->string_field("state") == "stopped");
    auto breakpoints = request(
        R"({"id":6,"command":"setBreakpoints","arguments":{"file":"sofra.yugo","breakpoints":[{"line":29}]}})");
    CHECK(breakpoints.find("body")->find("breakpoints")->items()[0].bool_field("verified") == true);
    auto resumed = request(R"({"id":7,"command":"continue","arguments":{"wait":true}})");
    const auto& stop = *resumed.find("body")->find("stop");
    CHECK(stop.string_field("reason") == "breakpoint");
    auto frame = stop.find("frame")->integer_field("id").value();
    CHECK(stop.find("frame")->integer_field("line") == 29);
    auto locals = request(R"({"id":8,"command":"locals","arguments":{"frame":)" +
                          std::to_string(frame) + R"(,"depth":1}})");
    bool found = false;
    for (const auto& value : locals.find("body")->find("variables")->items()) {
        if (value.string_field("name") == "shared") {
            found = true;
            CHECK(value.string_field("kind") == "owner");
            CHECK(value.find("children")->items().size() == 3);
        }
    }
    CHECK(found);
    auto evaluated = request(R"({"id":9,"command":"evaluate","arguments":{"frame":)" +
                             std::to_string(frame) + R"(,"expression":"buffer.storage_[0]"}})");
    CHECK(evaluated.find("body")->string_field("value") == "60");
    CHECK(request(R"({"id":10,"command":"evaluate","arguments":{"frame":)" + std::to_string(frame) +
                  R"(,"expression":"nope["}})")
              .find("error")
              ->string_field("code") == "D0004");
    auto stack = request(R"({"id":11,"command":"stackTrace","arguments":{"thread":0}})");
    CHECK(stack.find("body")->find("frames")->items().size() == 1);
    auto history = request(R"({"id":11,"command":"history","arguments":{"thread":0}})");
    const auto& statements = history.find("body")->find("statements")->items();
    REQUIRE_FALSE(statements.empty());
    CHECK(statements.back().integer_field("line") == 29);
    CHECK(statements.back().string_field("function") == "Main.main");
    auto stepped = request(R"({"id":12,"command":"stepIn","arguments":{"wait":true}})");
    CHECK(stepped.find("body")->find("stop")->find("frame")->string_field("function") ==
          "Main.serve");
    auto back = request(R"({"id":13,"command":"stepBack","arguments":{"wait":true}})");
    CHECK(back.find("body")->find("stop")->find("frame")->string_field("function") == "Main.main");
    CHECK(request(R"({"id":14,"command":"frobnicate"})").find("error")->string_field("code") ==
          "D0002");
    auto finished = request(
        R"({"id":15,"command":"setBreakpoints","arguments":{"file":"sofra.yugo","breakpoints":[]}})");
    CHECK(finished.bool_field("success") == true);
    auto ended = request(R"({"id":16,"command":"continue","arguments":{"wait":true}})");
    CHECK(ended.find("body")->string_field("state") == "exited");
    CHECK(ended.find("body")->integer_field("exitCode") == 67);
    // The session wakes waiters before it emits the exited event, so the event may
    // follow the response.
    bool exited = false;
    for (int attempt = 0; attempt < 2000 && !exited; ++attempt) {
        {
            std::lock_guard lock(mutex);
            for (const auto& message : messages) {
                exited |= message.string_field("event") == "exited";
            }
        }
        if (!exited) {
            std::this_thread::sleep_for(std::chrono::milliseconds(5));
        }
    }
    CHECK(exited);
    request(R"({"id":17,"command":"disconnect"})");
    CHECK_FALSE(server.handle(R"({"id":18,"command":"state"})"));
}
TEST_CASE("function traces report arguments and results", "[debugging][debugger]") {
    auto c = debug_test::compile(std::string(sofra_source), {}, "sofra.yugo");
    REQUIRE(c->ok());
    std::vector<json::Value> events;
    TraceOptions options;
    options.functions = {"serve"};
    auto result = trace(*c, options, [&](const json::Value& event) { events.push_back(event); });
    CHECK(result.result == 67);
    REQUIRE(events.size() == 2);
    CHECK(events[0].string_field("event") == "enter");
    CHECK(events[0].string_field("function") == "Main.serve");
    CHECK(events[0].find("arguments")->items()[0].string_field("value") == "4");
    CHECK(events[1].string_field("event") == "exit");
    CHECK(events[1].find("result")->string_field("value") == "6");
    options.functions = {};
    options.limit = 3;
    events.clear();
    trace(*c, options, [&](const json::Value& event) { events.push_back(event); });
    REQUIRE(events.size() == 4);
    CHECK(events.back().string_field("event") == "truncated");
}
#ifdef YUGO_TEST_DEBUGGER
TEST_CASE("yugodbg one-shot modes print JSON documents", "[debugging][debugger]") {
    TempDirectory directory;
    auto path = directory.path() / "sofra.yugo";
    std::string error;
    REQUIRE(write_file(path, std::string(sofra_source), error));
    auto trapping = directory.path() / "ohrid.yugo";
    REQUIRE(
        write_file(trapping,
                   "func divide(_ lake: Int, _ depth: Int) -> Int {\n    return lake / depth\n}\n"
                   "func main() -> Int {\n    return divide(67, 0)\n}\n",
                   error));
    auto run = run_process({YUGO_TEST_DEBUGGER, "run", "--report=json", trapping.string()}, 60);
    CHECK(run.exit_code == 101);
    auto report = json::parse(run.out);
    INFO(run.out + run.err);
    REQUIRE(report.value);
    CHECK(report.value->string_field("kind") == "yugo.debug.run");
    const auto& frames = report.value->find("trap")->find("frames")->items();
    REQUIRE(frames.size() == 2);
    CHECK(frames[0].string_field("function") == "Main.divide");
    CHECK(frames[0].find("locals")->items()[1].string_field("value") == "0");
    auto snapshot = run_process({YUGO_TEST_DEBUGGER, "snapshot", "--at", "sofra.yugo:13#3",
                                 "--print", "plate,total,shared", path.string()},
                                60);
    INFO(snapshot.out + snapshot.err);
    auto document = json::parse(snapshot.out);
    REQUIRE(document.value);
    const auto& values = document.value->find("values")->items();
    REQUIRE(values.size() == 3);
    CHECK(values[0].string_field("value") == "2");
    CHECK(values[1].string_field("value") == "1");
    CHECK(values[2].string_field("problem").has_value());
    auto traced =
        run_process({YUGO_TEST_DEBUGGER, "trace", "--functions", "serve", path.string()}, 60);
    CHECK(traced.exit_code == 67);
    CHECK(traced.out.find("\"event\":\"enter\",\"function\":\"Main.serve\"") != std::string::npos);
    auto script = directory.path() / "session.jsonl";
    REQUIRE(write_file(script,
                       R"({"id":1,"command":"launch","arguments":{"program":")" + path.string() +
                           R"(","stopOnEntry":true,"wait":true}})"
                           "\n"
                           R"({"id":2,"command":"stackTrace"})"
                           "\n"
                           R"({"id":3,"command":"continue","arguments":{"wait":true}})"
                           "\n",
                       error));
    auto scripted = run_process({YUGO_TEST_DEBUGGER, "script", script.string()}, 60);
    INFO(scripted.out + scripted.err);
    CHECK(scripted.out.find("\"function\":\"Main.main\"") != std::string::npos);
    CHECK(scripted.out.find("\"exitCode\":67") != std::string::npos);
    std::filesystem::create_directories(directory.path() / "assets");
    REQUIRE(write_file(directory.path() / "assets/bitola.bin", "ABC", error));
    std::filesystem::create_directories(directory.path() / "lake");
    auto embedding = directory.path() / "lake/prespa.yugo";
    REQUIRE(write_file(embedding,
                       "import core\nconst bitola = #embed_bytes(\"../assets/bitola.bin\")\n"
                       "func main() -> Int { return core.static_bytes(bitola).count + 64 }\n",
                       error));
    auto escaped = run_process({YUGO_TEST_DEBUGGER, "run", embedding.string()}, 60);
    CHECK((escaped.out + escaped.err).find("E0358") != std::string::npos);
    auto bounded = run_process({YUGO_TEST_DEBUGGER, "run", "--package-root",
                                directory.path().string(), embedding.string()},
                               60);
    INFO(bounded.out + bounded.err);
    CHECK(bounded.out.find("\"exitCode\":67") != std::string::npos);
    auto embedding_script = directory.path() / "prespa.jsonl";
    REQUIRE(write_file(embedding_script,
                       R"({"id":1,"command":"launch","arguments":{"program":")" +
                           embedding.string() + R"(","packageRoots":[")" +
                           directory.path().string() +
                           R"("],"wait":true}})"
                           "\n",
                       error));
    auto launched = run_process({YUGO_TEST_DEBUGGER, "script", embedding_script.string()}, 60);
    INFO(launched.out + launched.err);
    CHECK(launched.out.find("\"exitCode\":67") != std::string::npos);
    auto repl = run_process({"/bin/sh", "-c",
                             "printf 'b sofra.yugo:29\\nc\\np shared.name\\nq\\n' | " +
                                 std::string(YUGO_TEST_DEBUGGER) + " " + path.string()},
                            60);
    CHECK(repl.out.find("shared.name: StaticString = \"mostar\"") != std::string::npos);
}
TEST_CASE("yugodbg --dap answers while the client keeps stdin open",
          "[debugging][debugger][dap][process]") {
    // DAP clients never close stdin between requests; the adapter must not wait for a
    // full read buffer or end of input before dispatching.
    ProcessSession adapter;
    REQUIRE(adapter.start({YUGO_TEST_DEBUGGER, "--dap"}));
    REQUIRE(adapter.write(rpc::frame(R"({"seq":1,"type":"request","command":"initialize",)"
                                     R"("arguments":{"adapterID":"yugo"}})")));
    std::vector<json::Value> messages;
    auto received = [&](std::string_view out) {
        rpc::Framer framer;
        framer.append(out);
        messages.clear();
        std::string body;
        while (framer.next(body) == rpc::FrameStatus::Frame) {
            if (auto parsed = json::parse(body); parsed.value) {
                messages.push_back(*parsed.value);
            }
        }
        return std::any_of(messages.begin(), messages.end(), [](const json::Value& message) {
            return message.string_field("event") == "initialized";
        });
    };
    INFO(adapter.out() + adapter.err());
    REQUIRE(adapter.read_until(received, 10000));
    CHECK(messages.front().string_field("command") == "initialize");
    CHECK(messages.front().bool_field("success") == true);
    REQUIRE(adapter.write(rpc::frame(R"({"seq":2,"type":"request","command":"disconnect"})")));
    CHECK(adapter.read_until(
        [&](std::string_view out) {
            return received(out) && messages.back().string_field("command") == "disconnect";
        },
        10000));
    CHECK(adapter.wait(10000).exit_code == 0);
}
#endif
TEST_CASE("the DAP server drives sessions for graphical debuggers", "[debugging][debugger][dap]") {
    std::string written;
    std::mutex mutex;
    DapServer server(
        [&](const std::string& bytes) {
            std::lock_guard lock(mutex);
            written += bytes;
        },
        debug_test::example_library);
    int64_t seq = 0;
    std::vector<json::Value> inbox;
    auto collect = [&]() {
        std::lock_guard lock(mutex);
        while (true) {
            auto end = written.find("\r\n\r\n");
            if (end == std::string::npos) {
                break;
            }
            auto length = std::stoul(written.substr(16, end - 16));
            if (written.size() < end + 4 + length) {
                break;
            }
            auto parsed = json::parse(written.substr(end + 4, length));
            REQUIRE(parsed.value);
            inbox.push_back(*parsed.value);
            written.erase(0, end + 4 + length);
        }
    };
    auto take = [&](auto matches) -> std::optional<json::Value> {
        collect();
        for (auto it = inbox.begin(); it != inbox.end(); ++it) {
            if (matches(*it)) {
                auto result = *it;
                inbox.erase(it);
                return result;
            }
        }
        return {};
    };
    auto request = [&](std::string command, json::Value arguments) {
        auto message = json::Value::object();
        message.set("seq", ++seq);
        message.set("type", "request");
        message.set("command", command);
        message.set("arguments", std::move(arguments));
        auto text = message.dump();
        server.receive("Content-Length: " + std::to_string(text.size()) + "\r\n\r\n" + text);
        auto reply = take([&](const json::Value& value) {
            return value.string_field("type") == "response" &&
                   value.integer_field("request_seq") == seq;
        });
        if (!reply) {
            FAIL("no response to " << command);
        }
        return *reply;
    };
    auto wait_event = [&](std::string_view name) {
        for (int attempt = 0; attempt < 2000; ++attempt) {
            if (auto found = take([&](const json::Value& value) {
                    return value.string_field("event") == name;
                })) {
                return *found;
            }
            std::this_thread::sleep_for(std::chrono::milliseconds(5));
        }
        FAIL("no " << name << " event");
        return json::Value{};
    };
    TempDirectory directory;
    auto path = directory.path() / "sofra.yugo";
    std::string error;
    auto source = std::string(sofra_source);
    std::string_view needle = "    let letter: Char = 'ç'";
    source.replace(source.find(needle), needle.size(), "    let letter: Char = '🇷'");
    REQUIRE(write_file(path, source, error));
    auto initialize = json::Value::object();
    initialize.set("clientID", "yugo-tests");
    auto capabilities = request("initialize", initialize);
    CHECK(capabilities.bool_field("success") == true);
    CHECK(capabilities.find("body")->bool_field("supportsStepBack") == true);
    auto launch = json::Value::object();
    launch.set("program", path.string());
    CHECK(request("launch", launch).bool_field("success") == true);
    auto breakpoints = json::Value::object();
    auto& file = breakpoints.set("source", json::Value::object());
    file.set("path", path.string());
    auto& list = breakpoints.set("breakpoints", json::Value::array());
    auto& line = list.push(json::Value::object());
    line.set("line", 29);
    auto set = request("setBreakpoints", breakpoints);
    CHECK(set.find("body")->find("breakpoints")->items()[0].bool_field("verified") == true);
    auto filters = json::Value::object();
    filters.set("filters", json::Value::array());
    CHECK(request("setExceptionBreakpoints", filters).bool_field("success") == true);
    CHECK(request("configurationDone", json::Value::object()).bool_field("success") == true);
    auto stopped = wait_event("stopped");
    CHECK(stopped.find("body")->string_field("reason") == "breakpoint");
    auto thread = json::Value::object();
    thread.set("threadId", 0);
    auto stack = request("stackTrace", thread);
    const auto& frames = stack.find("body")->find("stackFrames")->items();
    REQUIRE(frames.size() == 1);
    CHECK(frames[0].string_field("name") == "Main.main");
    CHECK(frames[0].integer_field("line") == 29);
    CHECK(frames[0].find("source")->string_field("path") ==
          std::filesystem::weakly_canonical(path).string());
    auto frame = frames[0].integer_field("id").value();
    auto scope_arguments = json::Value::object();
    scope_arguments.set("frameId", frame);
    auto scopes = request("scopes", scope_arguments);
    auto locals_reference =
        scopes.find("body")->find("scopes")->items()[0].integer_field("variablesReference").value();
    auto variable_arguments = json::Value::object();
    variable_arguments.set("variablesReference", locals_reference);
    auto variables = request("variables", variable_arguments);
    int64_t shared_reference = 0;
    for (const auto& variable : variables.find("body")->find("variables")->items()) {
        if (variable.string_field("name") == "shared") {
            shared_reference = variable.integer_field("variablesReference").value_or(0);
            CHECK(variable.string_field("evaluateName") == "shared");
        }
        if (variable.string_field("name") == "letter") {
            CHECK(variable.string_field("value") == "'🇷'");
        }
    }
    REQUIRE(shared_reference > 0);
    variable_arguments.set("variablesReference", shared_reference);
    auto children = request("variables", variable_arguments);
    const auto& owner = children.find("body")->find("variables")->items();
    REQUIRE(owner.size() == 3);
    CHECK(owner[2].string_field("evaluateName") == "shared.value");
    auto evaluate = json::Value::object();
    evaluate.set("expression", "buffer.storage_[1]");
    evaluate.set("frameId", frame);
    CHECK(request("evaluate", evaluate).find("body")->string_field("result") == "7");
    CHECK(request("stepIn", thread).bool_field("success") == true);
    wait_event("stopped");
    auto inside = request("stackTrace", thread);
    CHECK(inside.find("body")->find("stackFrames")->items()[0].string_field("name") ==
          "Main.serve");
    CHECK(request("stepBack", thread).bool_field("success") == true);
    wait_event("stopped");
    auto back = request("stackTrace", thread);
    CHECK(back.find("body")->find("stackFrames")->items()[0].string_field("name") == "Main.main");
    // The 🇷 line: scalar column 29 of `'🇷'`'s closing quote is UTF-16 column 30.
    CHECK(request("continue", thread).bool_field("success") == true);
    auto exited = wait_event("exited");
    CHECK(exited.find("body")->integer_field("exitCode") == 67);
    auto unknown = request("frobnicate", json::Value::object());
    CHECK(unknown.bool_field("success") == false);
    CHECK(unknown.string_field("message").value_or("").starts_with("D0002"));
    CHECK(request("disconnect", json::Value::object()).bool_field("success") == true);
    CHECK_FALSE(server.receive(""));
}

TEST_CASE("16-bit float locals show their exact values", "[debugging][debugger][f16]") {
    constexpr std::string_view source = R"(import core
func main() -> Int {
    let izmir: f16 = 0.1
    let ankara: bf16 = 0.1
    let kars: f16 = -65504
    let van = core.bf16_from_bits(1)
    return Int(izmir + kars) + 65471 + Int(ankara) + Int(van)
}
)";
    Driver driver;
    driver.launch(options_for(source, "kars.yugo"));
    auto set = driver.session.set_breakpoints("kars.yugo", {{7}});
    REQUIRE(set.size() == 1);
    driver.resume();
    auto stop = driver.stop();
    auto locals = driver.locals(stop);
    CHECK(locals["izmir"] == "0.0999755859375");
    CHECK(locals["ankara"] == "0.10009765625");
    CHECK(locals["kars"] == "-65504.0");
    CHECK(locals["van"] == "9.183549615799121e-41");
}

TEST_CASE("vector and matrix locals show their lanes", "[debugging][debugger][vector]") {
    constexpr std::string_view source = R"(import simd
func main() -> Int {
    let kotor: simd.Vector<f32, 3> = [1, 2.5, -0.25]
    let mask: simd.Vector<Bool, 2> = [true, false]
    let m = simd.Matrix<f32, 2, 2>.identity()
    let extra = if mask.x { 0 } else { 1 }
    return Int(kotor.y + m.columns[1].y) + 64 + extra
}
)";
    Driver driver;
    driver.launch(options_for(source, "kotor.yugo"));
    auto set = driver.session.set_breakpoints("kotor.yugo", {{7}});
    REQUIRE(set.size() == 1);
    driver.resume();
    auto stop = driver.stop();
    auto locals = driver.locals(stop);
    CHECK(locals["kotor"] == "simd.Vector<f32, 3> { lanes: [1.0, 2.5, -0.25] }");
    CHECK(locals["mask"] == "simd.Vector<Bool, 2> { lanes: [true, false] }");
    CHECK(locals["m"] == "simd.Matrix<f32, 2, 2> { columns: [simd.Vector<f32, 2> { lanes: [1.0, "
                         "0.0] }, simd.Vector<f32, 2> { lanes: [0.0, 1.0] }] }");
}

TEST_CASE("region values render as references to their payloads",
          "[debugging][debugger][regions]") {
    constexpr std::string_view mostar_source = R"(import core
struct Kale { var height: Int; var name: StaticString }
func main() -> Int {
    region mostar {
        let kula = mostar.new(Kale(height: 67, name: "tara"))
        let shared = mostar.share(mostar.new(Kale(height: 7, name: "most")))
        let total = kula.pointee.height + shared.pointee.height - 7
        return total
    }
}
)";
    Driver driver;
    driver.launch(options_for(mostar_source, "mostar.yugo"));
    auto set = driver.session.set_breakpoints("mostar.yugo", {{8}});
    REQUIRE(set.size() == 1);
    driver.resume();
    auto stop = driver.stop();
    CHECK(stop.reason == StopReason::Breakpoint);
    auto locals = driver.locals(stop);
    CHECK(locals["kula"] == "-> Main.Kale { height: 67, name: \"tara\" }");
    CHECK(locals["shared"] == "-> Main.Kale { height: 7, name: \"most\" }");
    CHECK(driver.value(stop, "kula.*.height") == "67");
    CHECK(driver.value(stop, "kula.*.name") == "\"tara\"");
    driver.resume();
    REQUIRE(driver.session.wait());
    REQUIRE(driver.session.exit_info());
    CHECK(driver.session.exit_info()->code == 67);
}
