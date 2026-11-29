#include "debug_support.h"
#include "yugo/debug.h"
#include "yugo/interpreter.h"
#include "yugo/system_host.h"
#include <mutex>

using namespace yugo;
using namespace yugo::debug;

namespace {
constexpr std::string_view safranbolu_source = R"(import core
import io
import system
import text as utf8
func run() -> Result<Int, io.Error> uses system.Clock, system.Entropy, system.Environment, system.Files {
    let allocator = core.system_allocator()
    let path = "safranbolu.txt"
    let word = "lokum"
    let bang = "!"
    io.write_file(utf8.literal(path), core.string_bytes(word), mode: .truncate, allocator: allocator)?
    io.write_file(utf8.literal(path), core.string_bytes(bang), mode: .append, allocator: allocator)?
    let read = io.read_file(utf8.literal(path), max_bytes: 64, allocator: allocator)?
    let bytes = read.span()
    print(bytes.count)
    print(bytes[0])
    var out = io.stdout()
    let _ = out.write_literal("yazdim\n")
    switch system.Clock.monotonic() {
    case .ok(let now): print(now.nanoseconds > 0)
    case .err(let failure): return .ok(1)
    }
    var noise: [u8; 2] = [0, 0]
    let _ = system.Entropy.fill(core.write_span(&noise))
    print(Int(noise[0]) + Int(noise[1]))
    switch system.Environment.arguments(allocator: allocator) {
    case .err(let problem): return .ok(2)
    case .ok(let values): print(values.count())
    }
    return .ok(67)
}
func main() -> Int {
    switch run() {
    case .ok(let code): system.Process.exit(i32(code - 63))
    case .err(let e): print(e.native_code)
    }
    return 1
}
)";
std::unique_ptr<Compilation> safranbolu() {
    auto c = debug_test::compile(std::string(safranbolu_source), {}, "safranbolu.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    return c;
}
class PositionHash final : public mir::ExecutionObserver {
  public:
    uint64_t hash = 0xcbf29ce484222325ull;
    void step(mir::Execution& execution) override {
        auto frame = execution.frame(execution.thread(), 0);
        for (uint64_t part : {uint64_t{execution.thread()}, uint64_t{frame.function.value},
                              uint64_t{frame.block}, uint64_t{frame.instruction}}) {
            hash = (hash ^ part) * 0x100000001b3ull;
        }
    }
};
mir::VirtualSystemOptions virtual_options() {
    mir::VirtualSystemOptions options;
    options.arguments = {"safranbolu", "lokum"};
    return options;
}
}

TEST_CASE("the virtual system models files, streams, clocks and errors", "[debugging][replay]") {
    mir::VirtualSystemOptions options;
    options.files = {{"/kars/peynir", "gravyer"}};
    options.input = "girdi";
    mir::VirtualSystem system(options);
    uint8_t buffer[16] = {};
    CHECK(system.read(0, buffer) == 5);
    CHECK(std::string(reinterpret_cast<char*>(buffer), 5) == "girdi");
    CHECK(system.read(0, buffer) == 0);
    auto fd = system.open("/kars/peynir", 0);
    REQUIRE(fd == 3);
    CHECK(system.read(fd, std::span(buffer, 3)) == 3);
    CHECK(system.seek(fd, -2, 2) == 5);
    CHECK(system.read(fd, buffer) == 2);
    CHECK(std::string(reinterpret_cast<char*>(buffer), 2) == "er");
    std::string_view word = "ezine";
    CHECK(system.write(fd, std::span(reinterpret_cast<const uint8_t*>(word.data()), 5)) == -9);
    CHECK(system.open("/kars/peynir", 1) == -17);
    CHECK(system.open("/yok", 0) == -2);
    CHECK(system.error_kind(2) == 2);
    CHECK(system.error_kind(17) == 3);
    REQUIRE(system.mkdir(-1, "/tmp", 0700) == 0);
    auto out = system.open("/tmp/ezine", 1);
    CHECK(system.write(out, std::span(reinterpret_cast<const uint8_t*>(word.data()), 5)) == 5);
    YugoFileInfo info{};
    CHECK(system.file_info(out, info) == 0);
    CHECK(info.size == 5);
    CHECK(info.kind == 1);
    CHECK(system.close(out) == 0);
    CHECK(system.close(out) == -9);
    CHECK(system.file("/tmp/ezine") == "ezine");
    YugoTime first{}, second{};
    CHECK(system.time(0, first) == 0);
    CHECK(system.sleep(67, 0) == 0);
    CHECK(system.time(0, second) == 0);
    CHECK(second.seconds == first.seconds + 67);
    CHECK(system.sleep(-1, 0) == 22);
    uint8_t noise[8], again[8];
    mir::VirtualSystem twin(options);
    CHECK(system.random(noise) == 0);
    CHECK(twin.random(again) == 0);
    CHECK(std::equal(std::begin(noise), std::end(noise), std::begin(again)));
    CHECK(system.pid() == 67);
    mir::VirtualSystemOptions small;
    small.file_limit = 4;
    mir::VirtualSystem bounded(small);
    auto file = bounded.open("/b", 2);
    CHECK(bounded.write(file, std::span(reinterpret_cast<const uint8_t*>(word.data()), 5)) == -28);
}

TEST_CASE("interpreted mappings return their budget and report exhaustion as errors",
          "[debugging][replay]") {
    auto c = debug_test::compile(R"(import core
import system
func main() -> Int {
    // Released mappings return their bytes to the interpreter's raw budget.
    for _ in 0..<200 {
        switch system.map_anonymous(size: 65536, protection: .read_write) {
        case .ok(let mapa): drop(mapa)
        case .err(_): return 1
        }
    }
    // Live mappings exhaust it: map_anonymous fails like mmap, with ENOMEM.
    var zadrzane = core.buffer<system.Mapping>(capacity: 0)
    while zadrzane.count() < 100 {
        switch system.map_anonymous(size: 1048576, protection: .read_write) {
        case .ok(let mapa): zadrzane.append(consume mapa)
        case .err(let greska):
            switch greska.kind {
            case .allocation: return 67
            default: return 2
            }
        }
    }
    return 3
}
)",
                                 {}, "ohrid.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    mir::VirtualSystem system({});
    mir::InterpretOptions options;
    options.system = &system;
    auto run = mir::interpret(c->module, options);
    INFO(run.error);
    REQUIRE(run.ok());
    CHECK(run.result == 67);
}

TEST_CASE("owners held by globals through once cells and manual storage are not leaks",
          "[debugging][replay]") {
    auto c = debug_test::compile(R"(import core
import sync
struct Han { let sobe: Int }
func manje(_ a: borrowing sync.Shared<Han>, _ b: borrowing sync.Shared<Han>) -> Bool {
    return a.pointee.sobe < b.pointee.sobe
}
let karavansaraj: sync.OnceCell<sync.Shared<Han>> = sync.once_cell<sync.Shared<Han>>()
let carsija: sync.OnceCell<core.Buffer<sync.Shared<Han>>> = sync.once_cell<core.Buffer<sync.Shared<Han>>>()
func main() -> Int {
    let han = karavansaraj.get_or_init({ [] consuming () -> sync.Shared<Han> in
        return sync.shared(Han(sobe: 67)) })
    // Collection storage, reordered through raw moves by the sort.
    let hanovi = carsija.get_or_init({ [] consuming () -> core.Buffer<sync.Shared<Han>> in
        var hanovi = core.buffer<sync.Shared<Han>>(capacity: 0)
        hanovi.append(sync.shared(Han(sobe: 9)))
        hanovi.append(sync.shared(Han(sobe: 3)))
        var poredak: (borrowing sync.Shared<Han>, borrowing sync.Shared<Han>) -> Bool = manje
        core.sort(hanovi.mutable_span(), &poredak)
        return consume hanovi })
    let izgubljen = sync.shared(Han(sobe: 1))
    let kopija = izgubljen
    drop(kopija)
    return han.pointee.pointee.sobe + hanovi.pointee.at(0).pointee.pointee.sobe - 3
}
)",
                                 {}, "han.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto run = mir::interpret(c->module);
    INFO(run.error);
    REQUIRE(run.ok());
    CHECK(run.result == 67);
    CHECK(run.live_owner_count == 0);
}

TEST_CASE("interpreted programs reach the system only through a host", "[debugging][replay]") {
    auto c = safranbolu();
    auto denied = mir::interpret(c->module);
    CHECK(denied.error.find("needs a system host") != std::string::npos);
    CHECK(denied.code == "R0001");

    mir::VirtualSystem system(virtual_options());
    mir::InterpretOptions options;
    options.system = &system;
    options.seed = 67;
    auto result = mir::interpret(c->module, options);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.exited);
    CHECK(result.result == 4);
    CHECK(result.code.empty());
    CHECK(result.output.starts_with("6\n108\nyazdim\ntrue\n"));
    CHECK(result.output.ends_with("\n2\n"));
    CHECK(system.file("safranbolu.txt") == "lokum!");
    CHECK(system.standard_output().empty());
}

TEST_CASE("recorded runs replay identically and divergence is R0006", "[debugging][replay]") {
    auto c = safranbolu();
    mir::VirtualSystem system(virtual_options());
    mir::Recording recording;
    recording.module = mir::module_identity(c->module);
    auto recorder = mir::recording_host(system, recording);
    PositionHash original;
    mir::InterpretOptions options;
    options.system = recorder.get();
    options.seed = 67;
    options.observer = &original;
    auto recorded = mir::interpret(c->module, options);
    REQUIRE(recorded.ok());
    REQUIRE(recording.calls.size() > 8);
    CHECK(recording.arguments == std::vector<std::string>{"safranbolu", "lokum"});

    std::string error;
    auto parsed = mir::Recording::parse(recording.serialize(), error);
    INFO(error);
    REQUIRE(parsed);
    CHECK(parsed->calls.size() == recording.calls.size());
    CHECK(parsed->module == recording.module);
    mir::ReplaySystem replay(*parsed);
    PositionHash replayed;
    options.system = &replay;
    options.observer = &replayed;
    auto again = mir::interpret(c->module, options);
    INFO(again.error);
    REQUIRE(again.ok());
    CHECK(again.output == recorded.output);
    CHECK(again.result == recorded.result);
    CHECK(again.steps == recorded.steps);
    CHECK(replayed.hash == original.hash);
    CHECK(replay.position() == parsed->calls.size());

    auto altered = *parsed;
    altered.calls[0].input = {3};
    mir::ReplaySystem wrong(altered);
    options.system = &wrong;
    options.observer = nullptr;
    auto diverged = mir::interpret(c->module, options);
    CHECK(diverged.code == "R0006");
    CHECK(diverged.error.find("call 1 was recorded as open(3)") != std::string::npos);
    auto longer = *parsed;
    longer.calls.push_back({"pid", {}, "", 67, ""});
    mir::ReplaySystem extra(longer);
    options.system = &extra;
    auto unfinished = mir::interpret(c->module, options);
    CHECK(unfinished.code == "R0006");
    CHECK(unfinished.error.find("recorded calls") != std::string::npos);
}

TEST_CASE("recordings reject corrupt and incompatible data (R0007)", "[debugging][replay]") {
    mir::Recording recording;
    recording.arguments = {"ohrid"};
    recording.calls.push_back({"write", {3}, "ribe\n", 5, ""});
    recording.calls.push_back({"read", {3, 16}, "", 2, std::string("\0\xff", 2)});
    auto text = recording.serialize();
    std::string error;
    auto parsed = mir::Recording::parse(text, error);
    REQUIRE(parsed);
    CHECK(parsed->calls[1].data == std::string("\0\xff", 2));
    CHECK(parsed->calls[0].text == "ribe\n");
    CHECK(parsed->arguments == recording.arguments);
    // A fixed v1 artifact, independent of the current writer and checksum implementation.
    auto legacy = mir::Recording::parse(
        "{\"kind\":\"yugo.recording\",\"schemaVersion\":1,\"module\":\"legacy\",\"seed\":67,"
        "\"arguments\":[],\"environment\":[]}\n"
        "{\"end\":true,\"calls\":0,\"checksum\":\"d9d5ed6e857ee7ae\"}\n",
        error);
    REQUIRE(legacy);
    CHECK(legacy->module == "legacy");
    CHECK_FALSE(mir::Recording::parse("", error));
    CHECK(error == "line 1: the recording is empty");
    CHECK_FALSE(mir::Recording::parse(text.substr(0, text.size() - 5), error));
    CHECK(error.find("truncated") != std::string::npos);
    auto tampered = text;
    tampered.replace(tampered.find("\"result\":5"), 10, "\"result\":6");
    CHECK_FALSE(mir::Recording::parse(tampered, error));
    CHECK(error.find("checksum mismatch") != std::string::npos);
    auto future = text;
    future.replace(future.find("\"schemaVersion\":2"), 17, "\"schemaVersion\":9");
    CHECK_FALSE(mir::Recording::parse(future, error));
    CHECK(error == "line 1: unsupported recording schema version");
    CHECK_FALSE(mir::Recording::parse("{\"kind\":\"other\"}\n", error));
    CHECK(error == "line 1: not a yugo recording");
    CHECK_FALSE(mir::Recording::parse(text + "{}\n", error));
    CHECK(error.find("data follows the end record") != std::string::npos);
}

TEST_CASE("sessions record system calls and reverse over them without repeating effects",
          "[debugging][replay][debugger]") {
    std::string output;
    std::mutex mutex;
    SessionEvents events;
    events.output = [&](std::string_view text) {
        std::lock_guard lock(mutex);
        output += text;
    };
    Session session(events);
    LaunchOptions options;
    options.inputs = {{"safranbolu.yugo", std::string(safranbolu_source)}};
    options.compile.require_main = true;
    options.compile.load_module = debug_test::example_library;
    options.system = "virtual";
    options.arguments = {"lokum"};
    options.stop_on_entry = true;
    REQUIRE(session.launch(std::move(options)));
    REQUIRE(session.wait());
    auto set = session.set_breakpoints("safranbolu.yugo", {{23}});
    REQUIRE(set.at(0).verified);
    std::string error;
    REQUIRE(session.resume(error));
    REQUIRE(session.wait());
    auto stop = session.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.line == 23);
    {
        std::lock_guard lock(mutex);
        CHECK(output == "6\n108\nyazdim\ntrue\n");
    }
    auto calls = session.recording().calls.size();
    CHECK(calls > 6);
    REQUIRE(session.step_back(stop->thread, error));
    REQUIRE(session.wait());
    REQUIRE(session.last_stop());
    CHECK(session.last_stop()->time < stop->time);
    CHECK(session.recording().calls.size() == calls);
    session.set_breakpoints("safranbolu.yugo", {});
    REQUIRE(session.resume(error));
    REQUIRE(session.wait());
    auto exit = session.exit_info();
    REQUIRE(exit);
    CHECK(exit->error.empty());
    CHECK(exit->exited);
    CHECK(exit->code == 4);
    std::lock_guard lock(mutex);
    CHECK(output.starts_with("6\n108\nyazdim\ntrue\n"));
    CHECK(output.ends_with("\n2\n"));
    CHECK(output.find("yazdim") == output.rfind("yazdim"));
    CHECK(session.recording().calls.size() > calls);
}
TEST_CASE("yugoc and yugodbg record and replay interpreted runs", "[debugging][replay]") {
    TempDirectory directory;
    auto program = directory.path() / "safranbolu.yugo";
    auto recording = directory.path() / "safranbolu.yrec";
    std::string error;
    REQUIRE(write_file(program, std::string(safranbolu_source), error));
    auto recorded = run_process({YUGO_TEST_COMPILER, "--interpret", "--system=virtual", "--record",
                                 recording.string(), "--arg", "lokum", program.string()},
                                120);
    INFO(recorded.out + recorded.err);
    CHECK(recorded.exit_code == 4);
    CHECK(recorded.out.starts_with("6\n108\nyazdim\ntrue\n"));
    auto replayed = run_process(
        {YUGO_TEST_COMPILER, "--interpret", "--replay", recording.string(), program.string()}, 120);
    INFO(replayed.out + replayed.err);
    CHECK(replayed.exit_code == 4);
    CHECK(replayed.out == recorded.out);
    auto debugged = run_process(
        {YUGO_TEST_DEBUGGER, "run", "--replay", recording.string(), program.string()}, 120);
    INFO(debugged.out + debugged.err);
    auto report = json::parse(debugged.out);
    REQUIRE(report.value);
    CHECK(report.value->find("exit")->integer_field("exitCode") == 4);
    CHECK(report.value->find("exit")->bool_field("exited") == true);
    auto other = directory.path() / "other.yugo";
    REQUIRE(write_file(other, "func main() -> Int {\n    return 67\n}\n", error));
    auto rejected = run_process(
        {YUGO_TEST_COMPILER, "--interpret", "--replay", recording.string(), other.string()}, 60);
    CHECK(rejected.exit_code == 1);
    CHECK(rejected.err.find("error[R0007]") != std::string::npos);
    CHECK(rejected.err.find("different program") != std::string::npos);
    auto refused = run_process(
        {YUGO_TEST_DEBUGGER, "run", "--replay", recording.string(), other.string()}, 60);
    CHECK(refused.exit_code == 1);
    CHECK(refused.err.find("error[R0007]") != std::string::npos);
}
