#include "debug_support.h"
#include "yugo/debug.h"
#include "yugo/runtime.h"
#include <cstring>
#include <map>
#ifdef YUGO_HAS_LLDB
#include "yugo/native_debugger.h"
#endif

using namespace yugo;
using namespace yugo::debug;

namespace {
mir::TypeId type_named(const mir::Module& module, std::string_view name) {
    for (uint32_t i = 1; i < module.types.size(); ++i) {
        if (module.types[mir::TypeId{i}].name == name) {
            return mir::TypeId{i};
        }
    }
    return {};
}
class Image final : public TargetMemory {
  public:
    std::map<uint64_t, std::vector<uint8_t>> regions;
    std::map<uint64_t, std::string> symbols;
    std::vector<uint8_t>& region(uint64_t base, size_t size) {
        auto& bytes = regions[base];
        bytes.resize(std::max(bytes.size(), size));
        return bytes;
    }
    template <class T> void put(uint64_t address, T value) {
        for (auto& [base, bytes] : regions) {
            if (address >= base && address + sizeof value <= base + bytes.size()) {
                std::memcpy(bytes.data() + (address - base), &value, sizeof value);
                return;
            }
        }
        FAIL("write outside the test image");
    }
    bool read(uint64_t address, void* output, size_t size) override {
        for (const auto& [base, bytes] : regions) {
            if (address >= base && address - base <= bytes.size() &&
                size <= bytes.size() - (address - base)) {
                std::memcpy(output, bytes.data() + (address - base), size);
                return true;
            }
        }
        return false;
    }
    std::string symbol(uint64_t address) override {
        auto found = symbols.find(address);
        return found != symbols.end() ? found->second : std::string();
    }
};
}

TEST_CASE("native values decode MIR layouts from target bytes", "[debugging][native-target]") {
    auto compilation = debug_test::compile(R"(import core
enum Kahve {
    case turkish(Int)
    case bosnian
}
struct Pazar {
    let stalls: Int
    let name: StaticString
    let open: Bool
    let kahve: Kahve
    let prices: (i32, Char)
}
func main() -> Int {
    let pazar = core.shared(Pazar(stalls: 67, name: "bursa", open: true, kahve: .turkish(5),
                                  prices: (-3, 'ş')))
    var buffer = core.buffer<Int>(capacity: 4)
    buffer.append(60)
    buffer.append(7)
    return pazar.pointee.stalls - 67
}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    mir::LayoutTable layouts(module.types, module.target);
    auto pazar = type_named(module, "Main.Pazar");
    auto shared = type_named(module, "Shared<Main.Pazar>");
    auto kahve = type_named(module, "Main.Kahve");
    REQUIRE(pazar);
    REQUIRE(shared);
    REQUIRE(kahve);
    const auto& offsets = layouts.field_offsets(pazar);
    REQUIRE(offsets.size() == 5);
    Image image;
    constexpr uint64_t value = 0x10000, text = 0x20000, handle = 0x40000;
    const uint64_t control = value - yugo_owner_payload_offset(layouts.layout(pazar)->alignment);
    image.region(value, layouts.layout(pazar)->size);
    image.region(text, 5);
    std::memcpy(image.regions[text].data(), "bursa", 5);
    image.put<int64_t>(value + offsets[0], 67);
    image.put<uint64_t>(value + offsets[1], text);
    image.put<uint64_t>(value + offsets[1] + 8, 5);
    image.put<uint8_t>(value + offsets[2], 1);
    image.put<uint32_t>(value + offsets[3], 0);
    image.put<int64_t>(value + offsets[3] + *layouts.payload_offset(kahve), 5);
    auto tuple = module.types.record(pazar).fields[4].type;
    const auto& tuple_offsets = layouts.field_offsets(tuple);
    image.put<int32_t>(value + offsets[4] + tuple_offsets[0], -3);
    image.put<uint32_t>(value + offsets[4] + tuple_offsets[1], 0x15f);
    image.region(control, YUGO_SHARED_CONTROL_SIZE);
    image.put<uint32_t>(control + YUGO_SHARED_STRONG_OFFSET, 1);
    image.put<uint32_t>(control + YUGO_SHARED_WEAK_OFFSET, 2);
    image.region(handle, 8);
    image.put<uint64_t>(handle, control);

    auto record = native_value(module, layouts, image, pazar, value);
    CHECK(summarize(module, *record) ==
          "Main.Pazar { stalls: 67, name: \"bursa\", open: true, kahve: .turkish(5), "
          "prices: (-3, 'ş') }");
    auto owner = native_value(module, layouts, image, shared, handle);
    CHECK(summarize(module, *owner).starts_with("Shared(strong: 1, weak: 2) Main.Pazar {"));
    std::string error;
    auto stalls = resolve(module, native_value(module, layouts, image, shared, handle),
                          parse_path("pazar.name", error)->steps, error);
    REQUIRE(stalls);
    CHECK(summarize(module, *stalls) == "\"bursa\"");
    image.put<uint32_t>(control + YUGO_SHARED_STRONG_OFFSET, 0);
    CHECK_FALSE(native_value(module, layouts, image, shared, handle)->target());
    auto wild = native_value(module, layouts, image, pazar, 0x5000);
    CHECK(wild->problem() == "unreadable memory");
    CHECK(summarize(module, *wild) == "<unreadable memory>");
    image.put<uint32_t>(value + offsets[3], 9);
    auto invalid = native_value(module, layouts, image, pazar, value)->child(3);
    REQUIRE(invalid);
    CHECK(summarize(module, *invalid) == "<invalid tag>");
    CHECK_FALSE(invalid->child(0));
    auto storage = type_named(module, "Storage<i64>");
    REQUIRE(storage);
    constexpr uint64_t storage_control = 0x50000, storage_handle = 0x70000;
    const uint64_t elements = storage_control + yugo_storage_data_offset(8);
    image.region(storage_control, YUGO_STORAGE_CONTROL_SIZE);
    image.region(elements, 32);
    image.region(storage_handle, 8);
    image.put<uint64_t>(storage_control + YUGO_STORAGE_COUNT_OFFSET, 2);
    image.put<uint64_t>(storage_control + YUGO_STORAGE_CAPACITY_OFFSET, 4);
    image.put<uint64_t>(storage_control + YUGO_STORAGE_BEGIN_OFFSET, 1);
    image.put<int64_t>(elements + 8, 60);
    image.put<int64_t>(elements + 16, 7);
    image.put<uint64_t>(storage_handle, storage_control);
    CHECK(summarize(module, *native_value(module, layouts, image, storage, storage_handle)) ==
          "Storage(count: 2, capacity: 4) [60, 7]");
}

#ifdef YUGO_HAS_LLDB
namespace {
constexpr std::string_view izmir_source = R"(import core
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
    print(total)
    return total + 61
}
)";
std::vector<SourceInput> izmir_inputs() {
    return {{"izmir.yugo", std::string(izmir_source)}};
}
CompileOptions izmir_options() {
    CompileOptions options;
    options.require_main = true;
    options.load_module = debug_test::example_library;
    return options;
}
std::vector<std::string> documents(const std::vector<RenderedValue>& values) {
    std::vector<std::string> result;
    for (const auto& value : values) {
        result.push_back(to_json(value).dump());
    }
    return result;
}
std::pair<std::vector<std::string>, std::vector<std::string>> interpreted_locals() {
    Session session;
    LaunchOptions options;
    options.inputs = izmir_inputs();
    options.compile = izmir_options();
    options.stop_on_entry = true;
    REQUIRE(session.launch(std::move(options)));
    REQUIRE(session.wait());
    session.set_breakpoints("izmir.yugo", {{13}, {30}});
    std::string error;
    REQUIRE(session.resume(error));
    REQUIRE(session.wait());
    auto stop = session.last_stop();
    REQUIRE(stop);
    REQUIRE(stop->frame.line == 13);
    auto serve = session.locals(stop->frame.id, 2, error);
    REQUIRE(serve);
    session.set_breakpoints("izmir.yugo", {{30}});
    REQUIRE(session.resume(error));
    REQUIRE(session.wait());
    stop = session.last_stop();
    REQUIRE(stop);
    REQUIRE(stop->frame.line == 30);
    auto main = session.locals(stop->frame.id, 2, error);
    REQUIRE(main);
    session.terminate();
    return {documents(*serve), documents(*main)};
}
}

TEST_CASE("the native target shows the same variables as the interpreter",
          "[debugging][native-target][lldb]") {
    auto [serve_interpreted, interpreted] = interpreted_locals();
    REQUIRE(interpreted.size() == 10);

    TempDirectory directory;
    NativeDebugger native;
    NativeLaunchOptions options;
    options.inputs = izmir_inputs();
    options.compile = izmir_options();
    options.directory = directory.path();
    std::string error;
    auto loaded = native.load(options, error);
    INFO(error);
    INFO((native.compilation()
              ? native.compilation()->diagnostics.render_text(native.compilation()->sources)
              : ""));
    REQUIRE(loaded);
    auto breakpoints = native.set_breakpoints("izmir.yugo", {{13}, {30}});
    REQUIRE(breakpoints.size() == 2);
    CHECK(breakpoints[0].verified);
    CHECK(breakpoints[1].verified);
    CHECK(breakpoints[1].line == 30);
    if (!native.run(error)) {
        SKIP("this host cannot launch debuggees: " << error);
    }
    auto stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->reason == StopReason::Breakpoint);
    CHECK(stop->breakpoints == std::vector<uint32_t>{breakpoints[0].id});
    CHECK(stop->frame.name == "Main.serve");
    CHECK(stop->frame.line == 13);
    auto stack = native.stack(stop->thread, 0, 16, error);
    REQUIRE(stack);
    REQUIRE(stack->size() == 2);
    CHECK((*stack)[1].name == "Main.main");
    CHECK((*stack)[1].line == 29);
    auto serve_values = native.locals(stop->frame.id, 2, error);
    INFO(error);
    REQUIRE(serve_values);
    CHECK(documents(*serve_values) == serve_interpreted);
    native.set_breakpoints("izmir.yugo", {{30}});
    REQUIRE(native.resume(error));
    stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.line == 30);
    auto values = native.locals(stop->frame.id, 2, error);
    INFO(error);
    REQUIRE(values);
    auto rendered = documents(*values);
    REQUIRE(rendered.size() == interpreted.size());
    for (size_t i = 0; i < rendered.size(); ++i) {
        INFO("local " << i);
        CHECK(rendered[i] == interpreted[i]);
    }
    auto evaluated = native.evaluate(stop->frame.id, "shared.name", 0, error);
    REQUIRE(evaluated);
    CHECK(evaluated->value == "\"mostar\"");
    CHECK_FALSE(native.evaluate(stop->frame.id, "bosnia", 0, error));
    CHECK(error == "no variable named 'bosnia' in this frame");
    REQUIRE(native.step_over(stop->thread, error));
    stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->reason == StopReason::Step);
    CHECK(stop->frame.name == "Main.main");
    CHECK(stop->frame.line == 31);
    CHECK_FALSE(native.locals(stop->frame.id - (1ull << 24), 0, error));
    CHECK(error.find("earlier stop") != std::string::npos);
    REQUIRE(native.resume(error));
    REQUIRE(native.exit_info());
    CHECK(native.exit_info()->code == 67);
    CHECK(native.output() == "6\n");
}

TEST_CASE("the native target stops at runtime traps with the failing frame",
          "[debugging][native-target][lldb]") {
    TempDirectory directory;
    NativeDebugger native;
    NativeLaunchOptions options;
    options.inputs = {{"ohrid.yugo", R"(import debug
func divide(_ lake: Int, _ depth: Int) -> Int {
    debug.breakpoint()
    return lake / depth
}
func main() -> Int {
    return divide(67, 0)
}
)"}};
    options.compile = izmir_options();
    options.directory = directory.path();
    std::string error;
    REQUIRE(native.load(options, error));
    if (!native.run(error)) {
        SKIP("this host cannot launch debuggees: " << error);
    }
    auto pause = native.last_stop();
    REQUIRE(pause);
    CHECK(pause->reason == StopReason::DebugBreak);
    CHECK(pause->frame.name == "Main.divide");
    REQUIRE(native.resume(error));
    auto trap = native.last_stop();
    REQUIRE(trap);
    CHECK(trap->reason == StopReason::Trap);
    CHECK(trap->text == "division by zero");
    CHECK(trap->frame.name == "Main.divide");
    CHECK(trap->frame.line == 4);
    auto depth = native.evaluate(trap->frame.id, "depth", 0, error);
    REQUIRE(depth);
    CHECK(depth->value == "0");
    auto stack = native.stack(trap->thread, 0, 8, error);
    REQUIRE(stack);
    REQUIRE(stack->size() == 2);
    CHECK((*stack)[1].name == "Main.main");
    REQUIRE(native.resume(error));
    REQUIRE(native.exit_info());
    CHECK(native.exit_info()->code == 101);
    CHECK(native.exit_info()->error == "division by zero");
}
#endif
#ifdef YUGO_HAS_LLDB
TEST_CASE("native stepping stays in Yugo code across drops and runtime calls",
          "[debugging][native-target][lldb]") {
    TempDirectory directory;
    NativeDebugger native;
    NativeLaunchOptions options;
    options.inputs = {{"kapija.yugo", R"(// print is a runtime call here: no core, so no console
struct Kapija {
    let id: Int
    deinit { print(self.id) }
}
func open(_ id: Int) -> Int {
    let gate = Kapija(id: id)
    return gate.id + 1
}
func main() -> Int {
    let first = open(66)
    print(first)
    return first - 67
}
)"}};
    options.compile = izmir_options();
    options.directory = directory.path();
    std::string error;
    REQUIRE(native.load(options, error));
    REQUIRE(native.set_breakpoints("kapija.yugo", {{11}}).at(0).verified);
    if (!native.run(error)) {
        SKIP("this host cannot launch debuggees: " << error);
    }
    auto stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.line == 11);
    REQUIRE(native.step_in(stop->thread, error));
    stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.name == "Main.open");
    CHECK(stop->frame.line == 7);
    REQUIRE(native.step_over(stop->thread, error));
    stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.name == "Main.open");
    CHECK(stop->frame.line == 8);
    CHECK(native.evaluate(stop->frame.id, "gate.id", 0, error)->value == "66");
    REQUIRE(native.step_out(stop->thread, error));
    stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.name == "Main.main");
    CHECK(native.output() == "66\n");
    for (int i = 0;
         i < 4 && native.state() == SessionState::Stopped && native.last_stop()->frame.line != 12;
         ++i) {
        REQUIRE(native.step_over(native.last_stop()->thread, error));
    }
    REQUIRE(native.last_stop());
    CHECK(native.last_stop()->frame.line == 12);
    REQUIRE(native.step_in(native.last_stop()->thread, error));
    REQUIRE(native.last_stop());
    CHECK(native.last_stop()->frame.name == "Main.main");
    REQUIRE(native.resume(error));
    REQUIRE(native.exit_info());
    CHECK(native.exit_info()->code == 0);
    CHECK(native.output() == "66\n67\n");
}
#endif
#ifdef YUGO_HAS_LLDB
TEST_CASE("yugodbg reports native traps and snapshots with --native",
          "[debugging][native-target][lldb]") {
    TempDirectory directory;
    auto trapping = directory.path() / "ohrid.yugo";
    std::string error;
    REQUIRE(
        write_file(trapping,
                   "func divide(_ lake: Int, _ depth: Int) -> Int {\n    return lake / depth\n}\n"
                   "func main() -> Int {\n    let lake = 67\n    return divide(lake, 0)\n}\n",
                   error));
    auto run = run_process({YUGO_TEST_DEBUGGER, "run", "--native", trapping.string()}, 180);
    INFO(run.out + run.err);
    auto report = json::parse(run.out);
    REQUIRE(report.value);
    if (report.value->find("error") && !report.value->find("trap")) {
        SKIP("this host cannot launch debuggees: " << *report.value->string_field("error"));
    }
    CHECK(run.exit_code == 101);
    CHECK(report.value->string_field("target") == "native");
    const auto* trap = report.value->find("trap");
    REQUIRE(trap);
    CHECK(trap->string_field("message") == "division by zero");
    const auto& frames = trap->find("frames")->items();
    REQUIRE(frames.size() == 2);
    CHECK(frames[0].string_field("function") == "Main.divide");
    CHECK(frames[0].integer_field("line") == 2);
    CHECK(frames[0].find("locals")->items()[1].string_field("value") == "0");
    CHECK(frames[1].find("locals")->items()[0].string_field("value") == "67");
    CHECK(report.value->find("exit")->integer_field("exitCode") == 101);
    auto snapshot = run_process({YUGO_TEST_DEBUGGER, "snapshot", "--native", "--at", "ohrid.yugo:2",
                                 "--print", "lake,depth", trapping.string()},
                                180);
    INFO(snapshot.out + snapshot.err);
    auto document = json::parse(snapshot.out);
    REQUIRE(document.value);
    const auto& values = document.value->find("values")->items();
    REQUIRE(values.size() == 2);
    CHECK(values[0].string_field("value") == "67");
    CHECK(values[1].string_field("value") == "0");
}
#endif

#ifdef YUGO_HAS_LLDB
TEST_CASE("the native target shows region values as the interpreter does",
          "[debugging][native-target][lldb][regions]") {
    constexpr std::string_view mostar_source = R"(import core
struct Kale { var height: Int; var name: StaticString }
func main() -> Int {
    region mostar {
        let kula = mostar.new(Kale(height: 67, name: "tara"))
        var mostovi = mostar.vector<Int>()
        mostovi.append(60)
        let total = kula.pointee.height + mostovi.count() - 1
        return total
    }
}
)";
    std::vector<SourceInput> inputs{{"mostar.yugo", std::string(mostar_source)}};
    Session session;
    LaunchOptions interpreted;
    interpreted.inputs = inputs;
    interpreted.compile = izmir_options();
    interpreted.stop_on_entry = true;
    REQUIRE(session.launch(std::move(interpreted)));
    REQUIRE(session.wait());
    session.set_breakpoints("mostar.yugo", {{9}});
    std::string error;
    REQUIRE(session.resume(error));
    REQUIRE(session.wait());
    auto expected_stop = session.last_stop();
    REQUIRE(expected_stop);
    auto expected = session.locals(expected_stop->frame.id, 2, error);
    REQUIRE(expected);
    session.terminate();

    TempDirectory directory;
    NativeDebugger native;
    NativeLaunchOptions options;
    options.inputs = inputs;
    options.compile = izmir_options();
    options.directory = directory.path();
    auto loaded = native.load(options, error);
    INFO(error);
    REQUIRE(loaded);
    REQUIRE(native.set_breakpoints("mostar.yugo", {{9}}).size() == 1);
    if (!native.run(error)) {
        SKIP("this host cannot launch debuggees: " << error);
    }
    auto stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.line == 9);
    auto values = native.locals(stop->frame.id, 2, error);
    INFO(error);
    REQUIRE(values);
    // The region's state holds addresses, which differ between the two (so does the
    // vector's, which points at it); the Local renders the same.
    auto find = [](const std::vector<RenderedValue>& all, std::string_view name) {
        for (const auto& value : all) {
            if (value.name == name) {
                return to_json(value).dump();
            }
        }
        return std::string();
    };
    CHECK_FALSE(find(*values, "kula").empty());
    CHECK(find(*values, "kula") == find(*expected, "kula"));
    auto height = native.evaluate(stop->frame.id, "kula.*.height", 0, error);
    REQUIRE(height);
    CHECK(height->value == "67");
    auto count = native.evaluate(stop->frame.id, "mostovi.storage_.*.count", 0, error);
    REQUIRE(count);
    CHECK(count->value == "1");
    native.set_breakpoints("mostar.yugo", {});
    REQUIRE(native.resume(error));
    REQUIRE(native.exit_info());
    CHECK(native.exit_info()->code == 67);
}
#endif
