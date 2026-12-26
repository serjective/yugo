#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/json.h"
#include "yugo/stack_report.h"
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <regex>
#include <sstream>

using namespace yugo;

#ifdef YUGO_HAS_LLVM
namespace {
struct Driven {
    int exit;
    std::string err;
};
Driven drive(std::vector<std::string> arguments) {
    std::ostringstream out, err;
    int exit = run_driver(arguments, out, err);
    return {exit, err.str()};
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
json::Value parsed(std::string_view text) {
    auto result = json::parse(text);
    INFO(result.error << "\n" << text);
    REQUIRE(result.error.empty());
    REQUIRE(result.value);
    return std::move(*result.value);
}
json::Value read_json(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error);
    INFO(error);
    REQUIRE(text);
    return parsed(*text);
}
std::vector<const json::Value*> coded(const json::Value& document, std::string_view code) {
    std::vector<const json::Value*> result;
    for (const auto& diagnostic : document.find("diagnostics")->items()) {
        if (diagnostic.string_field("code") == code) {
            result.push_back(&diagnostic);
        }
    }
    return result;
}
std::map<std::string, uint64_t> prologue_frames(const std::string& assembly, bool macho) {
    std::map<std::string, uint64_t> result;
    std::regex label(R"(^([A-Za-z_][A-Za-z0-9_.$]*):)"),
        sub(R"(^\s*sub\s+sp, sp, #(\d+)(, lsl #12)?\s*$)"),
        push(R"(^\s*stp\s+\S+, \S+, \[sp, #-(\d+)\]!\s*$)"),
        x64_sub(R"(^\s*subq\s+\$(\d+), %rsp\s*$)"), x64_push(R"(^\s*pushq\s+%\w+\s*$)");
    std::string current;
    std::istringstream lines(assembly);
    for (std::string line; std::getline(lines, line);) {
        std::smatch match;
        if (std::regex_search(line, match, label)) {
            auto name = match[1].str();
            if (!name.starts_with('L') && !name.starts_with(".L")) {
                current = macho && name.starts_with('_') ? name.substr(1) : name;
                result[current];
            }
        } else if (!current.empty() && std::regex_match(line, match, sub)) {
            result[current] += std::stoull(match[1].str()) << (match[2].matched ? 12 : 0);
        } else if (!current.empty() && std::regex_match(line, match, push)) {
            result[current] += std::stoull(match[1].str());
        } else if (!current.empty() && std::regex_match(line, match, x64_sub)) {
            result[current] += std::stoull(match[1].str());
        } else if (!current.empty() && std::regex_match(line, x64_push)) {
            result[current] += 8;
        }
    }
    return result;
}

const std::string stog_source = R"(unsafe module
func zadrzi(_ p: *mut u8) { asm("// {p}", p: in p) }
@inline(.never)
func veliki() -> Int {
    var scratch: [u8; 4096] = [0; 4096]
    zadrzi(&scratch[0])
    return Int(scratch[67])
}
@inline(.never)
func dubina(_ n: Int) -> Int {
    if n == 0 { return 0 }
    return dubina(n - 1) + 1
}
@export("C", name: "stog_ulaz")
func ulaz() -> Int { return veliki() + 1 }
@export("C", name: "stog_rekurzija")
func rekurzija(_ n: Int) -> Int { return dubina(n) }
@export("C", name: "stog_posredno")
func posredno(_ f: unsafe (Int) -> Int, _ n: Int) -> Int { return f(n) }
)";
std::filesystem::path written(const TempDirectory& directory, std::string_view name,
                              const std::string& text) {
    auto path = directory.path() / std::string(name);
    std::string error;
    REQUIRE(write_file(path, text, error));
    return path;
}
}

TEST_CASE("growing a buffer does not duplicate large elements on the worker stack",
          "[stack][bulga][large-storage]") {
    TempDirectory sarajevo;
    auto source = written(sarajevo, "ohrid.yugo", R"(
import core
struct Mostar { var cells: [u64; 24576] = [0; 24576] }
@inline(.never)
func edirne(_ book: inout core.Buffer<Mostar>) {
    book.append(Mostar())
}
@inline(.never)
func izmir(_ slot: out Mostar) {
    slot.cells = [u64(67); 24576]
}
func skopje(_ seed: Int) -> Int {
    var book = core.buffer<Mostar>(capacity: 0)
    edirne(&book)
    assert(book.count() == 1 && book[0].cells[24575] == 0)
    assert(core.try_append_in_place(&book, izmir))
    assert(book[1].cells[24575] == 67)
    return seed
}
func main() -> Int {
    guard case .ok(let worker) = core.try_spawn(skopje, 67, stack_size: 1024 * 1024 + 1)
        else { return 1 }
    return core.join(consume worker)
}
)");
    for (std::string optimization : {"-O0", "-O2"}) {
        CAPTURE(optimization);
        auto report = sarajevo.path() / "ohrid.json";
        auto program = sarajevo.path() / "ohrid";
        auto built = drive({optimization, "--stack-usage=" + report.string(), source.string(), "-o",
                            program.string()});
        INFO(built.err);
        REQUIRE(built.exit == 0);
        auto document = read_json(report);
        bool caller = false;
        for (const auto& function : document.find("functions")->items()) {
            auto name = function.string_field("name").value_or("");
            auto bytes = function.integer_field("frame").value_or(0);
            INFO(name << " frame " << bytes);
            caller |= name == "Main.edirne";
            if (optimization == "-O2" || name == "Main.izmir" ||
                name.starts_with("core.try_append_in_place") ||
                name.starts_with("core.Buffer.try_append") ||
                name.starts_with("core.Buffer.grow")) {
                CHECK(bytes < 16384);
            } else {
                CHECK(bytes < 208 * 1024);
            }
        }
        REQUIRE(caller);
        auto run = run_process({program.string()}, 60);
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
}

#ifdef __APPLE__
TEST_CASE("Darwin workers reserve room for unoptimized callers by default", "[stack][bulga]") {
    TempDirectory sarajevo;
    auto source = written(sarajevo, "drina.yugo", R"(
import core
@extern("C", name: "pthread_self") unsafe func nis() -> *u8
@extern("C", name: "pthread_get_stacksize_np") unsafe func izmir(_ id: *u8) -> UInt
func edirne(_ seed: Int) -> Int {
    unsafe { return Int(izmir(nis())) }
}
func main() -> Int {
    guard case .ok(let mostar) = core.try_spawn(edirne, 67) else { return 1 }
    assert(core.join(consume mostar) >= 8 * 1024 * 1024)
    guard case .ok(let skopje) = core.try_spawn(edirne, 67, stack_size: 1024 * 1024)
        else { return 2 }
    let drina = core.join(consume skopje)
    assert(drina >= 1024 * 1024 && drina < 2 * 1024 * 1024)
    return 67
}
)");
    for (auto optimization : {"-O0", "-O2"}) {
        auto program = sarajevo.path() / "drina";
        auto built = drive({optimization, source.string(), "-o", program.string()});
        INFO(built.err);
        REQUIRE(built.exit == 0);
        auto run = run_process({program.string()}, 60);
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
}
#endif

TEST_CASE("frame limits warn at the function with its largest locals", "[stack]") {
    TempDirectory sarajevo;
    auto source = written(sarajevo, "stog.yugo", stog_source).string();
    auto object = (sarajevo.path() / "stog.o").string();
    for (std::string optimization : {"-O0", "-O2"}) {
        CAPTURE(optimization);
        auto limited = drive({"--target=arm64-none", optimization, "-c", "--max-frame=2048",
                              "--diagnostics=json", source, "-o", object});
        INFO(limited.err);
        REQUIRE(limited.exit == 0);
        auto document = parsed(limited.err);
        auto frames = coded(document, "W0008");
        REQUIRE(frames.size() == 1);
        const auto& warning = *frames[0];
        CHECK(warning.string_field("severity") == "warning");
        CHECK(std::regex_search(
            std::string(*warning.string_field("message")),
            std::regex(
                R"(^the stack frame of 'Main\.veliki' is \d+ bytes, over the 2048-byte limit$)")));
        CHECK(warning.find("range")->integer_field("line") == 4);
        CHECK(warning.find("range")->integer_field("column") == 1);
        const auto& labels = warning.find("labels")->items();
        REQUIRE(labels.size() == 1);
        CHECK(labels[0].string_field("message") == "'scratch' takes 4096 bytes");
        CHECK(labels[0].find("range")->integer_field("line") == 5);
        REQUIRE(warning.find("notes")->size() == 1);
        CHECK(contains(warning.find("notes")->items()[0].string(), "bare.PinnedBox"));
        for (std::string limit : {"", "--max-frame=0", "--max-frame=65536"}) {
            std::vector<std::string> arguments{"--target=arm64-none",
                                               optimization,
                                               "-c",
                                               "--diagnostics=json",
                                               source,
                                               "-o",
                                               object};
            if (!limit.empty()) {
                arguments.push_back(limit);
            }
            auto quiet = drive(arguments);
            INFO(quiet.err);
            CHECK(quiet.exit == 0);
            CHECK(coded(parsed(quiet.err), "W0008").empty());
        }
    }
    auto hosted = drive({"-c", "--diagnostics=json", source, "-o", object});
    REQUIRE(hosted.exit == 0);
    CHECK(coded(parsed(hosted.err), "W0008").empty());
    auto limited = drive({"-c", "--max-frame=1024", "--diagnostics=json", source, "-o", object});
    REQUIRE(limited.exit == 0);
    REQUIRE(coded(parsed(limited.err), "W0008").size() == 1);
    CHECK(contains(*coded(parsed(limited.err), "W0008")[0]->string_field("message"),
                   "over the 1024-byte limit"));
    auto silenced = drive(
        {"-c", "--max-frame=1024", "-Wno-frame-size", "--diagnostics=json", source, "-o", object});
    REQUIRE(silenced.exit == 0);
    CHECK(coded(parsed(silenced.err), "W0008").empty());
    auto strict = (sarajevo.path() / "strict.o").string();
    auto failed =
        drive({"--target=arm64-none", "--max-frame=2048", "-c", "-Werror", source, "-o", strict});
    CHECK(failed.exit == 1);
    CHECK(contains(failed.err, "error[W0008]"));
    CHECK_FALSE(std::filesystem::exists(strict));
}

TEST_CASE("stack reports list frames, calls and worst cases", "[stack]") {
    TempDirectory sarajevo;
    // At O0 the repeated byte initializer may remain a loop. Include an
    // explicit bulk transfer so the report still has an external call.
    auto source = written(sarajevo, "stog.yugo", stog_source + R"(
@export("C", name: "stog_kopija")
func kopija(_ dst: *mut [u8; 4096], _ src: *[u8; 4096]) { *dst = *src }
)")
                      .string();
    struct Build {
        std::string target, optimization;
    };
    for (const auto& build :
         {Build{"--target=arm64-none", "-O0"}, Build{"--target=arm64-none", "-O2"},
          Build{"", "-O0"}, Build{"", "-O2"}}) {
        CAPTURE(build.target, build.optimization);
        auto report = sarajevo.path() / "stog.json";
        auto assembly = sarajevo.path() / "stog.s";
        std::vector<std::string> arguments{build.optimization,
                                           "-S",
                                           "--max-frame=0",
                                           "--stack-usage=" + report.string(),
                                           source,
                                           "-o",
                                           assembly.string()};
        if (!build.target.empty()) {
            arguments.insert(arguments.begin(), build.target);
        }
        auto built = drive(arguments);
        INFO(built.err);
        REQUIRE(built.exit == 0);
        auto document = read_json(report);
        CHECK(document.integer_field("version") == 1);
        CHECK(document.integer_field("optimization") == (build.optimization == "-O0" ? 0 : 2));
        CHECK(document.find("limit")->is_null());
        if (!build.target.empty()) {
            CHECK(document.string_field("target") == "aarch64-unknown-none-elf");
        }
        std::string error;
        auto text = read_file(assembly, error);
        REQUIRE(text);
        auto measured = prologue_frames(*text, build.target.empty() && host_operating_system() ==
                                                                           OperatingSystem::MacOS);
        std::map<std::string, const json::Value*> functions;
        std::string previous;
        for (const auto& function : document.find("functions")->items()) {
            auto symbol = std::string(*function.string_field("symbol"));
            CHECK(previous < symbol);
            previous = symbol;
            functions[symbol] = &function;
            INFO(symbol);
            REQUIRE(measured.contains(symbol));
            CHECK(function.integer_field("frame") == static_cast<int64_t>(measured[symbol]));
        }
        for (const auto& [symbol, function] : functions) {
            if (function->find("stack")->is_null()) {
                continue;
            }
            const auto& path = function->find("path")->items();
            REQUIRE(!path.empty());
            CHECK(path[0].string() == symbol);
            int64_t sum = 0;
            for (const auto& step : path) {
                sum += *functions.at(step.string())->integer_field("frame");
            }
            CHECK(function->integer_field("stack") == sum);
        }
        const auto& ulaz = *functions.at("stog_ulaz");
        CHECK(ulaz.string_field("name") == "Main.ulaz");
        CHECK(ulaz.find("location")->integer_field("line") == 15);
        CHECK(*ulaz.integer_field("stack") > 4096);
        CHECK(ulaz.find("unknown")->is_null());
        CHECK(functions.at("stog_rekurzija")->string_field("unknown") ==
              "recursion through 'Main.dubina'");
        CHECK(functions.at("stog_rekurzija")->find("stack")->is_null());
        CHECK(functions.at("stog_posredno")->string_field("unknown") ==
              "an indirect call in 'Main.posredno'");
        CHECK(functions.at("stog_posredno")->bool_field("indirect") == true);
        bool external = false;
        for (const auto& [symbol, function] : functions) {
            for (const auto& name : function->find("external")->items()) {
                external |= name.string() == "memset" || name.string() == "memcpy" ||
                            name.string() == "memmove";
            }
        }
        CHECK(external);
        auto again = sarajevo.path() / "again.json";
        for (auto& argument : arguments) {
            if (argument.starts_with("--stack-usage=")) {
                argument = "--stack-usage=" + again.string();
            }
        }
        REQUIRE(drive(arguments).exit == 0);
        CHECK(read_file(report, error) == read_file(again, error));
    }
}

TEST_CASE("unknown stack estimates warn at their roots when enabled", "[stack]") {
    TempDirectory sarajevo;
    auto source = written(sarajevo, "stog.yugo", stog_source).string();
    auto object = (sarajevo.path() / "stog.o").string();
    auto quiet = drive({"-c", "-O2", "--diagnostics=json", source, "-o", object});
    REQUIRE(quiet.exit == 0);
    CHECK(coded(parsed(quiet.err), "W0009").empty());
    auto enabled =
        drive({"-c", "-O2", "-Wunknown-stack", "--diagnostics=json", source, "-o", object});
    INFO(enabled.err);
    REQUIRE(enabled.exit == 0);
    std::map<std::string, std::string> messages;
    auto document = parsed(enabled.err);
    for (const auto* warning : coded(document, "W0009")) {
        messages[std::string(*warning->string_field("message"))] =
            warning->find("notes")->items()[0].string();
    }
    CHECK(messages.size() == 2);
    CHECK(messages["the stack use of 'Main.rekurzija' has no bound: recursion through "
                   "'Main.dubina'"] == "path: Main.rekurzija → Main.dubina");
    CHECK(messages["the stack use of 'Main.posredno' has no bound: an indirect call in "
                   "'Main.posredno'"] == "path: Main.posredno");
}

TEST_CASE("the driver checks stack options", "[stack]") {
    TempDirectory sarajevo;
    auto source = written(sarajevo, "stog.yugo", stog_source).string();
    for (std::string bad : {"--max-frame=", "--max-frame=-1", "--max-frame=2k"}) {
        auto result = drive({"-c", bad, source, "-o", (sarajevo.path() / "x.o").string()});
        CHECK(result.exit == 1);
        CHECK(contains(result.err, "error[E0001]: --max-frame takes a number of bytes"));
    }
    auto report = "--stack-usage=" + (sarajevo.path() / "r.json").string();
    for (std::string action : {"--check", "--emit-llvm", "--emit-mir", "--interpret"}) {
        CAPTURE(action);
        auto result = drive({action, report, source});
        CHECK(result.exit == 1);
        CHECK(contains(result.err, "--stack-usage measures generated code"));
    }
    auto unwritable = drive({"-c", "--stack-usage=" + (sarajevo.path() / "none/r.json").string(),
                             source, "-o", (sarajevo.path() / "x.o").string()});
    CHECK(unwritable.exit == 1);
    CHECK(contains(unwritable.err, "E0002"));
    auto program = written(sarajevo, "glavni.yugo", "func main() -> Int { return 67 }\n").string();
    auto executable = drive({report, program, "-o", (sarajevo.path() / "glavni").string()});
    INFO(executable.err);
    REQUIRE(executable.exit == 0);
    auto document = read_json(sarajevo.path() / "r.json");
    bool main = false;
    for (const auto& function : document.find("functions")->items()) {
        main |= function.string_field("symbol") == "main";
    }
    CHECK(main);
}

TEST_CASE("stack estimates follow the deepest path and stop at causes", "[stack]") {
    using stack::Cause;
    auto node = [](std::string symbol, std::optional<uint64_t> frame, std::vector<uint32_t> calls) {
        stack::Function function;
        function.symbol = std::move(symbol);
        function.frame = frame;
        function.calls = std::move(calls);
        return function;
    };
    SECTION("a diamond takes the deeper side") {
        std::vector<stack::Function> graph{node("a", 1, {1, 2}), node("b", 5, {3}),
                                           node("c", 2, {3}), node("d", 3, {})};
        auto estimates = stack::estimate(graph);
        CHECK(estimates[0].stack == 9u);
        CHECK(stack::path(estimates, 0) == std::vector<uint32_t>{0, 1, 3});
        CHECK(estimates[3].stack == 3u);
    }
    SECTION("recursion, indirect calls, dynamic and unmeasured frames have no bound") {
        std::vector<stack::Function> graph{
            node("ankara", 8, {1}), node("bursa", 8, {0}),          node("cetinje", 8, {0}),
            node("drina", 8, {3}),  node("edirne", 8, {}),          node("foca", 8, {4}),
            node("gacko", 8, {}),   node("hvar", std::nullopt, {}), node("izmir", 8, {6, 7})};
        graph[4].indirect = true;
        graph[6].dynamic = true;
        auto estimates = stack::estimate(graph);
        CHECK(estimates[0].cause == Cause::Recursion);
        CHECK(estimates[2].cause == Cause::Recursion);
        CHECK_FALSE(estimates[2].stack);
        CHECK(stack::describe(graph, estimates[2]).starts_with("recursion through '"));
        CHECK(estimates[3].cause == Cause::Recursion);
        CHECK(estimates[5].cause == Cause::Indirect);
        CHECK(stack::describe(graph, estimates[5]) == "an indirect call in 'edirne'");
        CHECK(stack::path(estimates, 5) == std::vector<uint32_t>{5, 4});
        CHECK(estimates[8].cause == Cause::Dynamic);
        CHECK(stack::describe(graph, estimates[8]) == "a dynamic frame in 'gacko'");
        CHECK(stack::describe(graph, estimates[7]) == "no measured frame for 'hvar'");
    }
    SECTION("a deep chain needs no native recursion") {
        std::vector<stack::Function> graph;
        const uint32_t count = 200000;
        for (uint32_t i = 0; i < count; ++i) {
            graph.push_back(
                node("f" + std::to_string(i), 16,
                     i + 1 < count ? std::vector<uint32_t>{i + 1} : std::vector<uint32_t>{}));
        }
        auto estimates = stack::estimate(graph);
        CHECK(estimates[0].stack == uint64_t{16} * count);
        CHECK(stack::path(estimates, 0).size() == count);
    }
    SECTION("an empty module and the report document") {
        CHECK(stack::estimate({}).empty());
        std::vector<stack::Function> graph{node("zeta", 32, {}), node("bitola", 16, {0})};
        graph[1].name = "Main.bitola";
        graph[1].location = stack::Location{"bitola.yugo", 6, 7};
        graph[1].external = {"memset", "memcpy", "memset"};
        auto document =
            stack::report({"aarch64-unknown-none-elf", 2, 1024}, graph, stack::estimate(graph));
        CHECK(document.dump() ==
              R"({"version":1,"target":"aarch64-unknown-none-elf","optimization":2,"limit":1024,)"
              R"("functions":[{"symbol":"bitola","name":"Main.bitola","location":{"file":)"
              R"("bitola.yugo","line":6,"column":7},"frame":16,"dynamic":false,"calls":["zeta"],)"
              R"("tail_calls":[],"external":["memcpy","memset"],"indirect":false,"stack":48,)"
              R"("unknown":null,"path":["bitola","zeta"]},{"symbol":"zeta","name":null,)"
              R"("location":null,"frame":32,"dynamic":false,"calls":[],"tail_calls":[],)"
              R"("external":[],"indirect":false,)"
              R"("stack":32,"unknown":null,"path":["zeta"]}]})");
    }
}
#endif
