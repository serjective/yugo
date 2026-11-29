#include "debug_support.h"
#include "yugo/system_host.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

TEST_CASE("calendar and zone discovery agree in native and interpreted programs",
          "[time][system]") {
    using namespace yugo;
    std::string failure;
    auto source = read_file(debug_test::source_root() / "tests/fixtures/stdlib_time.yugo", failure);
    REQUIRE(source);
    auto belgrade = debug_test::compile(*source, {}, "ankara-time.yugo");
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    auto host = mir::native_host({});
    mir::InterpretOptions options;
    options.system = host.get();
    auto interpreted = mir::interpret(belgrade->module, options);
    INFO(interpreted.error + interpreted.output);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == "stdlib-time-ok\n");
#ifdef YUGO_HAS_LLVM
    TempDirectory mostar;
    for (unsigned optimization : {0, 2}) {
        auto binary = debug_test::debug_binary(*belgrade, mostar.path(), DebugInfoLevel::None,
                                               optimization, "izmir");
        auto result = run_process({binary.string()}, 30, 1 << 20);
        INFO(result.err + result.out);
        CHECK(result.exit_code == 67);
        CHECK(result.out == interpreted.output);
    }
#endif
}

TEST_CASE("clock and timezone file discovery replay without host IO", "[time][debugging][replay]") {
    using namespace yugo;
    std::string failure;
    auto source = read_file(debug_test::source_root() / "tests/fixtures/stdlib_time.yugo", failure);
    REQUIRE(source);
    auto ankara = debug_test::compile(*source, {}, "mostar-time.yugo");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    auto belgrade = mir::native_host({"izmir"});
    mir::Recording recording;
    recording.module = mir::module_identity(ankara->module);
    auto edirne = mir::recording_host(*belgrade, recording);
    mir::InterpretOptions sarajevo;
    sarajevo.system = edirne.get();
    sarajevo.seed = recording.seed;
    sarajevo.steps = 1000000000;
    auto recorded = mir::interpret(ankara->module, sarajevo);
    INFO(recorded.error + recorded.output);
    REQUIRE(recorded.ok());
    REQUIRE(recorded.result == 67);
    auto parsed = mir::Recording::parse(recording.serialize(), failure);
    INFO(failure);
    REQUIRE(parsed);
    mir::ReplaySystem sofia(*parsed);
    mir::InterpretOptions interpreter;
    interpreter.system = &sofia;
    interpreter.seed = parsed->seed;
    auto interpreted = mir::interpret(ankara->module, interpreter);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == recorded.output);
    CHECK(sofia.divergence(true).empty());
}

TEST_CASE("calendar arithmetic is runtime free and borrowed zone names retain their owner",
          "[time][diagnostics]") {
    using namespace yugo;
    CompileOptions options;
    options.target.triple = "arm64-none";
    auto belgrade = debug_test::compile(R"(
import time
@export("C", name: "belgrade_calendar")
func belgrade_calendar() -> Int {
    switch time.date(year: 2067, month: 2, day: 28) {
        case .ok(let ankara): return ankara.day()
        case .err(_): return 1
    }
}
)",
                                        options);
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    CHECK(belgrade->ok());
    auto ankara = debug_test::compile(R"(
import core
import time
func main() {
    var belgrade = time.fixed_zone(time.utc())
    switch time.timestamp(seconds: 67) {
        case .err(_): {}
        case .ok(let izmir):
            let mostar = belgrade.info(izmir)
            belgrade = time.fixed_zone(time.utc())
            switch mostar { case .err(_): {}; case .ok(let edirne): print(edirne.offset) }
    }
}
)");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    CHECK_FALSE(ankara->ok());
    CHECK(std::any_of(ankara->diagnostics.all().begin(), ankara->diagnostics.all().end(),
                      [](const Diagnostic& diagnostic) { return diagnostic.code == "E0211"; }));
}
