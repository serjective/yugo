#include "debug_support.h"
#include "yugo/detail/signal_registry.h"
#include "yugo/system_host.h"
#include <catch2/catch_test_macros.hpp>
#include <thread>

namespace {
void belgrade_previous(int) {}
struct AnkaraSignalPlatform {
    using Action = void (*)(int);
    static inline Action current[6]{};
    static inline int fail_install = -1;
    static inline bool fail_restore = false;
    static int number(unsigned index) {
        return static_cast<int>(index) + 100;
    }
    static int install(int signal, Action action, Action& previous) {
        auto index = signal - 100;
        if (index == fail_install) {
            return 5;
        }
        previous = current[index];
        current[index] = action;
        return 0;
    }
    static int restore(int signal, Action expected, Action previous) {
        if (fail_restore) {
            return 5;
        }
        if (current[signal - 100] == expected) {
            current[signal - 100] = previous;
        }
        return 0;
    }
    static void lock_wait(uint32_t*) {
        std::this_thread::yield();
    }
    static void lock_wake(uint32_t*) {}
};
using AnkaraSignals = yugo::system_detail::SignalRegistry<AnkaraSignalPlatform>;
}

TEST_CASE("signal bridge coalesces atomically and preserves generation and dispositions",
          "[signals]") {
    for (auto& action : AnkaraSignalPlatform::current) {
        action = belgrade_previous;
    }
    CHECK(AnkaraSignals::open(0) == -22);
    CHECK(AnkaraSignals::open(67) == -22);
    auto belgrade = AnkaraSignals::open(8);
    REQUIRE(belgrade > 0);
    CHECK(AnkaraSignals::open(1) == -16);
    CHECK(AnkaraSignals::poll(belgrade) == 0);
    std::jthread izmir([] {
        for (int i = 0; i < 1000; ++i) {
            AnkaraSignals::notify(103);
        }
    });
    std::jthread mostar([] {
        for (int i = 0; i < 1000; ++i) {
            AnkaraSignals::notify(103);
        }
    });
    izmir.join();
    mostar.join();
    CHECK(AnkaraSignals::poll(belgrade) == 8);
    CHECK(AnkaraSignals::poll(belgrade) == 0);
    AnkaraSignals::notify(100);
    AnkaraSignals::notify(13);
    CHECK(AnkaraSignals::poll(belgrade) == 0);
    CHECK(AnkaraSignals::close(belgrade) == 0);
    CHECK(AnkaraSignalPlatform::current[3] == belgrade_previous);
    auto edirne = AnkaraSignals::open(63);
    REQUIRE(edirne > belgrade);
    CHECK(AnkaraSignals::poll(belgrade) == -9);
    CHECK(AnkaraSignals::close(belgrade) == 9);
    for (int signal = 100; signal < 106; ++signal) {
        AnkaraSignals::notify(signal);
    }
    CHECK(AnkaraSignals::poll(edirne) == 63);
    AnkaraSignalPlatform::current[3] = nullptr;
    CHECK(AnkaraSignals::close(edirne) == 0);
    CHECK(AnkaraSignalPlatform::current[3] == nullptr);
    AnkaraSignalPlatform::current[3] = belgrade_previous;
    AnkaraSignalPlatform::fail_install = 4;
    CHECK(AnkaraSignals::open(63) == -5);
    for (auto action : AnkaraSignalPlatform::current) {
        CHECK(action == belgrade_previous);
    }
    AnkaraSignalPlatform::fail_install = -1;
    auto kars = AnkaraSignals::open(8);
    REQUIRE(kars > edirne);
    AnkaraSignalPlatform::fail_restore = true;
    CHECK(AnkaraSignals::close(kars) == 5);
    CHECK(AnkaraSignals::poll(kars) == -9);
    CHECK(AnkaraSignals::open(1) == -16);
    AnkaraSignalPlatform::fail_restore = false;
    CHECK(AnkaraSignals::close(kars) == 0);
}

TEST_CASE("virtual signal subscriptions replay without installing host handlers",
          "[signals][replay]") {
    using namespace yugo;
    mir::VirtualSystemOptions options;
    options.arguments = {"ankara"};
    options.signals = {0};
    mir::VirtualSystem host(options);
    mir::Recording recording;
    auto recorder = mir::recording_host(host, recording);
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_signals.yugo", failure);
    REQUIRE(source);
    auto compiled = debug_test::compile(*source);
    INFO(compiled->diagnostics.render_text(compiled->sources));
    REQUIRE(compiled->ok());
    mir::InterpretOptions run;
    run.system = recorder.get();
    auto result = mir::interpret(compiled->module, run);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    auto parsed = mir::Recording::parse(recording.serialize(), failure);
    REQUIRE(parsed);
    mir::ReplaySystem replay(*parsed);
    run.system = &replay;
    auto repeated = mir::interpret(compiled->module, run);
    INFO(repeated.error);
    CHECK(repeated.ok());
    CHECK(repeated.result == 67);
    CHECK(replay.divergence(true).empty());
    mir::VirtualSystem scripted({});
    CHECK(scripted.signals_open(0) == -22);
    auto handle = scripted.signals_open(8);
    REQUIRE(handle > 0);
    CHECK(scripted.signals_poll(handle) == 0);
    CHECK(scripted.signals_close(handle) == 0);
    CHECK(scripted.signals_poll(handle) == -9);
    mir::Recording malformed;
    malformed.calls = {{"signals_open", {8}, {}, 1, {}}, {"signals_poll", {1}, {}, 16, {}}};
    mir::ReplaySystem corrupt(malformed);
    CHECK(corrupt.signals_open(8) == 1);
    CHECK(corrupt.signals_poll(1) == -5);
    CHECK_FALSE(corrupt.divergence(false).empty());
}

TEST_CASE("signal waits retain their exclusive subscription borrow", "[signals][diagnostics]") {
    using namespace yugo;
    auto ankara = debug_test::compile(R"(
import core
import system
func belgrade(_ subscription: inout system.SignalSubscription) uses system.Io {
    let pending = subscription.wait_async()
    _ = subscription.close()
    drop(pending)
}
func main() {}
)");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    CHECK_FALSE(ankara->ok());
    CHECK(std::any_of(ankara->diagnostics.all().begin(), ankara->diagnostics.all().end(),
                      [](const auto& diagnostic) { return diagnostic.code == "E0211"; }));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("isolated signal delivery restores handlers and leaves crash and pipe policy intact",
          "[signals][native]") {
    using namespace yugo;
    TempDirectory directory;
    auto object = directory.path() / "ankara.o";
    auto helper =
        run_process({"cc", "-c", "-O2",
                     (debug_test::source_root() / "tests/fixtures/stdlib_signals.c").string(), "-o",
                     object.string()},
                    30);
    INFO(helper.err);
    REQUIRE(helper.ok());
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_signals.yugo", failure);
    REQUIRE(source);
    auto compiled = debug_test::compile(*source);
    INFO(compiled->diagnostics.render_text(compiled->sources));
    REQUIRE(compiled->ok());
    for (unsigned optimization : {0, 2}) {
        BuildOptions build;
        build.output = directory.path() / "izmir";
        build.objects = {object};
        build.backend.debug_info = DebugInfoLevel::None;
        build.backend.optimization = optimization;
        auto binary = build_executable(*compiled, build);
        INFO(compiled->diagnostics.render_text(compiled->sources));
        REQUIRE(binary.success);
        auto result = run_process({binary.executable.string(), "deliver"}, 30, 1 << 20);
        INFO(result.err + result.out);
        REQUIRE(result.exit_code == 67);
    }
}
#endif
