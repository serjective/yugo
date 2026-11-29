#include "yugo/system_terminal.h"
#include "debug_support.h"
#include "yugo/system_host.h"
#include <catch2/catch_test_macros.hpp>
#include <cstring>
#include <fcntl.h>
#include <stdlib.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <unistd.h>

namespace {
struct BelgradeTerminal {
    int master = -1, slave = -1;
    std::string path;
    YugoTerminalSettings original{};
    BelgradeTerminal() {
        master = posix_openpt(O_RDWR | O_NOCTTY);
        REQUIRE(master >= 0);
        REQUIRE(fcntl(master, F_SETFD, FD_CLOEXEC) == 0);
        REQUIRE(grantpt(master) == 0);
        REQUIRE(unlockpt(master) == 0);
        auto name = ptsname(master);
        REQUIRE(name);
        path = name;
        slave = open(path.c_str(), O_RDWR | O_NOCTTY | O_CLOEXEC);
        REQUIRE(slave >= 0);
        termios settings{};
        REQUIRE(tcgetattr(slave, &settings) == 0);
        settings.c_lflag |= ECHO | ICANON | ISIG;
        REQUIRE(tcsetattr(slave, TCSANOW, &settings) == 0);
        winsize size{67, 89, 0, 0};
        REQUIRE(ioctl(slave, TIOCSWINSZ, &size) == 0);
        REQUIRE(_yugo_sys_terminal_get(slave, &original) == 0);
    }
    ~BelgradeTerminal() {
        if (slave >= 0) {
            close(slave);
        }
        if (master >= 0) {
            close(master);
        }
    }
    void restored() {
        YugoTerminalSettings current{};
        REQUIRE(_yugo_sys_terminal_get(slave, &current) == 0);
        // Darwin sets PENDIN when returning to canonical mode. It describes
        // pending input reprocessing, not a user setting lost by restoration.
        auto expected = original;
        current.local &= ~uint64_t(PENDIN);
        expected.local &= ~uint64_t(PENDIN);
        CHECK(std::memcmp(&current, &expected, sizeof current) == 0);
    }
};
}

TEST_CASE("terminal snapshots preserve settings and reject malformed inputs",
          "[terminal][system]") {
    BelgradeTerminal belgrade;
    REQUIRE(_yugo_sys_terminal_is(belgrade.slave) == 1);
    CHECK(_yugo_sys_terminal_is(-1) == -EBADF);
    YugoTerminalSize size{};
    REQUIRE(_yugo_sys_terminal_size(belgrade.slave, &size) == 0);
    CHECK(size.rows == 67);
    CHECK(size.columns == 89);
    CHECK(_yugo_sys_terminal_size(-1, &size) == EBADF);
    CHECK(_yugo_sys_terminal_get(belgrade.slave, nullptr) == EINVAL);
    CHECK(_yugo_sys_terminal_size(belgrade.slave, nullptr) == EINVAL);
    CHECK(_yugo_sys_terminal_set(belgrade.slave, nullptr, 0) == EINVAL);
    CHECK(_yugo_sys_terminal_set(belgrade.slave, &belgrade.original, 3) == EINVAL);
    for (unsigned field : {0, 1, 2, 3}) {
        auto broken = belgrade.original;
        if (field == 0) {
            broken.count = 67;
        }
        if (field == 1) {
            broken.platform = 67;
        }
        if (field == 2) {
            broken.reserved = 67;
        }
        if (field == 3) {
            broken.characters[31] = 67;
        }
        CHECK(_yugo_sys_terminal_set(belgrade.slave, &broken, 0) == EINVAL);
    }
    int null_file = open("/dev/null", O_RDWR | O_CLOEXEC);
    REQUIRE(null_file >= 0);
    CHECK(_yugo_sys_terminal_is(null_file) == 0);
    auto error = _yugo_sys_terminal_get(null_file, &belgrade.original);
    CHECK((error == ENOTTY || error == ENODEV));
    close(null_file);
    belgrade.restored();
    CHECK(_yugo_sys_standard_file(-1) == -EINVAL);
    CHECK(_yugo_sys_standard_file(3) == -EINVAL);
    auto duplicate = _yugo_sys_standard_file(1);
    REQUIRE(duplicate >= 3);
    CHECK((fcntl(static_cast<int>(duplicate), F_GETFD) & FD_CLOEXEC) != 0);
    close(static_cast<int>(duplicate));
    CHECK(fcntl(1, F_GETFD) >= 0);
}

TEST_CASE("virtual terminals record raw mode and restore their owned stream",
          "[terminal][replay]") {
    using namespace yugo;
    mir::VirtualSystemOptions options;
    options.arguments = {"ankara"};
    options.terminals[1] = mir::VirtualTerminal{};
    options.terminals[1]->size = {67, 89, 0, 0};
    mir::VirtualSystem host(options);
    mir::Recording recording;
    auto recorder = mir::recording_host(host, recording);
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_terminal.yugo", failure);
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
    CHECK(host.standard_output() == "balkan");
    YugoTerminalSettings restored{};
    REQUIRE(host.terminal_get(1, restored) == 0);
    CHECK(std::memcmp(&restored, &options.terminals[1]->settings, sizeof restored) == 0);
    auto parsed = mir::Recording::parse(recording.serialize(), failure);
    INFO(failure);
    REQUIRE(parsed);
    mir::ReplaySystem replay(*parsed);
    run.system = &replay;
    auto repeated = mir::interpret(compiled->module, run);
    INFO(repeated.error);
    CHECK(repeated.ok());
    CHECK(repeated.result == 67);
    CHECK(replay.divergence(true).empty());
    for (auto& call : parsed->calls) {
        if (call.call == "terminal_get" && call.result == 0) {
            call.data[88] = 67;
            break;
        }
    }
    mir::ReplaySystem malformed(*parsed);
    run.system = &malformed;
    CHECK_FALSE(mir::interpret(compiled->module, run).ok());
    CHECK_FALSE(malformed.divergence(false).empty());
}

TEST_CASE("raw terminal transfer invalidates the original file owner", "[terminal][diagnostics]") {
    using namespace yugo;
    auto ankara = debug_test::compile(R"(
import core
import system
func belgrade(_ source: system.File) {
    var file = consume source
    let izmir_guard = (consume file).raw_terminal()
    _ = file.close()
    drop(izmir_guard)
}
func main() {}
)");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    CHECK_FALSE(ankara->ok());
    CHECK(std::any_of(ankara->diagnostics.all().begin(), ankara->diagnostics.all().end(),
                      [](const auto& diagnostic) { return diagnostic.code == "E0221"; }));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("raw terminal guards restore isolated PTYs in native execution", "[terminal][native]") {
    using namespace yugo;
    TempDirectory directory;
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_terminal.yugo", failure);
    REQUIRE(source);
    auto compiled = debug_test::compile(*source);
    INFO(compiled->diagnostics.render_text(compiled->sources));
    REQUIRE(compiled->ok());
    for (unsigned optimization : {0, 2}) {
        BelgradeTerminal terminal;
        auto binary = debug_test::debug_binary(*compiled, directory.path(), DebugInfoLevel::None,
                                               optimization);
        auto result = run_process({binary.string(), terminal.path}, 30, 1 << 20);
        INFO(result.err + result.out);
        REQUIRE(result.exit_code == 67);
        terminal.restored();
    }
}
#endif
