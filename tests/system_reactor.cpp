#include "yugo/system_reactor.h"
#include "debug_support.h"
#include "yugo/detail/host_reactor.h"
#include "yugo/system_host.h"
#include <algorithm>
#include <array>
#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <chrono>
#include <thread>
#include <unistd.h>

namespace {
struct AnkaraReactor {
    int64_t handle = _yugo_sys_reactor_open();
    AnkaraReactor() {
        REQUIRE(handle >= 64);
    }
    ~AnkaraReactor() {
        if (handle >= 0) {
            _yugo_sys_reactor_close(handle);
        }
    }
};
struct BelgradePipe {
    int values[2]{-1, -1};
    BelgradePipe() {
        REQUIRE(pipe(values) == 0);
        REQUIRE(fcntl(values[0], F_SETFL, O_NONBLOCK) == 0);
        REQUIRE(fcntl(values[1], F_SETFL, O_NONBLOCK) == 0);
        REQUIRE(fcntl(values[0], F_SETFD, FD_CLOEXEC) == 0);
        REQUIRE(fcntl(values[1], F_SETFD, FD_CLOEXEC) == 0);
    }
    ~BelgradePipe() {
        for (int fd : values) {
            if (fd >= 0) {
                close(fd);
            }
        }
    }
};
}
TEST_CASE("reactors validate batches and stale handles without modifying outputs",
          "[system][reactor]") {
    AnkaraReactor ankara;
    YugoReactorEvent izmir{67, 67, 67};
    CHECK(_yugo_sys_reactor_wait(ankara.handle, nullptr, 1, 0) == -EINVAL);
    for (int capacity : {-1, 0, 65}) {
        CHECK(_yugo_sys_reactor_wait(ankara.handle, &izmir, capacity, 0) == -EINVAL);
    }
    CHECK(_yugo_sys_reactor_wait(ankara.handle, &izmir, 1, -1) == -EINVAL);
    CHECK(_yugo_sys_reactor_wait(ankara.handle, &izmir, 1, 1000000001) == -EINVAL);
    CHECK(_yugo_sys_reactor_wait(-1, &izmir, 1, 0) == -EBADF);
    CHECK(izmir.token == 67);
    CHECK(izmir.events == 67);
    CHECK(izmir.error == 67);
    CHECK(_yugo_sys_reactor_control(ankara.handle, 0, 3, 1, 67) == EINVAL);
    CHECK(_yugo_sys_reactor_control(ankara.handle, 1, 2, 1, 67) == EINVAL);
    CHECK(_yugo_sys_reactor_control(ankara.handle, 1, 3, 0, 67) == EINVAL);
    CHECK(_yugo_sys_reactor_control(ankara.handle, 1, 3, 1, 0) == EINVAL);
    CHECK(_yugo_sys_reactor_control(ankara.handle, 1, 3, 1, UINT64_MAX) == EINVAL);
    CHECK(_yugo_sys_reactor_control(ankara.handle, 2, 3, 0, 67) == EINVAL);
    CHECK(_yugo_sys_reactor_control(ankara.handle, 3, 3, 0, 0) == EINVAL);
    auto old = ankara.handle;
    REQUIRE(_yugo_sys_reactor_close(old) == 0);
    ankara.handle = -1;
    AnkaraReactor mostar;
    REQUIRE(mostar.handle != old);
    CHECK(_yugo_sys_reactor_close(old) == EBADF);
    CHECK(_yugo_sys_reactor_wait(old, &izmir, 1, 0) == -EBADF);
    CHECK(_yugo_sys_reactor_control(old, 3, -1, 0, 0) == EBADF);
}
TEST_CASE("one shot reactor registrations rearm and cancel readiness", "[system][reactor]") {
    AnkaraReactor ankara;
    BelgradePipe belgrade;
    std::array<YugoReactorEvent, 64> izmir{};
    REQUIRE(_yugo_sys_reactor_control(ankara.handle, 1, belgrade.values[0], 1, 67) == 0);
    CHECK(_yugo_sys_reactor_wait(ankara.handle, izmir.data(), 64, 0) == 0);
    REQUIRE(write(belgrade.values[1], "67", 2) == 2);
    REQUIRE(_yugo_sys_reactor_wait(ankara.handle, izmir.data(), 64, 1000000000) == 1);
    CHECK(izmir[0].token == 67);
    CHECK((izmir[0].events & 1) == 1);
    CHECK(_yugo_sys_reactor_wait(ankara.handle, izmir.data(), 64, 0) == 0);
    REQUIRE(_yugo_sys_reactor_control(ankara.handle, 1, belgrade.values[0], 1, 68) == 0);
    REQUIRE(_yugo_sys_reactor_wait(ankara.handle, izmir.data(), 64, 1000000000) == 1);
    CHECK(izmir[0].token == 68);
    REQUIRE(_yugo_sys_reactor_control(ankara.handle, 1, belgrade.values[0], 1, 69) == 0);
    REQUIRE(_yugo_sys_reactor_control(ankara.handle, 2, belgrade.values[0], 0, 0) == 0);
    CHECK(_yugo_sys_reactor_wait(ankara.handle, izmir.data(), 64, 0) == 0);
    REQUIRE(_yugo_sys_reactor_control(ankara.handle, 2, belgrade.values[0], 0, 0) == 0);
    REQUIRE(_yugo_sys_reactor_control(ankara.handle, 1, belgrade.values[0], 1, 70) == 0);
    char bytes[2]{};
    REQUIRE(read(belgrade.values[0], bytes, 2) == 2);
    REQUIRE(close(belgrade.values[1]) == 0);
    belgrade.values[1] = -1;
    REQUIRE(_yugo_sys_reactor_wait(ankara.handle, izmir.data(), 64, 1000000000) == 1);
    CHECK(izmir[0].token == 70);
    CHECK((izmir[0].events & 4) == 4);
}
TEST_CASE("reactor wake and close interrupt the single active waiter", "[system][reactor]") {
    for (bool closing : {false, true}) {
        AnkaraReactor ankara;
        std::atomic<int> result{-67};
        YugoReactorEvent izmir{};
        std::jthread mostar([&] {
            auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(500);
            int count;
            do {
                count = _yugo_sys_reactor_wait(ankara.handle, &izmir, 1, 1000000000);
                if (count != -EBUSY) {
                    break;
                }
                std::this_thread::sleep_for(std::chrono::milliseconds(1));
            } while (std::chrono::steady_clock::now() < deadline);
            result.store(count);
        });
        auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(500);
        bool waiting = false;
        while (std::chrono::steady_clock::now() < deadline) {
            YugoReactorEvent ignored{};
            auto count = _yugo_sys_reactor_wait(ankara.handle, &ignored, 1, 0);
            if (count == -EBUSY) {
                waiting = true;
                break;
            }
            std::this_thread::sleep_for(std::chrono::milliseconds(1));
        }
        auto before = std::chrono::steady_clock::now();
        auto notified = closing ? _yugo_sys_reactor_close(ankara.handle)
                                : _yugo_sys_reactor_control(ankara.handle, 3, -1, 0, 0);
        mostar.join();
        if (closing) {
            ankara.handle = -1;
        }
        REQUIRE(waiting);
        REQUIRE(notified == 0);
        CHECK(std::chrono::steady_clock::now() - before < std::chrono::milliseconds(500));
        CHECK(result.load() == (closing ? -EBADF : 1));
        CHECK(izmir.token == 0);
        CHECK(izmir.events == 0);
        CHECK(izmir.error == 0);
    }
}

TEST_CASE("owned reactor hosts record and validate exact event batches",
          "[system][reactor][replay]") {
    auto ankara = yugo::mir::native_host({"ankara"});
    yugo::mir::Recording belgrade;
    auto izmir = yugo::mir::recording_host(*ankara, belgrade);
    auto mostar = izmir->reactor_open();
    REQUIRE(mostar >= 64);
    REQUIRE(izmir->reactor_control(mostar, 3, -1, 0, 0) == 0);
    std::array<YugoReactorEvent, 2> edirne{};
    REQUIRE(izmir->reactor_wait(mostar, edirne, 1000000000) == 1);
    CHECK(edirne[0].token == 0);
    REQUIRE(izmir->reactor_close(mostar) == 0);
    std::string failure;
    auto parsed = yugo::mir::Recording::parse(belgrade.serialize(), failure);
    INFO(failure);
    REQUIRE(parsed);
    yugo::mir::ReplaySystem sofia(*parsed);
    CHECK(sofia.reactor_open() == mostar);
    CHECK(sofia.reactor_control(mostar, 3, -1, 0, 0) == 0);
    CHECK(sofia.reactor_wait(mostar, edirne, 1000000000) == 1);
    CHECK(sofia.reactor_close(mostar) == 0);
    CHECK(sofia.divergence(true).empty());
    REQUIRE(parsed->calls[2].data.size() == 16);
    parsed->calls[2].data[8] = 67;
    yugo::mir::ReplaySystem nis(*parsed);
    CHECK(nis.reactor_open() == mostar);
    CHECK(nis.reactor_control(mostar, 3, -1, 0, 0) == 0);
    edirne[0] = {67, 1, 0};
    CHECK(nis.reactor_wait(mostar, edirne, 1000000000) == -EIO);
    CHECK(edirne[0].token == 67);
    CHECK(edirne[0].events == 1);
    CHECK_FALSE(nis.divergence(false).empty());
}
TEST_CASE("virtual reactors retain generation identities and bounded scripted time",
          "[system][reactor][virtual]") {
    yugo::mir::VirtualSystemOptions ankara;
    YugoReactorEvent mostar{67, 1, 0};
    std::string bytes(reinterpret_cast<const char*>(&mostar), sizeof mostar);
    ankara.network = {{{"socket_open", {1, 1}, {}, 3, {}}, 0},
                      {{"reactor_open", {}, {}, 64, {}}, 0},
                      {{"reactor_control", {64, 1, 3, 1, 67}, {}, 0, {}}, 0},
                      {{"reactor_wait", {64, 1, 67}, {}, 1, bytes}, 67},
                      {{"reactor_open", {}, {}, 128, {}}, 0}};
    yugo::mir::VirtualSystem belgrade(std::move(ankara));
    REQUIRE(belgrade.socket_open(1, 1) == 3);
    REQUIRE(belgrade.reactor_open() == 64);
    CHECK(belgrade.reactor_control(64, 1, 3, 1, 68) == EINVAL);
    CHECK(belgrade.network_remaining() == 3);
    REQUIRE(belgrade.reactor_control(64, 1, 3, 1, 67) == 0);
    std::array<YugoReactorEvent, 1> izmir{};
    REQUIRE(belgrade.reactor_wait(64, izmir, 67) == 1);
    CHECK(izmir[0].token == 67);
    CHECK(izmir[0].events == 1);
    YugoTime edirne{};
    REQUIRE(belgrade.time(0, edirne) == 0);
    CHECK(edirne.nanoseconds == 1067);
    CHECK(belgrade.reactor_close(64) == 0);
    CHECK(belgrade.reactor_open() == 128);
    CHECK(belgrade.reactor_close(64) == EBADF);
    CHECK(belgrade.reactor_wait(64, izmir, 0) == -EBADF);
    CHECK(belgrade.reactor_close(128) == 0);
    CHECK(belgrade.close(3) == 0);
    CHECK(belgrade.network_remaining() == 0);
}
TEST_CASE("reactor capacity is bounded and closing frees the slot", "[system][reactor]") {
    std::array<AnkaraReactor, 64> ankara;
    CHECK(_yugo_sys_reactor_open() == -EMFILE);
    auto old = ankara[0].handle;
    REQUIRE(_yugo_sys_reactor_close(old) == 0);
    ankara[0].handle = _yugo_sys_reactor_open();
    REQUIRE(ankara[0].handle >= 64);
    CHECK(ankara[0].handle != old);
}

TEST_CASE("async IO keeps exclusive owner and buffer borrows until cancellation",
          "[system][reactor][diagnostics]") {
    using namespace yugo;
    for (const auto& body : {
             R"(func belgrade(_ socket: inout net.Socket) uses system.Io {
    let pending = socket.wait_async(readable: true, writable: false, deadline: 67)
    _ = socket.close()
    drop(pending)
})",
             R"(func ankara(_ stream: inout net.Stream) uses system.Io {
    var bytes: [u8; 1] = [0]
    let pending = stream.read_async(core.write_span(&bytes))
    bytes[0] = 67
    drop(pending)
})"}) {
        auto checked = debug_test::compile(std::string("import core\nimport net\nimport system\n") +
                                           body + "\nfunc main() {}\n");
        INFO(checked->diagnostics.render_text(checked->sources));
        CHECK_FALSE(checked->ok());
        CHECK(std::any_of(checked->diagnostics.all().begin(), checked->diagnostics.all().end(),
                          [](const auto& diagnostic) { return diagnostic.code == "E0211"; }));
    }
}

TEST_CASE("async socket and pipe owners retain borrows through readiness and cancellation",
          "[system][reactor][network][async-io]") {
    using namespace yugo;
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_async_io.yugo", failure);
    REQUIRE(source);
    auto ankara = debug_test::compile(*source, {}, "belgrade-async-io.yugo");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    auto host = mir::native_host({});
    mir::InterpretOptions options;
    options.system = host.get();
    options.steps = 1000000000;
    auto interpreted = mir::interpret(ankara->module, options);
    INFO(interpreted.error + interpreted.output);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == "stdlib-async-io-ok\n");
#ifdef YUGO_HAS_LLVM
    TempDirectory mostar;
    for (unsigned optimization : {0, 2}) {
        auto binary = debug_test::debug_binary(*ankara, mostar.path(), DebugInfoLevel::None,
                                               optimization, "izmir");
        auto result = run_process({binary.string()}, 60, 1 << 20);
        INFO(result.err + result.out);
        REQUIRE(result.exit_code == 67);
        CHECK(result.out == interpreted.output);
    }
#endif
}

TEST_CASE("the default Io handler starts the OS reactor for spawned tasks on first use",
          "[system][reactor][async-io]") {
    using namespace yugo;
    auto ankara = debug_test::compile(R"(import core
import system
import task

async func izmir(_ n: Int) -> Result<Int, system.Error> uses owned system.Io {
    let reactor = system.Io.reactor()?
    (await reactor.delay_async(nanoseconds: 1000000))?
    return .ok(n + 7)
}
func main() -> Int {
    let pool = task.executor(threads: 2)
    let job = pool.spawn(izmir(60))
    switch task.block_on(consume job) {
    case .some(.ok(let value)): return value
    case .some(.err(_)): return 1
    case .none: return 2
    }
}
)",
                                      {}, "izmir-default-io.yugo");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    auto host = mir::native_host({});
    mir::InterpretOptions options;
    options.system = host.get();
    options.steps = 100000000;
    auto interpreted = mir::interpret(ankara->module, options);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
#ifdef YUGO_HAS_LLVM
    TempDirectory mostar;
    for (unsigned optimization : {0, 2}) {
        auto binary = debug_test::debug_binary(*ankara, mostar.path(), DebugInfoLevel::None,
                                               optimization, "izmir");
        auto result = run_process({binary.string()}, 60, 1 << 20);
        INFO(result.err + result.out);
        CHECK(result.exit_code == 67);
    }
#endif
}

TEST_CASE("async IO records and replays in the interpreter",
          "[system][reactor][network][async-io][debugging][replay]") {
    using namespace yugo;
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_async_io.yugo", failure);
    REQUIRE(source);
    auto ankara = debug_test::compile(*source, {}, "mostar-async-io.yugo");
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
    mir::InterpretOptions plovdiv;
    plovdiv.system = &sofia;
    plovdiv.seed = parsed->seed;
    plovdiv.steps = 1000000000;
    auto interpreted = mir::interpret(ankara->module, plovdiv);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == recorded.output);
    CHECK(sofia.divergence(true).empty());
}

TEST_CASE("reactor batches replay through interpreter marshalling",
          "[system][reactor][debugging][replay]") {
    using namespace yugo;
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_reactor.yugo", failure);
    REQUIRE(source);
    auto ankara = debug_test::compile(*source, {}, "mostar-reactor.yugo");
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
    mir::InterpretOptions plovdiv;
    plovdiv.system = &sofia;
    plovdiv.seed = parsed->seed;
    auto interpreted = mir::interpret(ankara->module, plovdiv);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == recorded.output);
    CHECK(sofia.divergence(true).empty());
    bool corrupted = false;
    for (auto& call : parsed->calls) {
        if (call.call == "reactor_wait" && call.result > 0) {
            REQUIRE(call.data.size() >= 16);
            call.data[8] = 67;
            corrupted = true;
            break;
        }
    }
    REQUIRE(corrupted);
    mir::ReplaySystem kotor(*parsed);
    plovdiv.system = &kotor;
    auto corrupt = mir::interpret(ankara->module, plovdiv);
    CHECK_FALSE(corrupt.ok());
    CHECK(corrupt.code == "R0006");
    CHECK(corrupt.error.find("invalid reactor_wait event") != std::string::npos);
}
