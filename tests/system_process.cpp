#include "yugo/system_process.h"
#include "collection_support.h"
#include "yugo/detail/child_registry.h"
#include "yugo/system.h"
#include "yugo/system_host.h"
#include <array>
#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <cerrno>
#include <chrono>
#include <fcntl.h>
#include <signal.h>
#include <string>
#include <sys/wait.h>
#include <thread>
#include <unistd.h>
#include <vector>

namespace {
std::vector<uint8_t> belgrade_request(std::string_view program,
                                      const std::vector<std::string>& args,
                                      const std::vector<std::string>& env = {},
                                      std::string_view cwd = {},
                                      std::array<uint32_t, 3> modes = {1, 2, 2}) {
    std::vector<uint8_t> bytes;
    uint32_t header[] = {1,
                         static_cast<uint32_t>(args.size()),
                         static_cast<uint32_t>(env.size()),
                         modes[0],
                         modes[1],
                         modes[2],
                         static_cast<uint32_t>(program.size() + 1),
                         cwd.empty() ? 0 : static_cast<uint32_t>(cwd.size() + 1)};
    for (auto word : header) {
        for (unsigned i = 0; i < 4; ++i) {
            bytes.push_back(static_cast<uint8_t>(word >> (i * 8)));
        }
    }
    auto append = [&](std::string_view text) {
        bytes.insert(bytes.end(), text.begin(), text.end());
        bytes.push_back(0);
    };
    append(program);
    if (!cwd.empty()) {
        append(cwd);
    }
    for (auto& arg : args) {
        append(arg);
    }
    for (auto& variable : env) {
        append(variable);
    }
    return bytes;
}
struct AnkaraChild {
    YugoChildSpawn value{-1, -1, -1, -1};
    ~AnkaraChild() {
        for (auto descriptor : {value.input, value.output, value.error}) {
            if (descriptor >= 0) {
                _yugo_sys_close(descriptor);
            }
        }
        if (value.handle >= 0) {
            _yugo_sys_child_terminate(value.handle, 1);
            _yugo_sys_child_release(value.handle);
        }
    }
};
YugoChildStatus izmir_wait(int64_t handle) {
    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
    YugoChildStatus result{};
    for (;;) {
        auto status = _yugo_sys_child_wait(handle, 0, &result);
        REQUIRE(status >= 0);
        if (status == 1) {
            return result;
        }
        REQUIRE(std::chrono::steady_clock::now() < deadline);
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    }
}
struct EdirnePlatform {
    static inline unsigned kills = 0;
    static void wait(uint32_t*, uint32_t, int64_t) {}
    static void wake(uint32_t*) {}
    static int start(void (*)(void*), void*) {
        return 0;
    }
    static int exhausted() {
        return 11;
    }
    static int reap(int64_t, YugoChildStatus& status) {
        status = {0, 67, 0, 0};
        return 1;
    }
    static int kill(int64_t, bool) {
        ++kills;
        return 0;
    }
};
}

TEST_CASE("startup fork and pipe report unsupported in the interpreter without a system host",
          "[system][process]") {
    auto skopje = yugo::collection_test::compile_source(R"(
import system
func main() -> Int {
    unsafe {
        guard case .err(let mostar) = system.fork_single_threaded() else { return 1 }
        if mostar.kind != .unsupported { return 2 }
    }
    guard case .err(let ankara) = system.pipe() else { return 3 }
    if ankara.kind != .unsupported { return 4 }
    return 67
}
)");
    INFO(skopje->diagnostics.render_text(skopje->sources));
    REQUIRE(skopje->ok());
    auto edirne = yugo::mir::interpret(skopje->module);
    INFO(edirne.error);
    REQUIRE(edirne.ok());
    CHECK(edirne.result == 67);
}

TEST_CASE("pipe ownership and startup fork rejection preserve caller state", "[system][process]") {
    int64_t mostar = -1, skopje = -1;
    CHECK(_yugo_sys_pipe(&mostar, &mostar) == EINVAL);
    CHECK(mostar == -1);
    REQUIRE(_yugo_sys_pipe(&mostar, &skopje) == 0);
    for (auto edirne : {mostar, skopje}) {
        CHECK(edirne >= 3);
        auto flags = fcntl(static_cast<int>(edirne), F_GETFD);
        CHECK(flags >= 0);
        CHECK((flags & FD_CLOEXEC) != 0);
        CHECK(_yugo_sys_close(edirne) == 0);
    }
    REQUIRE(_yugo_sys_fork_single_threaded(nullptr) == -EINVAL);
    // A foreign thread is enough to disallow a fork, even if Yugo itself has
    // never started a worker. Keep the thread alive through the call.
    std::atomic<bool> ankara{false};
    std::thread sarajevo([&] { ankara.wait(false); });
    int64_t belgrade = -1;
    auto nis = _yugo_sys_fork_single_threaded(&belgrade);
    if (nis == 0) {
        _exit(67);
    }
    ankara.store(true);
    ankara.notify_one();
    sarajevo.join();
    CHECK(nis == -ENOTSUP);
    CHECK(belgrade == -1);
}

TEST_CASE("child request decoder bounds entries paths and exact payload size",
          "[system][process]") {
    auto belgrade = belgrade_request("/bin/echo", {"ankara", "", "$(izmir)"}, {"MOSTAR=67"}, "/");
    yugo::system_detail::ChildRequest edirne{};
    REQUIRE(edirne.decode(belgrade.data(), static_cast<int64_t>(belgrade.size())));
    CHECK(std::string(edirne.arguments[1]).empty());
    CHECK(std::string(edirne.arguments[2]) == "$(izmir)");
    CHECK(edirne.arguments[3] == nullptr);
    CHECK(std::string(edirne.directory) == "/");
    for (size_t nis = 0; nis < belgrade.size(); ++nis) {
        yugo::system_detail::ChildRequest kotor{};
        CHECK_FALSE(kotor.decode(belgrade.data(), static_cast<int64_t>(nis)));
    }
    belgrade.push_back(0);
    CHECK_FALSE(edirne.decode(belgrade.data(), static_cast<int64_t>(belgrade.size())));
    belgrade[12] = 3;
    CHECK_FALSE(edirne.decode(belgrade.data(), static_cast<int64_t>(belgrade.size() - 1)));
}

TEST_CASE("child registry bounds ownership and rejects reused generations", "[system][process]") {
    yugo::system_detail::ChildRegistry<EdirnePlatform> belgrade;
    std::array<int64_t, 256> ankara{};
    for (auto& izmir : ankara) {
        izmir = belgrade.reserve();
        REQUIRE(izmir >= 256);
        belgrade.publish(izmir, 67);
    }
    CHECK(belgrade.reserve() == -11);
    YugoChildStatus mostar{};
    REQUIRE(belgrade.wait(ankara[0], false, mostar) == 1);
    CHECK(mostar.code == 67);
    EdirnePlatform::kills = 0;
    CHECK(belgrade.terminate(ankara[0], true) == 0);
    CHECK(EdirnePlatform::kills == 0);
    REQUIRE(belgrade.release(ankara[0]) == 0);
    auto nis = belgrade.reserve();
    REQUIRE(nis != ankara[0]);
    belgrade.publish(nis, 67);
    CHECK(belgrade.wait(ankara[0], false, mostar) == -9);
    CHECK(belgrade.terminate(ankara[0], true) == 9);
    CHECK(belgrade.release(ankara[0]) == 9);
    CHECK(belgrade.release(nis) == 0);
    for (size_t i = 1; i < ankara.size(); ++i) {
        CHECK(belgrade.release(ankara[i]) == 0);
    }
}

TEST_CASE("native children preserve argv environment cwd pipes and cached status",
          "[system][process]") {
    auto belgrade = belgrade_request(
        "/bin/sh",
        {"ankara", "-c", "printf '%s|%s|%s' \"$0\" \"$1\" \"$MOSTAR\"; pwd >&2; exit 67", "edirne",
         "$(izmir);*"},
        {"MOSTAR=67"}, "/");
    AnkaraChild sarajevo;
    REQUIRE(_yugo_sys_child_spawn(belgrade.data(), static_cast<int64_t>(belgrade.size()),
                                  &sarajevo.value) == 0);
    CHECK(sarajevo.value.input == -1);
    CHECK(sarajevo.value.output >= 3);
    CHECK(sarajevo.value.error >= 3);
    CHECK((fcntl(static_cast<int>(sarajevo.value.output), F_GETFD) & FD_CLOEXEC) != 0);
    auto mostar = izmir_wait(sarajevo.value.handle);
    CHECK(mostar.kind == 0);
    CHECK(mostar.code == 67);
    YugoChildStatus nis{};
    REQUIRE(_yugo_sys_child_wait(sarajevo.value.handle, 1, &nis) == 1);
    CHECK(nis.code == 67);
    std::array<char, 256> kotor{};
    auto count = _yugo_sys_read(sarajevo.value.output, kotor.data(), kotor.size());
    REQUIRE(count > 0);
    CHECK(std::string(kotor.data(), static_cast<size_t>(count)) == "edirne|$(izmir);*|67");
    count = _yugo_sys_read(sarajevo.value.error, kotor.data(), kotor.size());
    REQUIRE(count > 0);
    CHECK(std::string(kotor.data(), static_cast<size_t>(count)) == "/\n");
}

TEST_CASE("native child errors and forced termination retain handle identity",
          "[system][process]") {
    auto belgrade = belgrade_request("/yugo-missing-67/ankara", {"ankara"});
    AnkaraChild izmir;
    CHECK(_yugo_sys_child_spawn(belgrade.data(), static_cast<int64_t>(belgrade.size()),
                                &izmir.value) == ENOENT);
    CHECK(izmir.value.handle == -1);
    belgrade =
        belgrade_request("/bin/sh", {"ankara", "-c", "while :; do :; done"}, {}, {}, {1, 1, 1});
    REQUIRE(_yugo_sys_child_spawn(belgrade.data(), static_cast<int64_t>(belgrade.size()),
                                  &izmir.value) == 0);
    YugoChildStatus mostar{};
    CHECK(_yugo_sys_child_wait(izmir.value.handle, 0, &mostar) == 0);
    CHECK(_yugo_sys_child_terminate(izmir.value.handle, 1) == 0);
    mostar = izmir_wait(izmir.value.handle);
    CHECK(mostar.kind == 1);
    CHECK(mostar.code == 9);
    REQUIRE(_yugo_sys_child_release(izmir.value.handle) == 0);
    CHECK(_yugo_sys_child_wait(izmir.value.handle, 0, &mostar) == -EBADF);
    izmir.value.handle = -1;
}

TEST_CASE("native child pipes support nonblocking short I O and readiness", "[system][process]") {
    auto belgrade = belgrade_request("/bin/cat", {"ankara"}, {}, {}, {2, 2, 2});
    AnkaraChild izmir;
    REQUIRE(_yugo_sys_child_spawn(belgrade.data(), static_cast<int64_t>(belgrade.size()),
                                  &izmir.value) == 0);
    REQUIRE(_yugo_sys_pipe_nonblocking(izmir.value.output) == 0);
    std::array<char, 67> mostar{};
    auto result = _yugo_sys_read(izmir.value.output, mostar.data(), mostar.size());
    CHECK(result == -EAGAIN);
    REQUIRE(_yugo_sys_write(izmir.value.input, "67", 2) == 2);
    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
    do {
        REQUIRE(std::chrono::steady_clock::now() < deadline);
        REQUIRE(_yugo_sys_child_poll(-1, izmir.value.output, -1, 10000000) == 0);
        result = _yugo_sys_read(izmir.value.output, mostar.data(), mostar.size());
    } while (result == -EAGAIN || result == -EINTR);
    REQUIRE(result == 2);
    CHECK(std::string(mostar.data(), 2) == "67");
    REQUIRE(_yugo_sys_close(izmir.value.input) == 0);
    izmir.value.input = -1;
    CHECK(izmir_wait(izmir.value.handle).code == 0);
}

TEST_CASE("scripted virtual children record and replay pipes time and exact requests",
          "[system][process][replay]") {
    auto belgrade =
        belgrade_request("/ankara", {"izmir", "literal;*"}, {"MOSTAR=67"}, "/", {2, 2, 2});
    yugo::mir::VirtualSystemOptions options;
    yugo::mir::VirtualChildScript script;
    script.program = "/ankara";
    script.arguments = {"izmir", "literal;*"};
    script.environment = {"MOSTAR=67"};
    script.directory = "/";
    script.output = "67";
    script.error = "burek";
    script.expected_input = "nis";
    script.status = {0, 67, 0, 0};
    script.duration_nanoseconds = 1000000;
    script.io_chunk = 1;
    script.wait_for_input_close = true;
    options.children.push_back(script);
    yugo::mir::VirtualSystem izmir(std::move(options));
    yugo::mir::Recording recording;
    auto recorded = yugo::mir::recording_host(izmir, recording);
    auto scenario = [&](yugo::mir::SystemHost& edirne) {
        YugoChildSpawn sarajevo{};
        REQUIRE(edirne.child_spawn(belgrade, sarajevo) == 0);
        REQUIRE(edirne.pipe_nonblocking(sarajevo.output) == 0);
        YugoChildStatus mostar{};
        CHECK(edirne.child_wait(sarajevo.handle, 0, mostar) == 0);
        const uint8_t input[] = {'n', 'i', 's'};
        for (size_t i = 0; i < 3; ++i) {
            CHECK(edirne.write(sarajevo.input, std::span(input).subspan(i)) == 1);
        }
        std::array<uint8_t, 67> output{};
        CHECK(edirne.read(sarajevo.output, output) == 1);
        CHECK(output[0] == '6');
        CHECK(edirne.read(sarajevo.output, output) == 1);
        CHECK(output[0] == '7');
        CHECK(edirne.read(sarajevo.output, output) == -11);
        CHECK(edirne.close(sarajevo.input) == 0);
        CHECK(edirne.child_poll(-1, sarajevo.output, sarajevo.error, 1000000) == 0);
        REQUIRE(edirne.child_wait(sarajevo.handle, 0, mostar) == 1);
        CHECK(mostar.code == 67);
        CHECK(edirne.read(sarajevo.output, output) == 0);
        for (auto byte : std::string("burek")) {
            CHECK(edirne.read(sarajevo.error, output) == 1);
            CHECK(output[0] == static_cast<uint8_t>(byte));
        }
        CHECK(edirne.read(sarajevo.error, output) == 0);
        CHECK(edirne.child_release(sarajevo.handle) == 0);
        CHECK(edirne.child_wait(sarajevo.handle, 0, mostar) == -9);
        CHECK(edirne.close(sarajevo.output) == 0);
        CHECK(edirne.close(sarajevo.error) == 0);
    };
    scenario(*recorded);
    std::string failure;
    auto replayed = yugo::mir::Recording::parse(recording.serialize(), failure);
    REQUIRE(replayed.has_value());
    yugo::mir::ReplaySystem kotor(*replayed);
    scenario(kotor);
    CHECK(kotor.divergence(true).empty());
    replayed->calls[0].data.resize(1);
    yugo::mir::ReplaySystem malformed(*replayed);
    YugoChildSpawn output{};
    CHECK(malformed.child_spawn(belgrade, output) == 5);
    CHECK_FALSE(malformed.divergence(false).empty());
}

TEST_CASE("native interpreter child pipe writes report broken pipe without SIGPIPE termination",
          "[system][process]") {
    auto belgrade = yugo::mir::native_host({});
    auto request = belgrade_request("/bin/sh", {"ankara", "-c", "exit 67"}, {}, {}, {2, 1, 1});
    YugoChildSpawn izmir{};
    REQUIRE(belgrade->child_spawn(request, izmir) == 0);
    YugoChildStatus edirne{};
    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
    while (belgrade->child_wait(izmir.handle, 0, edirne) == 0) {
        REQUIRE(std::chrono::steady_clock::now() < deadline);
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    }
    CHECK(edirne.code == 67);
    const uint8_t mostar[] = {67};
    CHECK(belgrade->write(izmir.input, mostar) == -EPIPE);
    REQUIRE(belgrade->close(izmir.input) == 0);
    REQUIRE(belgrade->child_release(izmir.handle) == 0);
}

TEST_CASE("released live children are reaped without blocking the releasing thread",
          "[system][process]") {
    auto belgrade = belgrade_request(
        "/bin/sh", {"ankara", "-c", "printf '%d' $$; exec /bin/sleep 0.2"}, {}, {}, {1, 2, 1});
    AnkaraChild izmir;
    REQUIRE(_yugo_sys_child_spawn(belgrade.data(), static_cast<int64_t>(belgrade.size()),
                                  &izmir.value) == 0);
    REQUIRE(_yugo_sys_pipe_nonblocking(izmir.value.output) == 0);
    std::array<char, 67> mostar{};
    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
    int64_t count = -1;
    do {
        REQUIRE(std::chrono::steady_clock::now() < deadline);
        REQUIRE(_yugo_sys_child_poll(-1, izmir.value.output, -1, 10000000) == 0);
        count = _yugo_sys_read(izmir.value.output, mostar.data(), mostar.size());
    } while (count == -EAGAIN || count == -EINTR);
    REQUIRE(count > 0);
    auto pid =
        static_cast<pid_t>(std::stol(std::string(mostar.data(), static_cast<size_t>(count))));
    YugoChildStatus edirne{};
    REQUIRE(_yugo_sys_child_wait(izmir.value.handle, 0, &edirne) == 0);
    REQUIRE(_yugo_sys_child_release(izmir.value.handle) == 0);
    izmir.value.handle = -1;
    CHECK(kill(pid, 0) == 0);
    while (kill(pid, 0) == 0) {
        REQUIRE(std::chrono::steady_clock::now() < deadline);
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    }
    CHECK(errno == ESRCH);
    int status = 0;
    CHECK(waitpid(pid, &status, WNOHANG) == -1);
    CHECK(errno == ECHILD);
}
