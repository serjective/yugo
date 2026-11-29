#include "yugo/runtime.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <cerrno>
#include <csignal>
#include <pthread.h>
#include <unistd.h>

TEST_CASE("pending C stdio output reports broken pipes without a signal", "[io][runtime]") {
    yugo::TempDirectory directory;
    auto source = directory.path() / "stdio.c";
    auto binary = directory.path() / "stdio";
    std::string error;
    REQUIRE(yugo::write_file(source, R"(
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
extern int64_t _yugo_lib_io_write(int64_t, const void *, int64_t);
int main(void) {
    int descriptors[2];
    char buffer[256];
    if (signal(SIGPIPE, SIG_DFL) == SIG_ERR || pipe(descriptors)) return 1;
    if (close(descriptors[0]) || dup2(descriptors[1], 1) != 1) return 2;
    close(descriptors[1]);
    if (setvbuf(stdout, buffer, _IOFBF, sizeof(buffer))) return 3;
    if (fputs("pending", stdout) == EOF) return 4;
    int64_t result = _yugo_lib_io_write(1, "67", 2);
    _exit(result == -EPIPE ? 0 : 5);
}
)",
                             error));
    auto linked = yugo::run_process(
        {"/usr/bin/cc", source.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
    INFO(linked.err);
    REQUIRE(linked.ok());
    auto run = yugo::run_process({binary.string()});
    INFO(run.err);
    CHECK(run.ok());
}

TEST_CASE("native IO distinguishes short reads EOF and closed descriptors", "[io][runtime]") {
    int descriptors[2];
    REQUIRE(pipe(descriptors) == 0);
    const char bytes[] = {'A', '\0'};
    CHECK(_yugo_lib_io_write(descriptors[1], bytes, 2) == 2);
    char buffer[8]{};
    CHECK(_yugo_lib_io_read(descriptors[0], buffer, 8) == 2);
    CHECK(buffer[0] == 'A');
    CHECK(buffer[1] == 0);
    CHECK(_yugo_lib_io_close(descriptors[1]) == 0);
    CHECK(_yugo_lib_io_read(descriptors[0], buffer, 8) == 0);
    CHECK(_yugo_lib_io_close(descriptors[0]) == 0);
    CHECK(_yugo_lib_io_close(descriptors[0]) == -EBADF);
    CHECK(_yugo_lib_io_read(-1, buffer, 8) == -EBADF);
    CHECK(_yugo_lib_io_write(1, bytes, -1) == -EINVAL);
}
TEST_CASE("broken pipe errors preserve signal disposition mask and pending signals",
          "[io][runtime]") {
    int descriptors[2];
    REQUIRE(pipe(descriptors) == 0);
    REQUIRE(close(descriptors[0]) == 0);
    struct sigaction before{}, after{};
    REQUIRE(sigaction(SIGPIPE, nullptr, &before) == 0);
    sigset_t original, restored;
    REQUIRE(pthread_sigmask(SIG_SETMASK, nullptr, &original) == 0);
    CHECK(_yugo_lib_io_write(descriptors[1], "67", 2) == -EPIPE);
    CHECK(pthread_sigmask(SIG_SETMASK, nullptr, &restored) == 0);
    CHECK(sigismember(&original, SIGPIPE) == sigismember(&restored, SIGPIPE));
    CHECK(sigaction(SIGPIPE, nullptr, &after) == 0);
    CHECK(before.sa_handler == after.sa_handler);
    sigset_t mask, pending;
    sigemptyset(&mask);
    sigaddset(&mask, SIGPIPE);
    REQUIRE(pthread_sigmask(SIG_BLOCK, &mask, nullptr) == 0);
    if (before.sa_handler != SIG_IGN) {
        CHECK(raise(SIGPIPE) == 0);
        CHECK(_yugo_lib_io_write(descriptors[1], "67", 2) == -EPIPE);
        CHECK(sigpending(&pending) == 0);
        CHECK(sigismember(&pending, SIGPIPE) == 1);
        int signal = 0;
        CHECK(sigwait(&mask, &signal) == 0);
        CHECK(signal == SIGPIPE);
    }
    CHECK(pthread_sigmask(SIG_SETMASK, &original, nullptr) == 0);
    CHECK(close(descriptors[1]) == 0);
}
