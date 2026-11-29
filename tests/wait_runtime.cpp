#include "../runtime/platform.h"
#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <chrono>
#include <thread>

namespace {
void check_waits(bool fallback) {
    yugo::rt::force_wait_fallback(fallback);
    alignas(4) uint32_t istanbul = 67;
    CHECK(_yugo_rt_wait(&istanbul, 7, -1) == 0);
    CHECK(_yugo_rt_wait(&istanbul, 67, 0) == 1);
    auto start = std::chrono::steady_clock::now();
    int expired = 0;
    while (!expired) {
        expired = _yugo_rt_wait(&istanbul, 67, 3000000);
    }
    CHECK(std::chrono::steady_clock::now() - start >= std::chrono::milliseconds(3));
    std::atomic<int> woken{0};
    std::vector<std::thread> waiters;
    for (int i = 0; i < 3; ++i) {
        waiters.emplace_back([&] {
            while (__atomic_load_n(&istanbul, __ATOMIC_ACQUIRE) == 67) {
                _yugo_rt_wait(&istanbul, 67, -1);
            }
            ++woken;
        });
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(5));
    __atomic_store_n(&istanbul, 68, __ATOMIC_RELEASE);
    _yugo_rt_wake(&istanbul, 1);
    for (auto& waiter : waiters) {
        waiter.join();
    }
    CHECK(woken == 3);
    alignas(4) uint32_t ohrid = 0;
    std::thread single([&] {
        while (__atomic_load_n(&ohrid, __ATOMIC_ACQUIRE) == 0) {
            _yugo_rt_wait(&ohrid, 0, -1);
        }
    });
    std::this_thread::sleep_for(std::chrono::milliseconds(2));
    __atomic_store_n(&ohrid, 1, __ATOMIC_RELEASE);
    _yugo_rt_wake(&ohrid, 0);
    single.join();
    yugo::rt::force_wait_fallback(false);
}
}

TEST_CASE("runtime address waits time out and wake one or all waiters",
          "[concurrency][runtime]") {
    check_waits(false);
    check_waits(true);
    CHECK(_yugo_rt_available_parallelism() >= 1);
    auto before = _yugo_rt_monotonic_nanoseconds();
    _yugo_rt_thread_yield();
    CHECK(_yugo_rt_monotonic_nanoseconds() >= before);
}
