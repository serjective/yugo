#ifndef YUGO_LINUX_REACTOR_H
#define YUGO_LINUX_REACTOR_H
#include "linux_abi.h"
#include "yugo/detail/epoll_operations.h"
#include "yugo/detail/reactor_registry.h"
namespace yugo::rt::linux_abi {
struct ReactorSystem {
#if defined(__x86_64__) || defined(__i386__)
    struct __attribute__((packed)) Event {
        uint32_t events;
        uint64_t data;
    };
    static_assert(sizeof(Event) == 12 && __builtin_offsetof(Event, data) == 4);
#else
    struct Event {
        uint32_t events, padding;
        uint64_t data;
    };
    static_assert(sizeof(Event) == 16 && __builtin_offsetof(Event, data) == 8);
#endif
    static int owned(long result) {
        if (result < 0) {
            return static_cast<int>(result);
        }
        if (result < 3) {
            auto replacement = call(FileControl, result, 1030, 3);
            call(Close, result);
            return static_cast<int>(replacement);
        }
        return static_cast<int>(result);
    }
    static int create_queue() {
        return owned(call(EpollCreate, 524288));
    }
    static int create_wake() {
        return owned(call(EventFd, 0, 524288 | 2048));
    }
    static void close_fd(int fd) {
        call(Close, fd);
    }
    static int change(int queue, int operation, int fd, const Event* event) {
        return static_cast<int>(call(EpollControl, queue, operation, fd, address(event)));
    }
    static int get_events(int queue, Event* events, int capacity, int timeout) {
        return static_cast<int>(call(EpollWait, queue, address(events), capacity, timeout, 0, 8));
    }
    static int64_t read_wake(int fd, void* value) {
        return call(Read, fd, address(value), 8);
    }
    static int64_t write_wake(int fd, const void* value) {
        return call(Write, fd, address(value), 8);
    }
    static void lock_wait(uint32_t* word) {
        call(Futex, address(word), 128, 1);
    }
    static void lock_wake(uint32_t* word) {
        call(Futex, address(word), 129, INT32_MAX);
    }
};
using ReactorPlatform = yugo::system_detail::EpollOperations<ReactorSystem>;
inline yugo::system_detail::ReactorRegistry<ReactorPlatform> reactor_registry;
} // namespace yugo::rt::linux_abi
#endif
