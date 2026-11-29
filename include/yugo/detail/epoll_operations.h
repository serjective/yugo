#ifndef YUGO_DETAIL_EPOLL_OPERATIONS_H
#define YUGO_DETAIL_EPOLL_OPERATIONS_H
#include "yugo/system_reactor.h"
namespace yugo::system_detail {
// Linux eventpoll UAPI, architecture-neutral operations. System supplies a native
// Event layout and returns negative errno from each primitive.
template <class System> struct EpollOperations : System {
    static int create(int& queue, int& wake) {
        auto q = System::create_queue();
        if (q < 0) {
            return -q;
        }
        queue = q;
        auto w = System::create_wake();
        if (w < 0) {
            System::close_fd(q);
            queue = -1;
            return -w;
        }
        wake = w;
        typename System::Event event{};
        event.events = 1;
        event.data = 0;
        auto result = System::change(q, 1, w, &event);
        if (result < 0) {
            destroy(q, w);
            queue = wake = -1;
            return -result;
        }
        return 0;
    }
    static void destroy(int queue, int wake) {
        System::close_fd(wake);
        System::close_fd(queue);
    }
    static int control(int queue, int operation, int fd, int events, uint64_t token) {
        if (operation == 2) {
            auto result = System::change(queue, 2, fd, nullptr);
            return result == -2 ? 0 : -result;
        }
        typename System::Event event{};
        event.events = (events & 1 ? 1u : 0u) | (events & 2 ? 4u : 0u) | 8192u | (1u << 30);
        event.data = token;
        auto result = System::change(queue, 3, fd, &event);
        if (result == -2) {
            result = System::change(queue, 1, fd, &event);
        }
        return -result;
    }
    static int notify(int, int wake) {
        uint64_t value = 1;
        auto result = System::write_wake(wake, &value);
        return result == 8 || result == -11 ? 0 : result < 0 ? static_cast<int>(-result) : 5;
    }
    static int poll(int queue, int wake, YugoReactorEvent* output, int capacity, int64_t timeout) {
        typename System::Event events[64]{};
        auto count = System::get_events(queue, events, capacity,
                                        static_cast<int>((timeout + 999999) / 1000000));
        if (count < 0) {
            return count;
        }
        for (int i = 0; i < count; ++i) {
            auto token = events[i].data;
            if (token == 0) {
                uint64_t ignored;
                auto result = System::read_wake(wake, &ignored);
                if (result != 8 && result != -11 && result != -4) {
                    return -5;
                }
                output[i] = {};
            } else {
                auto flags = events[i].events;
                output[i] = {token,
                             (flags & 1 ? 1u : 0u) | (flags & 4 ? 2u : 0u) |
                                 (flags & (16 | 8192) ? 4u : 0u) | (flags & 8 ? 8u : 0u),
                             0};
            }
        }
        return count;
    }
};
}
#endif
