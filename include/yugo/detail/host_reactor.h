#ifndef YUGO_DETAIL_HOST_REACTOR_H
#define YUGO_DETAIL_HOST_REACTOR_H
#include "yugo/detail/host_processes.h"
#include "yugo/detail/reactor_registry.h"
#if defined(__APPLE__)
#include <sys/event.h>
#else
#include "yugo/detail/epoll_operations.h"
#include <sys/epoll.h>
#include <sys/eventfd.h>
#endif
namespace yugo::system_detail {
namespace host_reactor {
inline int owned_fd(int fd) {
    if (fd < 0) {
        return -errno;
    }
    if (fd < 3) {
        auto replacement = fcntl(fd, F_DUPFD_CLOEXEC, 3);
        auto error = errno;
        ::close(fd);
        return replacement < 0 ? -error : replacement;
    }
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) {
        auto error = errno;
        ::close(fd);
        return -error;
    }
    return fd;
}
struct Waiting {
    static void lock_wait(uint32_t* address) {
        host_processes::Platform::wait(address, 1, -1);
    }
    static void lock_wake(uint32_t* address) {
        host_processes::Platform::wake(address);
    }
};
#if defined(__APPLE__)
struct Platform : Waiting {
    static int change(int queue, uintptr_t id, int16_t filter, uint16_t flags, uint32_t extra,
                      uint64_t token) {
        struct kevent request{}, result{};
        EV_SET(&request, id, filter, flags | EV_RECEIPT, extra, 0,
               reinterpret_cast<void*>(static_cast<uintptr_t>(token)));
        timespec timeout{};
        auto count = kevent(queue, &request, 1, &result, 1, &timeout);
        if (count < 0) {
            return errno;
        }
        if (count != 1 || !(result.flags & EV_ERROR)) {
            return EIO;
        }
        return static_cast<int>(result.data);
    }
    static int create(int& queue, int& wake) {
        pthread_mutex_lock(&host_processes::spawn_mutex);
        queue = owned_fd(kqueue());
        pthread_mutex_unlock(&host_processes::spawn_mutex);
        if (queue < 0) {
            return -queue;
        }
        wake = -1;
        auto error = change(queue, 1, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0);
        if (error) {
            ::close(queue);
            queue = -1;
        }
        return error;
    }
    static void destroy(int queue, int) {
        ::close(queue);
    }
    static int remove(int queue, int fd) {
        int error = 0;
        constexpr int16_t filters[]{EVFILT_READ, EVFILT_WRITE};
        for (auto filter : filters) {
            auto result = change(queue, static_cast<uintptr_t>(fd), static_cast<int16_t>(filter),
                                 EV_DELETE, 0, 0);
            if (result && result != ENOENT && !error) {
                error = result;
            }
        }
        return error;
    }
    static int control(int queue, int operation, int fd, int events, uint64_t token) {
        auto error = remove(queue, fd);
        if (operation == 2 || error) {
            return error;
        }
        for (int bit = 1; bit <= 2; ++bit) {
            if (!(events & bit)) {
                continue;
            }
            error = change(queue, static_cast<uintptr_t>(fd), bit == 1 ? EVFILT_READ : EVFILT_WRITE,
                           EV_ADD | EV_ONESHOT, 0, token);
            if (error) {
                remove(queue, fd);
                return error;
            }
        }
        return 0;
    }
    static int notify(int queue, int) {
        return change(queue, 1, EVFILT_USER, 0, NOTE_TRIGGER, 0);
    }
    static int poll(int queue, int, YugoReactorEvent* output, int capacity, int64_t timeout) {
        struct kevent events[64]{};
        timespec duration{timeout / 1000000000, timeout % 1000000000};
        auto count = kevent(queue, nullptr, 0, events, capacity, &duration);
        if (count < 0) {
            return -errno;
        }
        for (int i = 0; i < count; ++i) {
            auto& event = events[i];
            if (event.filter == EVFILT_USER) {
                output[i] = {};
                continue;
            }
            uint32_t bits = event.filter == EVFILT_READ ? 1u : 2u;
            if (event.flags & EV_EOF) {
                bits |= 4;
            }
            int error = 0;
            if (event.flags & EV_ERROR) {
                bits |= 8;
                error = static_cast<int>(event.data);
            }
            // Socket EOF may carry its pending error in fflags; actual IO remains
            // the authority for reporting it, as on epoll's EPOLLERR notification.
            if ((event.flags & EV_EOF) && event.fflags) {
                bits |= 8;
            }
            output[i] = {static_cast<uint64_t>(reinterpret_cast<uintptr_t>(event.udata)), bits,
                         error};
        }
        return count;
    }
};
#else
struct LinuxSystem : Waiting {
    // The system layout packs data in a union; adapt to the generic event shape.
    struct Event {
        uint32_t events;
        uint64_t data;
    };
    static int create_queue() {
        return owned_fd(epoll_create1(EPOLL_CLOEXEC));
    }
    static int create_wake() {
        return owned_fd(eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK));
    }
    static void close_fd(int fd) {
        ::close(fd);
    }
    static int change(int queue, int operation, int fd, const Event* value) {
        epoll_event event{};
        if (value) {
            event.events = value->events;
            event.data.u64 = value->data;
        }
        return epoll_ctl(queue, operation, fd, value ? &event : nullptr) < 0 ? -errno : 0;
    }
    static int get_events(int queue, Event* output, int capacity, int timeout) {
        epoll_event events[64]{};
        auto result = epoll_wait(queue, events, capacity, timeout);
        if (result < 0) {
            return -errno;
        }
        for (int i = 0; i < result; ++i) {
            output[i] = {events[i].events, events[i].data.u64};
        }
        return result;
    }
    static int64_t read_wake(int fd, void* value) {
        auto result = ::read(fd, value, 8);
        return result < 0 ? -errno : result;
    }
    static int64_t write_wake(int fd, const void* value) {
        auto result = ::write(fd, value, 8);
        return result < 0 ? -errno : result;
    }
};
using Platform = EpollOperations<LinuxSystem>;
#endif
inline ReactorRegistry<Platform> registry;
}
}
#endif
