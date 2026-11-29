#include "platform.h"
#include "yugo/detail/child_registry.h"
#if defined(__linux__)
#include "platform/linux_abi.h"
namespace {
using namespace yugo::rt::linux_abi;
struct LinuxChildren {
    static void wait(uint32_t* pointer, uint32_t expected, int64_t timeout) {
        _yugo_rt_wait(pointer, expected, timeout);
    }
    static void wake(uint32_t* pointer) {
        _yugo_rt_wake(pointer, 1);
    }
    static int32_t start(void (*function)(void*), void* context) {
        uint64_t blocked = UINT64_MAX, previous = 0;
        auto error = call(SignalMask, 0, address(&blocked), address(&previous), 8);
        if (error < 0) {
            return static_cast<int32_t>(-error);
        }
        auto thread = _yugo_rt_thread_spawn(
            reinterpret_cast<void*>(function), &context, sizeof context, alignof(void*), 0, 1,
            [](void* function, void* input, void*) {
                reinterpret_cast<void (*)(void*)>(function)(*static_cast<void**>(input));
            },
            nullptr);
        call(SignalMask, 2, address(&previous), 0, 8);
        if (!thread) {
            return 12;
        }
        _yugo_rt_thread_release(thread);
        return 0;
    }
    static int32_t exhausted() {
        return 11;
    }
    static int32_t reap(int64_t pid, YugoChildStatus& output) {
        int32_t status = 0;
        long result;
        do {
            result = call(WaitChild, pid, address(&status), 1);
        } while (result == -4);
        if (result <= 0) {
            return static_cast<int32_t>(result);
        }
        if ((status & 127) == 0) {
            output = {0, (status >> 8) & 255, 0, 0};
        } else if ((status & 127) != 127) {
            output = {1, status & 127, (status & 128) ? 1 : 0, 0};
        } else {
            return 0;
        }
        return 1;
    }
    static int32_t kill(int64_t pid, bool force) {
        return static_cast<int32_t>(-call(Kill, pid, force ? 9 : 15));
    }
};
yugo::system_detail::ChildRegistry<LinuxChildren> children;
struct SignalActionData {
    uint64_t handler, flags, restorer, mask;
};
int normalize(long descriptor) {
    if (descriptor >= 0 && descriptor < 3) {
        long replacement;
        do {
            replacement = call(FileControl, descriptor, 1030, 3); // F_DUPFD_CLOEXEC
        } while (replacement == -4);
        call(Close, descriptor);
        descriptor = replacement;
    }
    return static_cast<int>(descriptor);
}
int pipe(int (&descriptors)[2]) {
    auto result = call(Pipe, address(descriptors), 02000000);
    if (result < 0) {
        return static_cast<int>(-result);
    }
    descriptors[0] = normalize(descriptors[0]);
    descriptors[1] = normalize(descriptors[1]);
    return descriptors[0] < 0 ? -descriptors[0] : descriptors[1] < 0 ? -descriptors[1] : 0;
}
// Only raw syscalls after clone: no locks, allocators, libc, or Yugo callbacks.
[[noreturn]] void execute(const yugo::system_detail::ChildRequest& request,
                          const int (&child_ends)[3], int report, uint64_t mask) {
    long error = request.new_process_group ? call(SetProcessGroup, 0, 0) : 0;
    for (unsigned i = 0; i < 3 && !error; ++i) {
        if (child_ends[i] >= 0) {
            error = call(Duplicate, child_ends[i], i, 0);
            if (error >= 0) {
                error = 0;
            }
        }
    }
    if (!error && request.directory) {
        error = call(Chdir, address(request.directory));
    }
    // Discard caught handlers before restoring the parent's signal mask. Their
    // locks/alternate stacks belong to the multithreaded parent; exec resets them
    // anyway. Ignored dispositions retain POSIX exec semantics.
    for (int signal = 1; signal <= 64 && !error; ++signal) {
        if (signal == 9 || signal == 19) {
            continue;
        }
        SignalActionData action{};
        error = call(SignalAction, signal, 0, address(&action), 8);
        if (!error && action.handler > 1) {
            action = {};
            error = call(SignalAction, signal, address(&action), 0, 8);
        }
    }
    if (!error) {
        error = call(SignalMask, 2, address(&mask), 0, 8);
    }
    if (!error) {
        error = call(Execute, address(request.program), address(request.arguments),
                     address(request.environment));
    }
    int32_t code = static_cast<int32_t>(-error);
    long written;
    do {
        written = call(Write, report, address(&code), sizeof code);
    } while (written == -4);
    call(ExitGroup, 127);
    __builtin_unreachable();
}
int32_t spawn(const void* bytes, int64_t size, YugoChildSpawn& output) {
    auto memory = yugo::rt::allocate(sizeof(yugo::system_detail::ChildRequest), alignof(void*));
    if (!memory) {
        return 12;
    }
    auto request = new (memory) yugo::system_detail::ChildRequest{};
    if (!request->decode(bytes, size)) {
        yugo::rt::deallocate(memory);
        return 22;
    }
    SignalActionData action{};
    auto failure = static_cast<int32_t>(-call(SignalAction, 17, 0, address(&action), 8));
    if (!failure && (action.handler == 1 || (action.flags & 2))) {
        failure = 22;
    }
    int64_t handle = -1;
    if (!failure) {
        handle = children.reserve();
        if (handle < 0) {
            failure = static_cast<int32_t>(-handle);
        }
    }
    int parents[3] = {-1, -1, -1}, child_ends[3] = {-1, -1, -1};
    int report[2] = {-1, -1};
    for (unsigned i = 0; i < 3 && !failure; ++i) {
        if (request->modes[i] == 1) {
            child_ends[i] =
                normalize(call(OpenAt, -100, address("/dev/null"), (i == 0 ? 0 : 1) | 02000000));
            if (child_ends[i] < 0) {
                failure = -child_ends[i];
            }
        } else if (request->modes[i] == 2) {
            int descriptors[2] = {-1, -1};
            failure = pipe(descriptors);
            child_ends[i] = descriptors[i == 0 ? 0 : 1];
            parents[i] = descriptors[i == 0 ? 1 : 0];
        }
    }
    if (!failure) {
        failure = pipe(report);
    }
    int64_t pid = -1;
    if (!failure) {
        uint64_t mask = UINT64_MAX, previous = 0;
        failure = static_cast<int32_t>(-call(SignalMask, 0, address(&mask), address(&previous), 8));
        if (!failure) {
            pid = call(Clone, 17);
            if (pid == 0) {
                execute(*request, child_ends, report[1], previous);
            }
            call(SignalMask, 2, address(&previous), 0, 8);
            if (pid < 0) {
                failure = static_cast<int32_t>(-pid);
            }
        }
    }
    if (report[1] >= 0) {
        call(Close, report[1]);
    }
    for (auto descriptor : child_ends) {
        if (descriptor >= 0) {
            call(Close, descriptor);
        }
    }
    if (pid > 0) {
        children.publish(handle, pid, request->new_process_group);
        int32_t code = 0;
        long count;
        do {
            count = call(Read, report[0], address(&code), sizeof code);
        } while (count == -4);
        if (count) {
            failure = count < 0                          ? static_cast<int32_t>(-count)
                      : count == sizeof code && code > 0 ? code
                                                         : 5;
        }
    }
    if (report[0] >= 0) {
        call(Close, report[0]);
    }
    yugo::rt::deallocate(memory);
    if (failure) {
        for (auto descriptor : parents) {
            if (descriptor >= 0) {
                call(Close, descriptor);
            }
        }
        if (pid > 0) {
            children.terminate(handle, true);
            children.release(handle);
        } else if (handle >= 0) {
            children.cancel(handle);
        }
        return failure;
    }
    output = {handle, parents[0], parents[1], parents[2]};
    return 0;
}
int32_t nonblocking(int64_t descriptor) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return 9;
    }
    long flags;
    do {
        flags = call(FileControl, descriptor, 3);
    } while (flags == -4);
    if (flags < 0) {
        return static_cast<int32_t>(-flags);
    }
    long result;
    do {
        result = call(FileControl, descriptor, 4, flags | 04000);
    } while (result == -4);
    return static_cast<int32_t>(-result);
}
int32_t poll(int64_t input, int64_t output, int64_t error, int64_t timeout) {
    if (input < -1 || input > INT32_MAX || output < -1 || output > INT32_MAX || error < -1 ||
        error > INT32_MAX || timeout < 0 || timeout > 1000000000) {
        return 22;
    }
    struct PollFd {
        int32_t descriptor;
        int16_t events, returned;
    };
    PollFd descriptors[] = {{static_cast<int32_t>(input), 4, 0},
                            {static_cast<int32_t>(output), 1, 0},
                            {static_cast<int32_t>(error), 1, 0}};
    YugoTime duration{timeout / 1000000000, timeout % 1000000000};
    auto result = call(Poll, address(descriptors), 3, address(&duration), 0, 8);
    if (result < 0) {
        return static_cast<int32_t>(-result);
    }
    for (auto& descriptor : descriptors) {
        if (descriptor.returned & 32) {
            return 9;
        }
    }
    return 0;
}
}
#else
#include "yugo/detail/host_processes.h"
namespace {
auto& children = yugo::host_processes::registry;
using yugo::host_processes::nonblocking;
using yugo::host_processes::poll;
using yugo::host_processes::spawn;
}
#endif
extern "C" {
int32_t _yugo_sys_resource_limit(int32_t resource, int32_t setting, YugoResourceLimits* value) {
    if (!value || resource < 0 || resource > 4 || setting < 0 || setting > 1 ||
        (setting && !yugo::system_detail::valid_resource_limits(*value))) {
        return 22;
    }
#if defined(__linux__)
    const int resources[] = {0, 9, 7, 1, 4};
    uint64_t native[2]{};
    if (setting) {
        if ((!value->soft_unlimited && value->soft == UINT64_MAX) ||
            (!value->hard_unlimited && value->hard == UINT64_MAX)) {
            return 22;
        }
        native[0] = value->soft_unlimited ? UINT64_MAX : value->soft;
        native[1] = value->hard_unlimited ? UINT64_MAX : value->hard;
    }
    auto result =
        yugo::rt::linux_abi::call(yugo::rt::linux_abi::ResourceLimit, 0, resources[resource],
                                  setting ? yugo::rt::linux_abi::address(native) : 0,
                                  setting ? 0 : yugo::rt::linux_abi::address(native));
    if (result < 0) {
        return static_cast<int32_t>(-result);
    }
    if (!setting) {
        *value = {native[0] == UINT64_MAX ? 0 : native[0], native[1] == UINT64_MAX ? 0 : native[1],
                  native[0] == UINT64_MAX ? 1 : 0, native[1] == UINT64_MAX ? 1 : 0};
    }
    return 0;
#else
    return yugo::host_processes::resource_limit(resource, setting, *value);
#endif
}

int32_t _yugo_sys_child_spawn(const void* request, int64_t size, YugoChildSpawn* output) {
    return output ? spawn(request, size, *output) : 22;
}
int32_t _yugo_sys_child_wait(int64_t handle, int32_t blocking, YugoChildStatus* output) {
    if (!output || (blocking != 0 && blocking != 1)) {
        return -22;
    }
    return children.wait(handle, blocking != 0, *output);
}
int32_t _yugo_sys_child_terminate(int64_t handle, int32_t force) {
    return force == 0 || force == 1 ? children.terminate(handle, force != 0) : 22;
}
int32_t _yugo_sys_child_terminate_group(int64_t handle, int32_t force) {
    return force == 0 || force == 1 ? children.terminate_group(handle, force != 0) : 22;
}
int32_t _yugo_sys_child_release(int64_t handle) {
    return children.release(handle);
}
int32_t _yugo_sys_pipe_nonblocking(int64_t descriptor) {
    return nonblocking(descriptor);
}
int32_t _yugo_sys_child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) {
    return poll(input, output, error, timeout);
}
}
