#ifndef YUGO_DETAIL_HOST_PROCESSES_H
#define YUGO_DETAIL_HOST_PROCESSES_H
#include "yugo/detail/child_registry.h"
#include <cerrno>
#include <cstdlib>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

namespace yugo::host_processes {
inline int32_t resource_limit(int32_t resource, int32_t setting, YugoResourceLimits& value) {
    if (resource < 0 || resource > 4 || setting < 0 || setting > 1 ||
        (setting && !system_detail::valid_resource_limits(value))) {
        return EINVAL;
    }
    const int resources[] = {RLIMIT_CPU, RLIMIT_AS, RLIMIT_NOFILE, RLIMIT_FSIZE, RLIMIT_CORE};
    rlimit native{};
    if (setting) {
        if ((!value.soft_unlimited && value.soft >= static_cast<uint64_t>(RLIM_INFINITY)) ||
            (!value.hard_unlimited && value.hard >= static_cast<uint64_t>(RLIM_INFINITY))) {
            return EINVAL;
        }
        native.rlim_cur = value.soft_unlimited ? RLIM_INFINITY : static_cast<rlim_t>(value.soft);
        native.rlim_max = value.hard_unlimited ? RLIM_INFINITY : static_cast<rlim_t>(value.hard);
        return setrlimit(resources[resource], &native) ? errno : 0;
    }
    if (getrlimit(resources[resource], &native)) {
        return errno;
    }
    value = {native.rlim_cur == RLIM_INFINITY ? 0 : static_cast<uint64_t>(native.rlim_cur),
             native.rlim_max == RLIM_INFINITY ? 0 : static_cast<uint64_t>(native.rlim_max),
             native.rlim_cur == RLIM_INFINITY ? 1 : 0, native.rlim_max == RLIM_INFINITY ? 1 : 0};
    return 0;
}

struct WaitBucket {
    pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
    pthread_cond_t condition = PTHREAD_COND_INITIALIZER;
};
struct Platform {
    static inline WaitBucket buckets[67];
    static inline void (*entry)(void*) = nullptr;
    static inline void* context = nullptr;
    static void wait(uint32_t* address, uint32_t expected, int64_t timeout) {
        auto& bucket = buckets[(reinterpret_cast<uintptr_t>(address) >> 2) % 67];
        auto& wait_mutex = bucket.mutex;
        auto& wait_condition = bucket.condition;
        pthread_mutex_lock(&wait_mutex);
        if (__atomic_load_n(address, __ATOMIC_ACQUIRE) == expected) {
            if (timeout < 0) {
                pthread_cond_wait(&wait_condition, &wait_mutex);
            } else {
                timespec deadline{timeout / 1000000000, timeout % 1000000000};
#if defined(__APPLE__)
                pthread_cond_timedwait_relative_np(&wait_condition, &wait_mutex, &deadline);
#else
                timespec now{};
                clock_gettime(CLOCK_REALTIME, &now);
                deadline.tv_sec += now.tv_sec;
                deadline.tv_nsec += now.tv_nsec;
                if (deadline.tv_nsec >= 1000000000) {
                    ++deadline.tv_sec;
                    deadline.tv_nsec -= 1000000000;
                }
                pthread_cond_timedwait(&wait_condition, &wait_mutex, &deadline);
#endif
            }
        }
        pthread_mutex_unlock(&wait_mutex);
    }
    static void wake(uint32_t* address) {
        auto& bucket = buckets[(reinterpret_cast<uintptr_t>(address) >> 2) % 67];
        auto& wait_mutex = bucket.mutex;
        auto& wait_condition = bucket.condition;
        pthread_mutex_lock(&wait_mutex);
        pthread_cond_broadcast(&wait_condition);
        pthread_mutex_unlock(&wait_mutex);
    }
    static int32_t start(void (*function)(void*), void* input) {
        entry = function;
        context = input;
        pthread_attr_t attributes;
        auto result = pthread_attr_init(&attributes);
        if (result) {
            return result;
        }
        result = pthread_attr_setdetachstate(&attributes, PTHREAD_CREATE_DETACHED);
        if (!result) {
            sigset_t blocked, previous;
            sigfillset(&blocked);
            result = pthread_sigmask(SIG_BLOCK, &blocked, &previous);
            if (!result) {
                pthread_t thread;
                result = pthread_create(
                    &thread, &attributes,
                    [](void*) -> void* {
                        entry(context);
                        return nullptr;
                    },
                    nullptr);
                pthread_sigmask(SIG_SETMASK, &previous, nullptr);
            }
        }
        pthread_attr_destroy(&attributes);
        return result;
    }
    static int32_t exhausted() {
        return EAGAIN;
    }
    static int32_t reap(int64_t pid, YugoChildStatus& output) {
        int status = 0;
        pid_t result;
        do {
            result = waitpid(static_cast<pid_t>(pid), &status, WNOHANG);
        } while (result < 0 && errno == EINTR);
        if (result <= 0) {
            return result < 0 ? -errno : 0;
        }
        if (WIFEXITED(status)) {
            output = {0, WEXITSTATUS(status), 0, 0};
        } else if (WIFSIGNALED(status)) {
            output = {1, WTERMSIG(status), WCOREDUMP(status) ? 1 : 0, 0};
        } else {
            return 0;
        }
        return 1;
    }
    static int32_t kill(int64_t pid, bool force) {
        return ::kill(static_cast<pid_t>(pid), force ? SIGKILL : SIGTERM) ? errno : 0;
    }
};
// Trivial process-lifetime storage: the detached worker never observes destroyed
// mutexes/slots, including when an embedding SystemHost is destroyed.
inline system_detail::ChildRegistry<Platform> registry;
inline pthread_mutex_t spawn_mutex = PTHREAD_MUTEX_INITIALIZER;

inline int normalize(int descriptor) {
    if (descriptor < 0) {
        return -errno;
    }
    if (descriptor < 3) {
        int replacement;
        do {
            replacement = fcntl(descriptor, F_DUPFD_CLOEXEC, 3);
        } while (replacement < 0 && errno == EINTR);
        auto error = errno;
        close(descriptor);
        return replacement < 0 ? -error : replacement;
    }
    if (fcntl(descriptor, F_SETFD, FD_CLOEXEC)) {
        auto error = errno;
        close(descriptor);
        return -error;
    }
    return descriptor;
}
inline int32_t spawn(const void* bytes, int64_t size, YugoChildSpawn& output) {
    auto request = static_cast<system_detail::ChildRequest*>(
        std::calloc(1, sizeof(system_detail::ChildRequest)));
    if (!request) {
        return ENOMEM;
    }
    if (!request->decode(bytes, size)) {
        std::free(request);
        return EINVAL;
    }
    struct sigaction action{};
    auto failure = sigaction(SIGCHLD, nullptr, &action) ? errno : 0;
    if (!failure && (action.sa_handler == SIG_IGN || (action.sa_flags & SA_NOCLDWAIT))) {
        failure = EINVAL;
    }
    int64_t handle = -1;
    if (!failure) {
        handle = registry.reserve();
        if (handle < 0) {
            failure = static_cast<int>(-handle);
        }
    }
    if (failure) {
        std::free(request);
        return failure;
    }
    // macOS pipe() lacks atomic CLOEXEC; serialize our setup/spawn window.
    // External spawners must coordinate descriptor inheritance themselves.
    pthread_mutex_lock(&spawn_mutex);
    const bool new_process_group = request->new_process_group;
    posix_spawn_file_actions_t actions;
    failure = posix_spawn_file_actions_init(&actions);
    bool initialized = !failure;
    posix_spawnattr_t attributes;
    bool attributes_initialized = false;
    if (!failure) {
        failure = posix_spawnattr_init(&attributes);
        attributes_initialized = !failure;
    }
    if (!failure && new_process_group) {
        failure = posix_spawnattr_setpgroup(&attributes, 0);
        if (!failure) {
            failure = posix_spawnattr_setflags(&attributes, POSIX_SPAWN_SETPGROUP);
        }
    }
    int parents[3] = {-1, -1, -1}, children[3] = {-1, -1, -1};
    for (unsigned i = 0; i < 3 && !failure; ++i) {
        if (request->modes[i] == 1) {
            children[i] = normalize(open("/dev/null", (i == 0 ? O_RDONLY : O_WRONLY) | O_CLOEXEC));
            if (children[i] < 0) {
                failure = -children[i];
            }
        } else if (request->modes[i] == 2) {
            int descriptors[2];
#if defined(__APPLE__)
            auto result = pipe(descriptors);
#else
            auto result = pipe2(descriptors, O_CLOEXEC);
#endif
            if (result) {
                failure = errno;
            } else {
                // Normalize both ends even if the first fails, to close them all.
                auto first = normalize(descriptors[0]);
                auto second = normalize(descriptors[1]);
                children[i] = i == 0 ? first : second;
                parents[i] = i == 0 ? second : first;
                if (first < 0 || second < 0) {
                    failure = first < 0 ? -first : -second;
                }
            }
        }
        if (!failure && children[i] >= 0) {
            failure = posix_spawn_file_actions_adddup2(&actions, children[i], static_cast<int>(i));
        }
#if defined(__APPLE__)
        // Darwin can deliver pipe SIGPIPE to another unblocked thread. Suppress
        // it on our owned parent write end; preserve child stdio dispositions.
        if (!failure && i == 0 && parents[i] >= 0 && fcntl(parents[i], F_SETNOSIGPIPE, 1)) {
            failure = errno;
        }
#endif
    }
    if (!failure && request->directory) {
#if defined(__APPLE__)
        // Keep compatibility with macOS versions before the POSIX.1-2024 spelling.
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#endif
        failure = posix_spawn_file_actions_addchdir_np(&actions, request->directory);
#if defined(__APPLE__)
#pragma clang diagnostic pop
#endif
    }
    pid_t pid = -1;
    if (!failure) {
        failure = posix_spawn(&pid, request->program, &actions, &attributes,
                              const_cast<char* const*>(request->arguments),
                              const_cast<char* const*>(request->environment));
    }
    if (attributes_initialized) {
        posix_spawnattr_destroy(&attributes);
    }
    if (initialized) {
        posix_spawn_file_actions_destroy(&actions);
    }
    for (unsigned i = 0; i < 3; ++i) {
        if (children[i] >= 0) {
            close(children[i]);
        }
        if (failure && parents[i] >= 0) {
            close(parents[i]);
        }
    }
    pthread_mutex_unlock(&spawn_mutex);
    std::free(request);
    if (failure) {
        registry.cancel(handle);
        return failure;
    }
    registry.publish(handle, pid, new_process_group);
    output = {handle, parents[0], parents[1], parents[2]};
    return 0;
}
inline int32_t nonblocking(int64_t descriptor) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    int flags;
    do {
        flags = fcntl(static_cast<int>(descriptor), F_GETFL);
    } while (flags < 0 && errno == EINTR);
    if (flags < 0) {
        return errno;
    }
    int result;
    do {
        result = fcntl(static_cast<int>(descriptor), F_SETFL, flags | O_NONBLOCK);
    } while (result < 0 && errno == EINTR);
    return result < 0 ? errno : 0;
}
inline int32_t poll(int64_t input, int64_t output, int64_t error, int64_t timeout) {
    if (input < -1 || input > INT32_MAX || output < -1 || output > INT32_MAX || error < -1 ||
        error > INT32_MAX || timeout < 0 || timeout > 1000000000) {
        return EINVAL;
    }
    pollfd descriptors[] = {{static_cast<int>(input), POLLOUT, 0},
                            {static_cast<int>(output), POLLIN, 0},
                            {static_cast<int>(error), POLLIN, 0}};
    auto result = ::poll(descriptors, 3, static_cast<int>((timeout + 999999) / 1000000));
    if (result < 0) {
        return errno;
    }
    for (auto& descriptor : descriptors) {
        if (descriptor.revents & POLLNVAL) {
            return EBADF;
        }
    }
    return 0;
}
}
#endif
