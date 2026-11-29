#ifndef YUGO_THREADS_H
#define YUGO_THREADS_H
#include <pthread.h>
#include <thread>
#include <vector>

namespace yugo {
inline unsigned worker_count(unsigned jobs) {
    return jobs ? jobs : std::max(1u, std::thread::hardware_concurrency());
}
// Reserve stack space for recursive compiler passes on a joinable thread.
inline int start_compiler_worker(pthread_t& thread, void* (*body)(void*), void* context) {
    pthread_attr_t attributes;
    auto error = pthread_attr_init(&attributes);
    if (error != 0) {
        return error;
    }
    error = pthread_attr_setstacksize(&attributes, size_t{256} << 20);
    if (error == 0) {
        error = pthread_create(&thread, &attributes, body, context);
    }
    pthread_attr_destroy(&attributes);
    return error;
}
// Runs body(worker) on up to `count` threads and waits for all of them. A thread
// that cannot start is skipped. When none starts, body(0) runs on the caller's thread.
// `body` must not throw.
template <class Body> void run_workers(unsigned count, Body& body) {
    struct Start {
        Body* body;
        unsigned worker;
    };
    std::vector<Start> starts(count);
    std::vector<pthread_t> threads;
    for (unsigned worker = 0; worker < count; ++worker) {
        starts[worker] = {&body, worker};
        pthread_t thread;
        if (start_compiler_worker(
                thread,
                [](void* context) -> void* {
                    auto& start = *static_cast<Start*>(context);
                    (*start.body)(start.worker);
                    return nullptr;
                },
                &starts[worker]) == 0) {
            threads.push_back(thread);
        }
    }
    if (threads.empty()) {
        body(0);
    }
    for (auto thread : threads) {
        pthread_join(thread, nullptr);
    }
}
}
#endif
