#include "crash.h"
#include "trace.h"
#include "yugo/runtime.h"
#include <atomic>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <new>
#include <pthread.h>
#include <unistd.h>

// The worker and the owned join handle each hold one reference. The output is
// initialized before the worker releases its reference; only the final release
// may destroy an unclaimed result. Joining transfers the output to caller storage.
struct YugoThread {
    std::atomic<unsigned> references{2};
    pthread_t thread;
    void* function = nullptr;
    void* input = nullptr;
    void* output = nullptr;
    uint64_t output_size = 0;
    YugoThreadInvoke invoke = nullptr;
    YugoDestroy destroy = nullptr;
    bool claimed = false;
};
namespace {
[[noreturn]] void thread_failure(const char* message) {
    yugo::rt::fail(message);
}
void* storage(uint64_t size, uint64_t alignment) {
    if (size > PTRDIFF_MAX || !alignment || alignment > PTRDIFF_MAX ||
        (alignment & (alignment - 1))) {
        return nullptr;
    }
    alignment = alignment < sizeof(void*) ? sizeof(void*) : alignment;
    void* result = nullptr;
    if (posix_memalign(&result, static_cast<size_t>(alignment),
                       static_cast<size_t>(size ? size : 1))) {
        return nullptr;
    }
    return result;
}
void free_state(YugoThread* state) {
    std::free(state->input);
    std::free(state->output);
    state->~YugoThread();
    std::free(state);
}
void release(YugoThread* state) {
    if (state->references.fetch_sub(1, std::memory_order_acq_rel) == 1) {
        if (!state->claimed && state->destroy) {
            state->destroy(state->output);
        }
        free_state(state);
    }
}
void* worker(void* context) {
    auto state = static_cast<YugoThread*>(context);
    // Stack overflows in the worker are reported on this thread's alternate stack.
    yugo::rt::AlternateStack alternate;
    state->invoke(state->function, state->input, state->output);
    // The generated callback consumed input; its copied bytes no longer own T.
    std::free(state->input);
    state->input = nullptr;
    release(state);
    return nullptr;
}
}
extern "C" {
YugoThread* _yugo_rt_thread_spawn(void* function, const void* input, uint64_t input_size,
                                  uint64_t input_alignment, uint64_t output_size,
                                  uint64_t output_alignment, YugoThreadInvoke invoke,
                                  YugoDestroy destroy) {
    return _yugo_rt_thread_spawn_with_stack(function, input, input_size, input_alignment,
                                            output_size, output_alignment, invoke, destroy, 0);
}
YugoThread* _yugo_rt_thread_spawn_with_stack(void* function, const void* input, uint64_t input_size,
                                             uint64_t input_alignment, uint64_t output_size,
                                             uint64_t output_alignment, YugoThreadInvoke invoke,
                                             YugoDestroy destroy, int64_t stack_size) {
    if (stack_size && (stack_size < YUGO_THREAD_MIN_STACK || stack_size > INTPTR_MAX)) {
        return nullptr;
    }
    if (!function || !input || !invoke) {
        return nullptr;
    }
    YUGO_COUNT(threads, 1);
    auto memory = std::malloc(sizeof(YugoThread));
    if (!memory) {
        return nullptr;
    }
    auto state = new (memory) YugoThread;
    state->input = storage(input_size, input_alignment);
    state->output = storage(output_size, output_alignment);
    state->output_size = output_size;
    state->function = function;
    state->invoke = invoke;
    state->destroy = destroy;
    if (!state->input || !state->output) {
        free_state(state);
        return nullptr;
    }
    std::memcpy(state->input, input, static_cast<size_t>(input_size));
#if defined(__APPLE__)
    // The Darwin pthread default (512 KiB) is smaller than some unoptimized
    // chains of calls with inline arrays. Match the Linux and Windows reserve.
    if (!stack_size) {
        stack_size = 8 * 1024 * 1024;
    }
#endif
    int error;
    if (stack_size) {
        pthread_attr_t attributes;
        error = pthread_attr_init(&attributes);
        if (!error) {
            auto page = static_cast<size_t>(getpagesize());
            auto bytes = (static_cast<size_t>(stack_size) + page - 1) & ~(page - 1);
            error = pthread_attr_setstacksize(&attributes, bytes);
            if (!error) {
                error = pthread_create(&state->thread, &attributes, worker, state);
            }
            pthread_attr_destroy(&attributes);
        }
    } else {
        error = pthread_create(&state->thread, nullptr, worker, state);
    }
    if (error) {
        // No worker exists and no language ownership transferred. Reclaim only
        // raw storage, leaving the caller's input live for Result.err.
        free_state(state);
        return nullptr;
    }
    return state;
}
void _yugo_rt_thread_join(YugoThread* state, void* output) {
    if (pthread_join(state->thread, nullptr)) {
        thread_failure("thread join failed (possibly a self-join)");
    }
    std::memcpy(output, state->output, static_cast<size_t>(state->output_size));
    state->claimed = true;
    release(state);
}
void _yugo_rt_thread_release(YugoThread* state) {
    if (pthread_detach(state->thread)) {
        thread_failure("thread detach failed");
    }
    release(state);
}
void _yugo_rt_scoped_thread_release(YugoThread* state) {
    if (pthread_join(state->thread, nullptr)) {
        thread_failure("scoped thread join failed (possibly a self-join)");
    }
    release(state);
}
}
