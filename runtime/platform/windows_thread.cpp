#include "../trace.h"
#include "windows_abi.h"

using namespace yugo::rt;
using namespace yugo::rt::win;

// The worker and the language handle each own a reference. The OS reclaims
// the stack. The last reference destroys only an unclaimed result.
struct YugoThread {
    Atomic<unsigned> references{2};
    Handle handle = nullptr;
    Word id = 0;
    void* function = nullptr;
    void* input = nullptr;
    void* output = nullptr;
    uint64_t output_size = 0;
    YugoThreadInvoke invoke = nullptr;
    YugoDestroy destroy = nullptr;
};
namespace {
void free_state(YugoThread* state) {
    if (state->destroy) {
        state->destroy(state->output);
    }
    deallocate(state->input);
    deallocate(state->output);
    state->~YugoThread();
    deallocate(state);
}
void release_state(YugoThread* state) {
    if (state->references.fetch_sub(1, acq_rel) == 1) {
        free_state(state);
    }
}
Word __stdcall worker(void* context) {
    auto state = static_cast<YugoThread*>(context);
    state->invoke(state->function, state->input, state->output);
    deallocate(state->input);
    state->input = nullptr;
    release_state(state);
    return 0;
}
void join(YugoThread* state, void* output) {
    // A completed worker's numeric thread ID may already have been recycled.
    if (WaitForSingleObject(state->handle, state->id == GetCurrentThreadId() ? 0 : UINT32_MAX) !=
            0 ||
        state->references.load(acquire) != 1) {
        fail("invalid thread join");
    }
    CloseHandle(state->handle);
    if (output) {
        copy(output, state->output, state->output_size);
        state->destroy = nullptr;
    }
    free_state(state);
}
} // namespace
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
    auto memory = allocate(sizeof(YugoThread), alignof(YugoThread));
    if (!memory) {
        return nullptr;
    }
    auto state = new (memory) YugoThread;
    state->input = allocate(input_size, input_alignment);
    state->output = allocate(output_size, output_alignment);
    if (!state->input || !state->output) {
        free_state(state);
        return nullptr;
    }
    copy(state->input, input, input_size);
    state->function = function;
    state->output_size = output_size;
    state->invoke = invoke;
    // STACK_SIZE_PARAM_IS_A_RESERVATION, matching Linux's default reserve.
    auto bytes = stack_size ? static_cast<size_t>(stack_size) : 8 * 1024 * 1024;
    state->handle = CreateThread(nullptr, bytes, worker, state, 0x10000, &state->id);
    if (!state->handle) {
        free_state(state);
        return nullptr;
    }
    state->destroy = destroy;
    YUGO_COUNT(threads, 1);
    return state;
}
void _yugo_rt_thread_join(YugoThread* state, void* output) {
    join(state, output);
}
void _yugo_rt_scoped_thread_release(YugoThread* state) {
    join(state, nullptr);
}
void _yugo_rt_thread_release(YugoThread* state) {
    CloseHandle(state->handle);
    release_state(state);
}
}
