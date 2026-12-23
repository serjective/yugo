#include "../crash.h"
#include "../trace.h"
#include "linux_runtime.h"
using namespace yugo::rt;
namespace linux_os = yugo::rt::linux_abi;
extern "C" long _yugo_linux_clone(void*, uint32_t*, void (*)(void*), void*);
struct YugoThread {
    Atomic<uint32_t> tid{1}; // Kernel clears and wakes this word only on completed exit.
    void* identity = this;   // x86-64 FS:8 self pointer, before the context at offset 16.
    alignas(16) unsigned char context[128]{};
    AllocatorCache allocator_cache;
    Atomic<unsigned> references{2};
    void* stack = nullptr;
    uint64_t stack_size = 0;
    void* function = nullptr;
    void* input = nullptr;
    void* output = nullptr;
    uint64_t output_size = 0;
    YugoThreadInvoke invoke = nullptr;
    YugoDestroy destroy = nullptr;
    YugoThread* next = nullptr;
};
static_assert(__builtin_offsetof(YugoThread, context) == 16);
static_assert(__builtin_offsetof(YugoThread, allocator_cache) ==
              __builtin_offsetof(ThreadIdentity, allocator_cache));
// Every thread identity has a contextual-effect block at the same offset.
unsigned char* yugo::rt::context_block() {
    return thread_identity() + 16;
}
namespace {
FutexLock queue_lock;
YugoThread* queue_first = nullptr;
YugoThread* queue_last = nullptr;
Atomic<uint32_t> queue_version{0};
Atomic<uint32_t> reaper_ready{0};
ThreadIdentity reaper_identity{};
bool stack_allocate(void*& pointer, uint64_t& size, uint64_t requested = 0) {
    auto page = static_cast<uint64_t>(_yugo_sys_page_size());
    auto bytes = requested ? requested : 8 * 1024 * 1024;
    size = ((bytes + page - 1) & ~(page - 1)) + 2 * page;
    if (size > INTPTR_MAX) {
        return false;
    }
    if (_yugo_sys_map(size, 0, &pointer)) {
        return false;
    }
    if (_yugo_sys_protect(static_cast<unsigned char*>(pointer) + page, size - 2 * page, 2)) {
        _yugo_sys_unmap(pointer, size);
        pointer = nullptr;
        return false;
    }
    return true;
}
void free_state(YugoThread* state, bool destroy) {
    if (destroy && state->destroy) {
        state->destroy(state->output);
    }
    deallocate(state->input);
    deallocate(state->output);
    if (state->stack) {
        _yugo_sys_unmap(state->stack, state->stack_size);
    }
    state->~YugoThread();
    deallocate(state);
}
void wait_exit(YugoThread* state) {
    for (;;) {
        auto tid = state->tid.load(acquire);
        if (!tid) {
            break;
        }
        // CLONE_CHILD_CLEARTID uses a shared (not FUTEX_PRIVATE) wake.
        auto result =
            linux_os::call(linux_os::Futex, linux_os::address(state->tid.address()), 0, tid);
        if (result < 0 && result != -4 && result != -11) {
            fail("thread completion wait failed");
        }
    }
    fence(acquire);
}
void reap(void*) {
    for (;;) {
        auto version = queue_version.load(acquire);
        queue_lock.lock();
        auto state = queue_first;
        if (state) {
            queue_first = state->next;
            if (!queue_first) {
                queue_last = nullptr;
            }
        }
        queue_lock.unlock();
        if (state) {
            wait_exit(state);
            free_state(state, true);
        } else {
            linux_os::call(linux_os::Futex, linux_os::address(queue_version.address()), 128,
                           version);
        }
    }
}
bool ensure_reaper() {
    for (;;) {
        auto ready = reaper_ready.load(acquire);
        if (ready == 2) {
            return true;
        }
        if (ready == 1) {
            linux_os::call(linux_os::Futex, linux_os::address(reaper_ready.address()), 128, 1);
            continue;
        }
        uint32_t expected = 0;
        if (!reaper_ready.compare_exchange_strong(expected, 1, acq_rel)) {
            continue;
        }
        void* stack = nullptr;
        uint64_t size = 0;
        bool success = stack_allocate(stack, size);
        if (success) {
            auto top = static_cast<unsigned char*>(stack) + size - _yugo_sys_page_size();
            success = _yugo_linux_clone(top, &reaper_identity.tid, reap, nullptr) >= 0;
            if (!success) {
                _yugo_sys_unmap(stack, size);
            }
        }
        reaper_ready.store(success ? 2 : 0, release);
        linux_os::call(linux_os::Futex, linux_os::address(reaper_ready.address()), 129, INT32_MAX);
        return success;
    }
}
void release_state(YugoThread* state) {
    if (state->references.fetch_sub(1, acq_rel) != 1) {
        return;
    }
    // Both language references are gone. The reaper retains the kernel's stack,
    // TLS and clear-tid storage until wait_exit observes kernel completion.
    queue_lock.lock();
    if (queue_last) {
        queue_last->next = state;
    } else {
        queue_first = state;
    }
    queue_last = state;
    queue_lock.unlock();
    queue_version.fetch_add(1, release);
    linux_os::call(linux_os::Futex, linux_os::address(queue_version.address()), 129, 1);
}
void worker(void* context) {
    auto state = static_cast<YugoThread*>(context);
    AlternateStack alternate;
    state->invoke(state->function, state->input, state->output);
    deallocate(state->input);
    state->input = nullptr;
    drain_allocator_cache();
    release_state(state);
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
    if (!function || !input || !invoke || !ensure_reaper()) {
        return nullptr;
    }
    YUGO_COUNT(threads, 1);
    auto memory = allocate(sizeof(YugoThread), alignof(YugoThread));
    if (!memory) {
        return nullptr;
    }
    auto state = new (memory) YugoThread;
    state->input = allocate(input_size, input_alignment);
    state->output = allocate(output_size, output_alignment);
    state->function = function;
    state->output_size = output_size;
    state->invoke = invoke;
    state->destroy = destroy;
    if (!state->input || !state->output ||
        !stack_allocate(state->stack, state->stack_size, stack_size)) {
        free_state(state, false);
        return nullptr;
    }
    copy(state->input, input, input_size);
    auto top =
        static_cast<unsigned char*>(state->stack) + state->stack_size - _yugo_sys_page_size();
    if (_yugo_linux_clone(top, state->tid.address(), worker, state) < 0) {
        free_state(state, false);
        return nullptr;
    }
    return state;
}
void _yugo_rt_thread_join(YugoThread* state, void* output) {
    if (state->tid.load(relaxed) == current_thread_id()) {
        fail("thread cannot join itself");
    }
    wait_exit(state);
    if (state->references.load(acquire) != 1) {
        fail("invalid thread join ownership");
    }
    copy(output, state->output, state->output_size);
    free_state(state, false);
}
void _yugo_rt_thread_release(YugoThread* state) {
    release_state(state);
}
void _yugo_rt_scoped_thread_release(YugoThread* state) {
    if (state->tid.load(relaxed) == current_thread_id()) {
        fail("scoped thread cannot join itself");
    }
    wait_exit(state);
    if (state->references.load(acquire) != 1) {
        fail("invalid scoped thread ownership");
    }
    free_state(state, true);
}
}
