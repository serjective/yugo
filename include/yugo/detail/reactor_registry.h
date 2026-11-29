#ifndef YUGO_DETAIL_REACTOR_REGISTRY_H
#define YUGO_DETAIL_REACTOR_REGISTRY_H
#include "yugo/system_reactor.h"
namespace yugo::system_detail {
// Allocation-free mechanism. Platform supplies kernel queue operations and
// address-based lock waiting. No descriptor is destroyed during an active wait.
template <class Platform> class ReactorRegistry {
    struct Slot {
        uint64_t generation = 0;
        int queue = -1, wake = -1;
        bool live = false, waiting = false, closing = false;
    };
    Slot slots_[64]{};
    uint32_t locked_ = 0;
    void lock() {
        while (__atomic_exchange_n(&locked_, 1, __ATOMIC_ACQUIRE)) {
            Platform::lock_wait(&locked_);
        }
    }
    void unlock() {
        __atomic_store_n(&locked_, 0, __ATOMIC_RELEASE);
        Platform::lock_wake(&locked_);
    }
    Slot* find(int64_t handle) {
        if (handle < 64) {
            return nullptr;
        }
        auto& slot = slots_[static_cast<uint64_t>(handle) % 64];
        return slot.live && !slot.closing && slot.generation == static_cast<uint64_t>(handle) / 64
                   ? &slot
                   : nullptr;
    }
    static void dispose(Slot& slot) {
        Platform::destroy(slot.queue, slot.wake);
        slot.queue = slot.wake = -1;
        slot.live = slot.closing = false;
    }

  public:
    int64_t open() {
        lock();
        for (unsigned index = 0; index < 64; ++index) {
            auto& slot = slots_[index];
            if (!slot.live && slot.generation < static_cast<uint64_t>(INT64_MAX) / 64) {
                int queue = -1, wake = -1;
                auto error = Platform::create(queue, wake);
                if (error) {
                    unlock();
                    return -error;
                }
                ++slot.generation;
                slot.queue = queue;
                slot.wake = wake;
                slot.live = true;
                auto handle = static_cast<int64_t>(slot.generation * 64 + index);
                unlock();
                return handle;
            }
        }
        unlock();
        return -24;
    }
    int32_t control(int64_t handle, int32_t operation, int64_t descriptor, int32_t events,
                    uint64_t token) {
        if (operation < 1 || operation > 3 ||
            (operation == 3 ? descriptor != -1 : descriptor < 3 || descriptor > INT32_MAX) ||
            (operation == 1 ? events < 1 || events > 3 || token == 0 || token > INT64_MAX
                            : events != 0 || token != 0)) {
            return 22;
        }
        lock();
        auto slot = find(handle);
        if (!slot) {
            unlock();
            return 9;
        }
        auto result = operation == 3
                          ? Platform::notify(slot->queue, slot->wake)
                          : Platform::control(slot->queue, operation, static_cast<int>(descriptor),
                                              events, token);
        unlock();
        return result;
    }
    int32_t wait(int64_t handle, YugoReactorEvent* output, int32_t capacity, int64_t timeout) {
        if (!output || capacity < 1 || capacity > 64 || timeout < 0 || timeout > 1000000000) {
            return -22;
        }
        lock();
        auto slot = find(handle);
        if (!slot) {
            unlock();
            return -9;
        }
        if (slot->waiting) {
            unlock();
            return -16;
        }
        slot->waiting = true;
        auto queue = slot->queue, wake = slot->wake;
        unlock();
        YugoReactorEvent batch[64]{};
        auto result = Platform::poll(queue, wake, batch, capacity, timeout);
        lock();
        slot->waiting = false;
        if (slot->closing) {
            dispose(*slot);
            result = -9;
        }
        unlock();
        if (result > capacity) {
            return -5;
        }
        if (result > 0) {
            for (int i = 0; i < result; ++i) {
                if (!valid_reactor_event(batch[i])) {
                    return -5;
                }
            }
            for (int i = 0; i < result; ++i) {
                output[i] = batch[i];
            }
        }
        return result;
    }
    int32_t close(int64_t handle) {
        lock();
        auto slot = find(handle);
        if (!slot) {
            unlock();
            return 9;
        }
        slot->closing = true;
        auto error = 0;
        if (slot->waiting) {
            error = Platform::notify(slot->queue, slot->wake);
        } else {
            dispose(*slot);
        }
        unlock();
        return error;
    }
};
}
#endif
