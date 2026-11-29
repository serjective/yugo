#ifndef YUGO_DETAIL_SIGNAL_REGISTRY_H
#define YUGO_DETAIL_SIGNAL_REGISTRY_H
#include <stdint.h>
namespace yugo::system_detail {
// Singleton per platform. Only notify() runs in a signal context; every operation
// there is an inline lock-free atomic or integer operation. State combines the
// subscription generation, selected signals and pending signals in one word.
template <class Platform> class SignalRegistry {
    inline static uint64_t state_ = 0;
    inline static uint32_t locked_ = 0;
    inline static uint64_t generation_ = 0;
    inline static unsigned installed_ = 0;
    inline static typename Platform::Action previous_[6]{};
    static_assert(__atomic_always_lock_free(sizeof(state_), nullptr));
    static void lock() {
        while (__atomic_exchange_n(&locked_, 1, __ATOMIC_ACQUIRE)) {
            Platform::lock_wait(&locked_);
        }
    }
    static void unlock() {
        __atomic_store_n(&locked_, 0, __ATOMIC_RELEASE);
        Platform::lock_wake(&locked_);
    }
    static int restore() {
        int failure = 0;
        for (unsigned i = 0; i < 6; ++i) {
            if (installed_ & (1u << i)) {
                auto error = Platform::restore(Platform::number(i), notify, previous_[i]);
                if (!error) {
                    installed_ &= ~(1u << i);
                } else if (!failure) {
                    failure = error;
                }
            }
        }
        return failure;
    }

  public:
    static void notify(int signal) {
        unsigned bit = 0;
        for (unsigned i = 0; i < 6; ++i) {
            if (Platform::number(i) == signal) {
                bit = 1u << i;
                break;
            }
        }
        if (!bit) {
            return;
        }
        auto state = __atomic_load_n(&state_, __ATOMIC_RELAXED);
        const auto subscription = state & ~uint64_t(255);
        while ((state & ~uint64_t(255)) == subscription && (state & (uint64_t(bit) << 8)) &&
               !(state & bit)) {
            if (__atomic_compare_exchange_n(&state_, &state, state | bit, true, __ATOMIC_RELAXED,
                                            __ATOMIC_RELAXED)) {
                return;
            }
        }
    }
    static int64_t open(int mask) {
        if (mask <= 0 || mask > 63) {
            return -22;
        }
        lock();
        if (installed_ && !__atomic_load_n(&state_, __ATOMIC_RELAXED)) {
            restore();
        }
        if (installed_ || __atomic_load_n(&state_, __ATOMIC_RELAXED)) {
            unlock();
            return -16;
        }
        if (generation_ == (uint64_t(INT64_MAX) >> 16)) {
            unlock();
            return -24;
        }
        ++generation_;
        __atomic_store_n(&state_, (generation_ << 16) | (uint64_t(mask) << 8), __ATOMIC_RELEASE);
        for (unsigned i = 0; i < 6; ++i) {
            if (unsigned(mask) & (1u << i)) {
                auto error = Platform::install(Platform::number(i), notify, previous_[i]);
                if (error) {
                    __atomic_store_n(&state_, 0, __ATOMIC_RELEASE);
                    restore();
                    unlock();
                    return -error;
                }
                installed_ |= 1u << i;
            }
        }
        auto handle = static_cast<int64_t>(generation_);
        unlock();
        return handle;
    }
    static int poll(int64_t handle) {
        if (handle <= 0 || uint64_t(handle) > (uint64_t(INT64_MAX) >> 16)) {
            return -9;
        }
        auto state = __atomic_load_n(&state_, __ATOMIC_ACQUIRE);
        while ((state >> 16) == uint64_t(handle)) {
            auto cleared = state & ~uint64_t(255);
            if (__atomic_compare_exchange_n(&state_, &state, cleared, true, __ATOMIC_ACQ_REL,
                                            __ATOMIC_ACQUIRE)) {
                return static_cast<int>(state & 63);
            }
        }
        return -9;
    }
    static int close(int64_t handle) {
        lock();
        if (handle <= 0 || uint64_t(handle) != generation_ || !installed_) {
            unlock();
            return 9;
        }
        __atomic_store_n(&state_, 0, __ATOMIC_RELEASE);
        auto error = restore();
        unlock();
        return error;
    }
};
}
#endif
