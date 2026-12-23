#include "platform.h"
#include "yugo/system_signals.h"
#if defined(YUGO_FREESTANDING)
#include "platform/linux_abi.h"
#include "yugo/detail/signal_registry.h"
extern "C" void _yugo_linux_sigreturn();
namespace {
using namespace yugo::rt::linux_abi;
struct Platform {
    struct Action {
        void (*handler)(int);
        uintptr_t flags;
        void (*restorer)();
        uint64_t mask;
    };
    static_assert(sizeof(Action) == 8 + 3 * sizeof(void*));
    static int number(unsigned index) {
        constexpr int numbers[]{2, 15, 1, 10, 12, 28};
        return numbers[index];
    }
    static int install(int signal, void (*handler)(int), Action& previous) {
        Action action{handler, 0x10000000 | 0x04000000, _yugo_linux_sigreturn, 0};
        for (unsigned i = 0; i < 6; ++i) {
            action.mask |= uint64_t(1) << (number(i) - 1);
        }
        return static_cast<int>(
            -call(SignalAction, signal, address(&action), address(&previous), 8));
    }
    static int restore(int signal, void (*handler)(int), const Action& previous) {
        Action current{};
        auto result = call(SignalAction, signal, 0, address(&current), 8);
        if (result < 0) {
            return static_cast<int>(-result);
        }
        if (current.handler != handler || (current.flags & 4)) {
            return 0;
        }
        return static_cast<int>(-call(SignalAction, signal, address(&previous), 0, 8));
    }
    static void lock_wait(uint32_t* word) {
        call(Futex, address(word), 128, 1);
    }
    static void lock_wake(uint32_t* word) {
        call(Futex, address(word), 129, INT32_MAX);
    }
};
using Registry = yugo::system_detail::SignalRegistry<Platform>;
} // namespace
#else
#include "yugo/detail/host_signals.h"
using Registry = yugo::system_detail::host_signals::Registry;
#endif
extern "C" {
int64_t _yugo_sys_signals_open(int32_t mask) {
    return Registry::open(mask);
}
int32_t _yugo_sys_signals_poll(int64_t handle) {
    return Registry::poll(handle);
}
int32_t _yugo_sys_signals_close(int64_t handle) {
    return Registry::close(handle);
}
}
