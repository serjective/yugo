#ifndef YUGO_DETAIL_HOST_SIGNALS_H
#define YUGO_DETAIL_HOST_SIGNALS_H
#include "yugo/detail/host_processes.h"
#include "yugo/detail/signal_registry.h"
namespace yugo::system_detail::host_signals {
struct Platform {
    using Action = struct sigaction;
    static int number(unsigned index) {
        constexpr int numbers[]{SIGINT, SIGTERM, SIGHUP, SIGUSR1, SIGUSR2, SIGWINCH};
        return numbers[index];
    }
    static int install(int signal, void (*handler)(int), Action& previous) {
        Action action{};
        action.sa_handler = handler;
        action.sa_flags = SA_RESTART;
        sigemptyset(&action.sa_mask);
        for (unsigned i = 0; i < 6; ++i) {
            sigaddset(&action.sa_mask, number(i));
        }
        return sigaction(signal, &action, &previous) < 0 ? errno : 0;
    }
    static int restore(int signal, void (*handler)(int), const Action& previous) {
        Action current{};
        if (sigaction(signal, nullptr, &current)) {
            return errno;
        }
        if (current.sa_handler != handler || (current.sa_flags & SA_SIGINFO)) {
            return 0;
        }
        return sigaction(signal, &previous, nullptr) < 0 ? errno : 0;
    }
    static void lock_wait(uint32_t* word) {
        host_processes::Platform::wait(word, 1, -1);
    }
    static void lock_wake(uint32_t* word) {
        host_processes::Platform::wake(word);
    }
};
using Registry = SignalRegistry<Platform>;
}
#endif
