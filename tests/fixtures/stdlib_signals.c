#include <signal.h>
#include <stdint.h>
static volatile sig_atomic_t ankara_count;
static struct sigaction belgrade_pipe, belgrade_fault, belgrade_user;
static void ankara_previous(int signal) {
    (void)signal;
    ++ankara_count;
}
int32_t belgrade_prepare_signals(void) {
    struct sigaction action = {0};
    action.sa_handler = ankara_previous;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGPIPE, 0, &belgrade_pipe) || sigaction(SIGSEGV, 0, &belgrade_fault) ||
        sigaction(SIGUSR1, &action, &belgrade_user)) {
        return 1;
    }
    return 0;
}
int32_t belgrade_raise_signals(void) {
    int signals[] = {SIGINT, SIGTERM, SIGHUP, SIGUSR1, SIGUSR2, SIGWINCH};
    for (unsigned i = 0; i < 6; ++i) {
        if (raise(signals[i]) || raise(signals[i])) {
            return 1;
        }
    }
    return ankara_count == 0 ? 0 : 2;
}
int32_t belgrade_check_signals(void) {
    struct sigaction pipe, fault, user;
    if (sigaction(SIGPIPE, 0, &pipe) || sigaction(SIGSEGV, 0, &fault) ||
        sigaction(SIGUSR1, 0, &user)) {
        return 1;
    }
    if (pipe.sa_handler != belgrade_pipe.sa_handler || pipe.sa_flags != belgrade_pipe.sa_flags ||
        fault.sa_handler != belgrade_fault.sa_handler ||
        fault.sa_flags != belgrade_fault.sa_flags || user.sa_handler != ankara_previous) {
        return 2;
    }
    for (int i = 1; i < NSIG; ++i) {
        if (sigismember(&pipe.sa_mask, i) != sigismember(&belgrade_pipe.sa_mask, i) ||
            sigismember(&fault.sa_mask, i) != sigismember(&belgrade_fault.sa_mask, i)) {
            return 3;
        }
    }
    if (raise(SIGUSR1) || ankara_count != 1) {
        return 4;
    }
    return sigaction(SIGUSR1, &belgrade_user, 0) ? 5 : 0;
}
