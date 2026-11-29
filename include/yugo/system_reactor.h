#ifndef YUGO_SYSTEM_REACTOR_H
#define YUGO_SYSTEM_REACTOR_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// Pointer-free batch event. Token zero is an explicit wake (events/error zero).
// Other tokens identify one-shot registrations; bits 1/2 mean read/write ready,
// bit4 means hangup, bit8 means error. Readiness is advisory: retry actual IO.
typedef struct YugoReactorEvent {
    uint64_t token;
    uint32_t events;
    int32_t error;
} YugoReactorEvent;
// Handles are generation-tagged, never raw file descriptors. At most64 live
// reactors, one waiter each. Resource descriptors must remain owned until remove.
int64_t _yugo_sys_reactor_open(void);
// operation1 arm/rearm descriptor with events1..3 and positive token;
// operation2 remove descriptor (events/token zero); operation3 wake (fd=-1,
// events/token zero). Successful rearm replaces the previous token.
int32_t _yugo_sys_reactor_control(int64_t handle, int32_t operation, int64_t descriptor,
                                  int32_t events, uint64_t token);
// capacity1..64, timeout0..1s in nanoseconds. Returns count or negative errno.
// Caller must discard events whose registration generation is no longer live.
int32_t _yugo_sys_reactor_wait(int64_t handle, YugoReactorEvent* output, int32_t capacity,
                               int64_t timeout);
// Invalidates immediately, wakes a waiter and defers kernel destruction until it
// returns. Further calls fail EBADF; repeated close never targets a reused queue.
int32_t _yugo_sys_reactor_close(int64_t handle);
#ifdef __cplusplus
}
static_assert(sizeof(YugoReactorEvent) == 16);
namespace yugo::system_detail {
inline bool valid_reactor_event(const YugoReactorEvent& event) {
    if (!event.token) {
        return event.events == 0 && event.error == 0;
    }
    return event.token <= INT64_MAX && event.events > 0 && event.events <= 15 && event.error >= 0 &&
           event.error <= 4095 && (!event.error || (event.events & 8));
}
}
#endif
#endif
