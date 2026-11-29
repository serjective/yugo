#ifndef YUGO_SYSTEM_SIGNALS_H
#define YUGO_SYSTEM_SIGNALS_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// Bits0..5: INT,TERM,HUP,USR1,USR2,WINCH. One process-wide subscription.
// Signal handlers only coalesce bits in a lock-free word: no callbacks, IO,
// allocation, locks, errno mutation, or interference with fault/SIGPIPE handlers.
int64_t _yugo_sys_signals_open(int32_t mask);
// Returns and clears pending bits, or negative errno. Delivery count/order is
// deliberately not preserved. Handles are generation-tagged, never pointers.
int32_t _yugo_sys_signals_poll(int64_t handle);
// Restores previous dispositions still owned by this subscription. Foreign
// disposition changes made during the subscription are left intact.
int32_t _yugo_sys_signals_close(int64_t handle);
#ifdef __cplusplus
}
#endif
#endif
