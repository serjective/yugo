#ifndef YUGO_SYSTEM_IPC_H
#define YUGO_SYSTEM_IPC_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// Native only. Descriptors are owned, >=3 and close-on-exec on success.
int64_t _yugo_sys_shared_memory(int64_t size);
typedef struct YugoDescriptorReceive {
    int64_t descriptor; // -1 only for stream EOF.
    int32_t truncated, reserved;
} YugoDescriptorReceive;
// Connected Unix stream/datagram socket, one descriptor and nonempty payload.
// Negative errno or payload byte count; receive output is assigned only on success.
int64_t _yugo_sys_socket_send_descriptor(int64_t, int64_t, const void*, int64_t);
int64_t _yugo_sys_socket_receive_descriptor(int64_t, void*, int64_t, YugoDescriptorReceive*);
#ifdef __cplusplus
}
static_assert(sizeof(YugoDescriptorReceive) == 16);
#endif
#endif
