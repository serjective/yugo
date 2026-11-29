#include "platform.h"
#include "yugo/system_reactor.h"
#if defined(__linux__)
#include "platform/linux_reactor.h"
#define YUGO_REACTORS yugo::rt::linux_abi::reactor_registry
#else
#include "yugo/detail/host_reactor.h"
#define YUGO_REACTORS yugo::system_detail::host_reactor::registry
#endif
extern "C" {
int64_t _yugo_sys_reactor_open() {
    return YUGO_REACTORS.open();
}
int32_t _yugo_sys_reactor_control(int64_t handle, int32_t operation, int64_t descriptor,
                                  int32_t events, uint64_t token) {
    return YUGO_REACTORS.control(handle, operation, descriptor, events, token);
}
int32_t _yugo_sys_reactor_wait(int64_t handle, YugoReactorEvent* output, int32_t capacity,
                               int64_t timeout) {
    return YUGO_REACTORS.wait(handle, output, capacity, timeout);
}
int32_t _yugo_sys_reactor_close(int64_t handle) {
    return YUGO_REACTORS.close(handle);
}
}
