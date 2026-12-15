#ifndef YUGO_RT_WINDOWS_SOCKET_H
#define YUGO_RT_WINDOWS_SOCKET_H
#include "../platform.h"
namespace yugo::rt::win {
// Publish the close operation with the first socket. Programs using only
// files can link _yugo_sys_close without importing ws2_32.dll.
inline Atomic<int64_t (*)(int)> socket_closer{};
} // namespace yugo::rt::win
#endif
