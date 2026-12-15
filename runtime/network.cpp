#include "platform.h"
#include "yugo/system_network.h"
#if defined(__linux__)
#include "platform/linux_network.h"
using Network = yugo::rt::linux_abi::LinuxNetwork;
#elif defined(_WIN32)
#include "platform/windows_network.h"
using Network = yugo::rt::win::WindowsNetwork;
#else
#include "yugo/detail/host_network.h"
using Network = yugo::system_detail::HostNetwork;
#endif
extern "C" {
int32_t _yugo_sys_socket_pair(int32_t type, YugoSocketPair* output) {
    return output ? Network::pair(type, *output) : Network::invalid;
}
int64_t _yugo_sys_socket_buffer(int64_t fd, int32_t receive, int32_t requested) {
    return Network::buffer(fd, receive, requested);
}
int64_t _yugo_sys_socket_open(int32_t family, int32_t type) {
    return Network::open(family, type);
}
int32_t _yugo_sys_socket_control(int64_t fd, int32_t operation, int32_t value,
                                 const YugoSocketAddress* address, YugoSocketAddress* output) {
    if (!address || !output) {
        return Network::invalid;
    }
    return Network::control(fd, operation, value, *address, *output);
}
int64_t _yugo_sys_socket_accept(int64_t fd, YugoSocketAddress* peer) {
    if (!peer) {
        return -Network::invalid;
    }
    return Network::accept(fd, *peer);
}
int64_t _yugo_sys_socket_send(int64_t fd, const void* bytes, int64_t count,
                              const YugoSocketAddress* destination) {
    if (!destination) {
        return -Network::invalid;
    }
    return Network::send(fd, bytes, count, *destination);
}
int64_t _yugo_sys_socket_receive(int64_t fd, void* bytes, int64_t capacity, int32_t datagram,
                                 YugoSocketReceive* output) {
    if (!output) {
        return -Network::invalid;
    }
    return Network::receive(fd, bytes, capacity, datagram, *output);
}
int64_t _yugo_sys_socket_send_vectored(int64_t fd, const YugoIoVector* vectors, int64_t count,
                                       const YugoSocketAddress* destination) {
    return destination ? Network::send_vectored(fd, vectors, count, *destination)
                       : -Network::invalid;
}
int64_t _yugo_sys_socket_receive_vectored(int64_t fd, const YugoIoVector* vectors, int64_t count,
                                          int32_t datagram, YugoSocketReceive* output) {
    return output ? Network::receive_vectored(fd, vectors, count, datagram, *output)
                  : -Network::invalid;
}
int32_t _yugo_sys_socket_wait(int64_t fd, int32_t events, int64_t timeout) {
    return Network::wait(fd, events, timeout);
}
}
