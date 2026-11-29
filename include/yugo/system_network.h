#ifndef YUGO_SYSTEM_NETWORK_H
#define YUGO_SYSTEM_NETWORK_H
#include "yugo/system_io.h"
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// Portable, padding-free address. kind: 1 IPv4, 2 IPv6, 3 pathname Unix.
// IP bytes are in network order; port and scope are host integers. Unix paths
// contain 1..103 non-NUL bytes. An unnamed Unix result has length zero. All
// unused bytes and reserved must be zero. No abstract Unix namespace.
typedef struct YugoSocketAddress {
    uint32_t kind;
    uint16_t port, reserved;
    uint32_t scope, length;
    uint8_t bytes[112];
} YugoSocketAddress;
typedef struct YugoSocketReceive {
    YugoSocketAddress source; // kind zero for connected stream reads
    int32_t truncated;
    int32_t reserved;
} YugoSocketReceive;
// All sockets are nonblocking and close-on-exec, with descriptors >=3. Close
// through _yugo_sys_close. Family matches address.kind; type 1 stream, 2 datagram.
// Each send/receive buffer is limited to 16 MiB minus 136 bytes, including in live
// mode, so the complete result fits a bounded replay payload.
// Descriptor/count operations return negative errno; control returns positive
// errno. Outputs are written only on success. EINTR is exposed for deadline policy.
int64_t _yugo_sys_socket_open(int32_t family, int32_t type);
typedef struct YugoSocketPair {
    int64_t first, second;
} YugoSocketPair;
int32_t _yugo_sys_socket_pair(int32_t type, YugoSocketPair*);
// receive: 0 send buffer, 1 receive buffer; requested 0 queries, positive sets.
// Returns the effective kernel value, which may differ from the requested size.
int64_t _yugo_sys_socket_buffer(int64_t descriptor, int32_t receive, int32_t requested);
// Operations: 1 bind, 2 connect, 3 listen (value backlog 1..65535),
// 4 shutdown (value 0 read/1 write/2 both), 5 reuse-address, 6 TCP no-delay,
// 7 IPv6-only (values 0/1), 8 local address, 9 peer address, 10 connect error.
// Address must point to a valid address for bind/connect, otherwise all zeros.
// Connect maps EINPROGRESS/EALREADY to EAGAIN; poll then operation 10 completes it.
int32_t _yugo_sys_socket_control(int64_t descriptor, int32_t operation, int32_t value,
                                 const YugoSocketAddress* address, YugoSocketAddress* output);
int64_t _yugo_sys_socket_accept(int64_t descriptor, YugoSocketAddress* peer);
// destination.kind zero selects a connected stream/datagram. Stream reads use
// datagram=0; datagram=1 supplies a source and an explicit truncation indication.
int64_t _yugo_sys_socket_send_vectored(int64_t, const YugoIoVector*, int64_t,
                                       const YugoSocketAddress*);
int64_t _yugo_sys_socket_receive_vectored(int64_t, const YugoIoVector*, int64_t, int32_t,
                                          YugoSocketReceive*);
int64_t _yugo_sys_socket_send(int64_t descriptor, const void* bytes, int64_t count,
                              const YugoSocketAddress* destination);
int64_t _yugo_sys_socket_receive(int64_t descriptor, void* bytes, int64_t capacity,
                                 int32_t datagram, YugoSocketReceive* output);
// events: bit 1 readable, bit 2 writable. Result is ready bits (errors/hangup
// wake requested directions), zero on timeout, or negative errno. Timeout is
// 0..1 second; larger synchronous deadlines are implemented in Yugo.
int32_t _yugo_sys_socket_wait(int64_t descriptor, int32_t events, int64_t timeout_nanoseconds);
#ifdef __cplusplus
}
static_assert(sizeof(YugoSocketAddress) == 128);
static_assert(sizeof(YugoSocketReceive) == 136);
namespace yugo::system_detail {
inline constexpr uint64_t socket_byte_limit = (16u << 20) - sizeof(YugoSocketReceive);
inline bool valid_socket_address(const YugoSocketAddress& value, bool allow_empty = false,
                                 bool allow_unnamed = false) {
    if (value.reserved != 0 || value.length > 112) {
        return false;
    }
    if (value.kind == 0) {
        if (!allow_empty || value.port || value.scope || value.length) {
            return false;
        }
    } else if (value.kind == 1) {
        if (value.length != 4 || value.scope) {
            return false;
        }
    } else if (value.kind == 2) {
        if (value.length != 16) {
            return false;
        }
    } else if (value.kind == 3) {
        if (value.port || value.scope || value.length > 103 || (!value.length && !allow_unnamed)) {
            return false;
        }
        for (uint32_t i = 0; i < value.length; ++i) {
            if (!value.bytes[i]) {
                return false;
            }
        }
    } else {
        return false;
    }
    for (uint32_t i = value.length; i < 112; ++i) {
        if (value.bytes[i]) {
            return false;
        }
    }
    return true;
}
inline bool valid_socket_receive(const YugoSocketReceive& value, bool datagram) {
    return value.reserved == 0 && value.truncated >= 0 && value.truncated <= 1 &&
           (datagram ? value.source.kind != 0 : value.source.kind == 0 && !value.truncated) &&
           valid_socket_address(value.source, !datagram, true);
}
}
#endif
#endif
