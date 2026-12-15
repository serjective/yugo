#ifndef YUGO_DETAIL_SOCKET_OPERATIONS_H
#define YUGO_DETAIL_SOCKET_OPERATIONS_H
#include "yugo/system_network.h"
namespace yugo::system_detail {
// Only host sockaddr layouts cross this adapter. The portable boundary never
// contains host pointers, native families, uninitialized padding or socklen_t.
struct SocketStorage {
    alignas(8) uint8_t bytes[128]{};
    uint32_t length = 0;
};
template <class Platform> struct SocketOperations {
    static constexpr int invalid = Platform::invalid;
    static int family(uint32_t kind) {
        return kind == 1 ? Platform::ipv4 : kind == 2 ? Platform::ipv6 : Platform::unix_family;
    }
    static SocketStorage encode(const YugoSocketAddress& value) {
        SocketStorage result;
        result.length = value.kind == 1 ? 16 : value.kind == 2 ? 28 : value.length + 3;
        if constexpr (Platform::bsd) {
            result.bytes[0] = static_cast<uint8_t>(result.length);
            result.bytes[1] = static_cast<uint8_t>(family(value.kind));
        } else {
            uint16_t native_family = static_cast<uint16_t>(family(value.kind));
            __builtin_memcpy(result.bytes, &native_family, sizeof native_family);
        }
        auto offset = value.kind == 1 ? 4 : value.kind == 2 ? 8 : 2;
        __builtin_memcpy(result.bytes + offset, value.bytes, value.length);
        if (value.kind != 3) {
            result.bytes[2] = static_cast<uint8_t>(value.port >> 8);
            result.bytes[3] = static_cast<uint8_t>(value.port);
        }
        if (value.kind == 2) {
            __builtin_memcpy(result.bytes + 24, &value.scope, sizeof value.scope);
        }
        return result;
    }
    static bool decode(const SocketStorage& input, YugoSocketAddress& value) {
        value = {};
        if (input.length < 2 || input.length > sizeof input.bytes) {
            return false;
        }
        uint16_t native_family = 0;
        if constexpr (Platform::bsd) {
            native_family = input.bytes[1];
        } else {
            __builtin_memcpy(&native_family, input.bytes, sizeof native_family);
        }
        if (native_family == Platform::unix_family) {
            value.kind = 3;
            while (value.length + 2 < input.length && input.bytes[value.length + 2]) {
                if (value.length == 103) {
                    return false;
                }
                value.bytes[value.length] = input.bytes[value.length + 2];
                ++value.length;
            }
            if (value.length) {
                return true;
            }
            // Darwin's unnamed peer is a zero-filled 16-byte sockaddr. Linux
            // uses a two-byte family; any extra bytes mean an abstract name.
            if constexpr (Platform::bsd) {
                for (uint32_t i = 2; i < input.length; ++i) {
                    if (input.bytes[i]) {
                        return false;
                    }
                }
                return true;
            }
            return input.length == 2;
        }
        if (native_family == Platform::ipv4 && input.length >= 16) {
            value.kind = 1;
            value.length = 4;
            __builtin_memcpy(value.bytes, input.bytes + 4, 4);
        } else if (native_family == Platform::ipv6 && input.length >= 28) {
            value.kind = 2;
            value.length = 16;
            __builtin_memcpy(value.bytes, input.bytes + 8, 16);
            __builtin_memcpy(&value.scope, input.bytes + 24, 4);
        } else {
            return false;
        }
        value.port = static_cast<uint16_t>((input.bytes[2] << 8) | input.bytes[3]);
        return true;
    }
    static bool descriptor(int64_t value) {
        return value >= 3 && value <= INT32_MAX;
    }
    static int64_t open(int32_t kind, int32_t type) {
        if (kind < 1 || kind > 3 || type < 1 || type > 2) {
            return -Platform::invalid;
        }
        return Platform::open(family(kind), type);
    }
    static int32_t pair(int32_t type, YugoSocketPair& output) {
        if (type < 1 || type > 2) {
            return Platform::invalid;
        }
        return Platform::pair(type, output);
    }
    static int64_t buffer(int64_t fd, int32_t receive, int32_t requested) {
        if (!descriptor(fd)) {
            return -Platform::bad_descriptor;
        }
        if (receive < 0 || receive > 1 || requested < 0) {
            return -Platform::invalid;
        }
        return Platform::buffer(static_cast<int>(fd), receive, requested);
    }
    static int32_t control(int64_t fd, int32_t operation, int32_t value,
                           const YugoSocketAddress& address, YugoSocketAddress& output) {
        if (!descriptor(fd)) {
            return Platform::bad_descriptor;
        }
        bool has_address = operation == 1 || operation == 2;
        if (!valid_socket_address(address, !has_address) || (!has_address && address.kind) ||
            (has_address && value != 0)) {
            return Platform::invalid;
        }
        int error;
        YugoSocketAddress result{};
        if (has_address) {
            auto native = encode(address);
            error = operation == 1 ? Platform::bind(static_cast<int>(fd), native)
                                   : Platform::connect(static_cast<int>(fd), native);
        } else if (operation == 3 && value > 0 && value <= 65535) {
            error = Platform::listen(static_cast<int>(fd), value);
        } else if (operation == 4 && value >= 0 && value <= 2) {
            error = Platform::shutdown(static_cast<int>(fd), value);
        } else if (operation >= 5 && operation <= 7 && value >= 0 && value <= 1) {
            error = Platform::option(static_cast<int>(fd), operation, value);
        } else if ((operation == 8 || operation == 9) && value == 0) {
            SocketStorage native;
            error = Platform::name(static_cast<int>(fd), operation == 9, native);
            if (!error && !decode(native, result)) {
                error = Platform::unsupported;
            }
        } else if (operation == 10 && value == 0) {
            error = Platform::error(static_cast<int>(fd));
        } else {
            return Platform::invalid;
        }
        if (!error) {
            output = result;
        }
        return error;
    }
    static int64_t accept(int64_t fd, YugoSocketAddress& peer) {
        if (!descriptor(fd)) {
            return -Platform::bad_descriptor;
        }
        SocketStorage native;
        auto result = Platform::accept(static_cast<int>(fd), native);
        if (result < 0) {
            return result;
        }
        YugoSocketAddress address{};
        if (!decode(native, address)) {
            Platform::close(static_cast<int>(result));
            return -Platform::unsupported;
        }
        peer = address;
        return result;
    }
    static int64_t send(int64_t fd, const void* bytes, int64_t count,
                        const YugoSocketAddress& destination) {
        if (!descriptor(fd)) {
            return -Platform::bad_descriptor;
        }
        if (count < 0 || static_cast<uint64_t>(count) > socket_byte_limit || (!bytes && count) ||
            !valid_socket_address(destination, true)) {
            return -Platform::invalid;
        }
        SocketStorage native;
        if (destination.kind) {
            native = encode(destination);
        }
        return Platform::send(static_cast<int>(fd), bytes, count, native);
    }
    static int64_t receive(int64_t fd, void* bytes, int64_t capacity, int32_t datagram,
                           YugoSocketReceive& output) {
        if (!descriptor(fd)) {
            return -Platform::bad_descriptor;
        }
        if (capacity < 0 || static_cast<uint64_t>(capacity) > socket_byte_limit ||
            (!bytes && capacity) || datagram < 0 || datagram > 1) {
            return -Platform::invalid;
        }
        SocketStorage native;
        YugoSocketReceive result{};
        // Darwin sets MSG_TRUNC even for an empty datagram when iov_len is zero.
        // Receive one scratch byte in that case so empty and discarded data stay
        // distinguishable, without peeking or a racy second receive.
        uint8_t scratch = 0;
        bool empty_datagram_buffer = datagram && capacity == 0;
        auto amount = Platform::receive(
            static_cast<int>(fd), empty_datagram_buffer ? &scratch : bytes,
            empty_datagram_buffer ? 1 : capacity, datagram, native, result.truncated);
        if (amount < 0) {
            return amount;
        }
        if (datagram) {
            if (native.length == 0) {
                // An unnamed Unix datagram sender (including socketpair) may
                // supply no sockaddr at all. Confirm the receiving family;
                // never invent a peer name from the receiver's local address.
                SocketStorage local;
                YugoSocketAddress address{};
                auto error = Platform::name(static_cast<int>(fd), false, local);
                if (error || !decode(local, address) || address.kind != 3) {
                    return error ? -error : -Platform::unsupported;
                }
                result.source.kind = 3;
            } else if (!decode(native, result.source)) {
                return -Platform::unsupported;
            }
        }
        if (empty_datagram_buffer && amount > 0) {
            result.truncated = 1;
            amount = 0;
        }
        output = result;
        return amount;
    }
    static int64_t send_vectored(int64_t fd, const YugoIoVector* vectors, int64_t count,
                                 const YugoSocketAddress& destination) {
        if (!descriptor(fd)) {
            return -Platform::bad_descriptor;
        }
        if (vector_size(vectors, count) < 0 || !valid_socket_address(destination, true)) {
            return -Platform::invalid;
        }
        SocketStorage native;
        if (destination.kind) {
            native = encode(destination);
        }
        return Platform::send_vectored(static_cast<int>(fd), vectors, count, native);
    }
    static int64_t receive_vectored(int64_t fd, const YugoIoVector* vectors, int64_t count,
                                    int32_t datagram, YugoSocketReceive& output) {
        if (!descriptor(fd)) {
            return -Platform::bad_descriptor;
        }
        auto capacity = vector_size(vectors, count);
        if (capacity < 0 || static_cast<uint64_t>(capacity) > socket_byte_limit || datagram < 0 ||
            datagram > 1) {
            return -Platform::invalid;
        }
        SocketStorage native;
        YugoSocketReceive result{};
        // Darwin sets MSG_TRUNC even for an empty datagram when iov_len is zero.
        // Receive one scratch byte in that case so empty and discarded data stay
        // distinguishable, without peeking or a racy second receive.
        uint8_t scratch = 0;
        bool empty_datagram_buffer = datagram && capacity == 0;
        YugoIoVector empty{&scratch, 1};
        auto amount = Platform::receive_vectored(
            static_cast<int>(fd), empty_datagram_buffer ? &empty : vectors,
            empty_datagram_buffer ? 1 : count, datagram, native, result.truncated);
        if (amount < 0) {
            return amount;
        }
        if (datagram) {
            if (native.length == 0) {
                // An unnamed Unix datagram sender (including socketpair) may
                // supply no sockaddr at all. Confirm the receiving family;
                // never invent a peer name from the receiver's local address.
                SocketStorage local;
                YugoSocketAddress address{};
                auto error = Platform::name(static_cast<int>(fd), false, local);
                if (error || !decode(local, address) || address.kind != 3) {
                    return error ? -error : -Platform::unsupported;
                }
                result.source.kind = 3;
            } else if (!decode(native, result.source)) {
                return -Platform::unsupported;
            }
        }
        if (empty_datagram_buffer && amount > 0) {
            result.truncated = 1;
            amount = 0;
        }
        output = result;
        return amount;
    }
    static int32_t wait(int64_t fd, int32_t events, int64_t timeout) {
        if (!descriptor(fd)) {
            return -Platform::bad_descriptor;
        }
        if (events < 1 || events > 3 || timeout < 0 || timeout > 1000000000) {
            return -Platform::invalid;
        }
        return Platform::wait(static_cast<int>(fd), events, timeout);
    }
};
}
#endif
