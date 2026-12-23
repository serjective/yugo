#ifndef YUGO_RUNTIME_LINUX_NETWORK_H
#define YUGO_RUNTIME_LINUX_NETWORK_H
#include "linux_abi.h"
#include "yugo/detail/socket_operations.h"
namespace yugo::rt::linux_abi {
struct SocketVector {
    void* base;
    uintptr_t length;
};
struct SocketMessage {
    void* name;
    uint32_t name_length;
    SocketVector* vectors;
    uintptr_t vector_count;
    void* control;
    uintptr_t control_length;
    int32_t flags;
};
static_assert(sizeof(SocketMessage) == 7 * sizeof(void*));
struct LinuxSockets {
    static constexpr int ipv4 = 2, ipv6 = 10, unix_family = 1;
    static constexpr int invalid = 22, bad_descriptor = 9, unsupported = 95;
    static constexpr bool bsd = false;
    using Storage = yugo::system_detail::SocketStorage;
    static int64_t finish(long fd) {
        if (fd >= 0 && fd < 3) {
            long replacement;
            do {
                replacement = call(FileControl, fd, 1030, 3);
            } while (replacement == -4);
            call(Close, fd);
            return replacement;
        }
        return fd;
    }
    static int64_t open(int family, int type) {
        return finish(call(Socket, family, type | 02000000 | 04000, 0));
    }
    static int32_t pair(int type, YugoSocketPair& output) {
        int descriptors[2];
        auto result =
            call(SocketPair, unix_family, type | 02000000 | 04000, 0, address(descriptors));
        if (result < 0) {
            return static_cast<int32_t>(-result);
        }
        auto first = finish(descriptors[0]), second = finish(descriptors[1]);
        if (first < 0 || second < 0) {
            if (first >= 0) {
                call(Close, first);
            }
            if (second >= 0) {
                call(Close, second);
            }
            return static_cast<int32_t>(-(first < 0 ? first : second));
        }
        output = {first, second};
        return 0;
    }
    static int64_t buffer(int fd, int receive, int requested) {
        int option = receive ? 8 : 7;
        if (requested) {
            auto result = call(SocketSetOption, fd, 1, option, address(&requested), 4);
            if (result < 0) {
                return result;
            }
        }
        int result = 0;
        uint32_t size = sizeof result;
        auto status = call(SocketGetOption, fd, 1, option, address(&result), address(&size));
        return status < 0 ? status : result;
    }
    static int bind(int fd, const Storage& value) {
        return static_cast<int>(-call(SocketBind, fd, address(value.bytes), value.length));
    }
    static int connect(int fd, const Storage& value) {
        auto result = call(SocketConnect, fd, address(value.bytes), value.length);
        return result == -115 || result == -114 ? 11 : static_cast<int>(-result);
    }
    static int listen(int fd, int backlog) {
        return static_cast<int>(-call(SocketListen, fd, backlog));
    }
    static int shutdown(int fd, int direction) {
        return static_cast<int>(-call(SocketShutdown, fd, direction));
    }
    static int option(int fd, int kind, int value) {
        int level = kind == 5 ? 1 : kind == 6 ? 6 : 41;
        int option = kind == 5 ? 2 : kind == 6 ? 1 : 26;
        return static_cast<int>(-call(SocketSetOption, fd, level, option, address(&value), 4));
    }
    static int name(int fd, bool peer, Storage& output) {
        output.length = sizeof output.bytes;
        return static_cast<int>(-call(peer ? SocketPeer : SocketName, fd, address(output.bytes),
                                      address(&output.length)));
    }
    static int error(int fd) {
        int result = 0;
        uint32_t size = sizeof result;
        auto status = call(SocketGetOption, fd, 1, 4, address(&result), address(&size));
        return status < 0 ? static_cast<int>(-status) : result;
    }
    static int64_t accept(int fd, Storage& output) {
        output.length = sizeof output.bytes;
        return finish(call(SocketAccept, fd, address(output.bytes), address(&output.length),
                           02000000 | 04000));
    }
    static void close(int fd) {
        call(Close, fd);
    }
    static int64_t send(int fd, const void* bytes, int64_t count, const Storage& destination) {
        return call(SocketSend, fd, address(bytes), count, 0x4000, // MSG_NOSIGNAL
                    destination.length ? address(destination.bytes) : 0, destination.length);
    }
    static int64_t receive(int fd, void* bytes, int64_t capacity, bool datagram, Storage& source,
                           int32_t& truncated) {
        SocketVector vector{bytes, static_cast<uintptr_t>(capacity)};
        SocketMessage message{};
        message.vectors = &vector;
        message.vector_count = 1;
        if (datagram) {
            message.name = source.bytes;
            message.name_length = sizeof source.bytes;
        }
        auto result = call(SocketReceiveMessage, fd, address(&message), 0);
        source.length = message.name_length;
        truncated = datagram && (message.flags & 0x20) ? 1 : 0;
        return result;
    }
    static int64_t send_vectored(int fd, const YugoIoVector* vectors, int64_t count,
                                 const Storage& destination) {
        SocketVector native[16]{};
        for (int64_t i = 0; i < count; ++i) {
            native[i] = {vectors[i].base, static_cast<uintptr_t>(vectors[i].count)};
        }
        SocketMessage message{};
        message.vectors = native;
        message.vector_count = count;
        message.name = destination.length ? const_cast<uint8_t*>(destination.bytes) : nullptr;
        message.name_length = destination.length;
        return call(SocketSendMessage, fd, address(&message), 0x4040); // NOSIGNAL | DONTWAIT
    }
    static int64_t receive_vectored(int fd, const YugoIoVector* vectors, int64_t count,
                                    bool datagram, Storage& source, int32_t& truncated) {
        SocketVector native[16]{};
        for (int64_t i = 0; i < count; ++i) {
            native[i] = {vectors[i].base, static_cast<uintptr_t>(vectors[i].count)};
        }
        SocketMessage message{};
        message.vectors = native;
        message.vector_count = count;
        if (datagram) {
            message.name = source.bytes;
            message.name_length = sizeof source.bytes;
        }
        auto result = call(SocketReceiveMessage, fd, address(&message), 0x40);
        source.length = message.name_length;
        truncated = datagram && (message.flags & 0x20) ? 1 : 0;
        return result;
    }
    static int32_t wait(int fd, int32_t events, int64_t timeout) {
        struct PollDescriptor {
            int32_t fd;
            int16_t events, returned;
        };
        PollDescriptor descriptor{
            fd, static_cast<int16_t>(((events & 1) ? 1 : 0) | ((events & 2) ? 4 : 0)), 0};
        int64_t duration[2] = {timeout / 1000000000, timeout % 1000000000};
        auto result = call(Poll, address(&descriptor), 1, address(duration), 0, 8);
        if (result < 0) {
            return static_cast<int32_t>(result);
        }
        if (descriptor.returned & 32) {
            return -9;
        }
        if (descriptor.returned & (8 | 16)) {
            return events;
        }
        return ((descriptor.returned & 1) ? 1 : 0) | ((descriptor.returned & 4) ? 2 : 0);
    }
};
using LinuxNetwork = yugo::system_detail::SocketOperations<LinuxSockets>;
} // namespace yugo::rt::linux_abi
#endif
