#ifndef YUGO_RT_WINDOWS_NETWORK_H
#define YUGO_RT_WINDOWS_NETWORK_H
#include "windows_abi.h"
#include "windows_socket.h"
#include "yugo/detail/socket_operations.h"

namespace yugo::rt::win::winsock {
using Socket = uintptr_t;
constexpr Socket invalid_socket = ~Socket(0);
constexpr int socket_level = 0xffff;
struct Buffer {
    Word size;
    void* bytes;
};
struct SocketSet {
    Word count;
    Socket sockets[64];
};
struct Timeout {
    int32_t seconds, microseconds;
};
static_assert(sizeof(Buffer) == 2 * sizeof(void*) && sizeof(SocketSet) == 65 * sizeof(void*) &&
              sizeof(Timeout) == 8);

extern "C" {
#define WSA_API __declspec(dllimport) __stdcall
WSA_API int WSAStartup(uint16_t, void*);
WSA_API int WSACleanup();
WSA_API int WSAGetLastError();
WSA_API Socket WSASocketW(int, int, int, void*, Word, Word);
WSA_API int closesocket(Socket);
WSA_API int ioctlsocket(Socket, int32_t, Word*);
WSA_API int bind(Socket, const void*, int);
WSA_API int connect(Socket, const void*, int);
WSA_API int listen(Socket, int);
WSA_API Socket accept(Socket, void*, int*);
WSA_API int shutdown(Socket, int);
WSA_API int getsockname(Socket, void*, int*);
WSA_API int getpeername(Socket, void*, int*);
WSA_API int getsockopt(Socket, int, int, void*, int*);
WSA_API int setsockopt(Socket, int, int, const void*, int);
WSA_API int WSASend(Socket, Buffer*, Word, Word*, Word, void*, void*);
WSA_API int WSASendTo(Socket, Buffer*, Word, Word*, Word, const void*, int, void*, void*);
WSA_API int WSARecv(Socket, Buffer*, Word, Word*, Word*, void*, void*);
WSA_API int WSARecvFrom(Socket, Buffer*, Word, Word*, Word*, void*, int*, void*, void*);
WSA_API int select(int, SocketSet*, SocketSet*, SocketSet*, const Timeout*);
#undef WSA_API
}

// Keep pointer-sized SOCKET values out of the portable i32 descriptor space.
// A live owner lends its socket for the full operation. Only publication and
// close take the table lock. Reusing a slot changes the descriptor generation.
constexpr unsigned capacity = 4096;
struct Slot {
    Atomic<int> token;
    Atomic<Socket> socket;
};
inline Slot slots[capacity]{};
inline SrwLock mutex{};
inline unsigned next_slot = 0;

inline Socket lookup(int fd) {
    if (!socket_descriptor(fd)) {
        return invalid_socket;
    }
    auto& slot = slots[(fd >> 2) % capacity];
    return slot.token.load(acquire) == fd ? slot.socket.load(relaxed) : invalid_socket;
}

inline int64_t close(int fd) {
    auto& slot = slots[(fd >> 2) % capacity];
    AcquireSRWLockExclusive(&mutex);
    if (slot.token.load(relaxed) != fd) {
        ReleaseSRWLockExclusive(&mutex);
        return -6;
    }
    auto socket = slot.socket.load(relaxed);
    slot.token.store(-fd, release);
    ReleaseSRWLockExclusive(&mutex);
    int error = closesocket(socket) ? WSAGetLastError() : 0;
    WSACleanup();
    return -error;
}

inline int publish(Socket socket) {
    AcquireSRWLockExclusive(&mutex);
    for (unsigned i = 0; i < capacity; ++i) {
        unsigned index = next_slot++ % capacity;
        auto& slot = slots[index];
        int previous = slot.token.load(relaxed);
        if (previous > 0) {
            continue;
        }
        unsigned id = previous ? unsigned(-previous) + 4 * capacity : 0;
        if (!id || id > INT32_MAX) {
            id = socket_tag | (index << 2);
        }
        slot.socket.store(socket, relaxed);
        socket_closer.store(close, release);
        slot.token.store(int(id), release);
        ReleaseSRWLockExclusive(&mutex);
        return int(id);
    }
    ReleaseSRWLockExclusive(&mutex);
    return -10024; // WSAEMFILE
}

// Each open or accepted owner holds one Winsock reference, including in
// DLLs. Never initialize Winsock at module load or clean it up in DllMain.
inline int startup() {
    alignas(8) uint8_t data[408]; // Win64 WSADATA
    return WSAStartup(0x0202, data);
}
inline int finish(Socket socket) {
    Word enabled = 1;
    int result;
    if (socket == invalid_socket) {
        result = -WSAGetLastError();
    } else if (!SetHandleInformation(reinterpret_cast<Handle>(socket), 1, 0)) {
        result = -int(GetLastError());
    } else if (ioctlsocket(socket, int32_t(0x8004667e), &enabled)) { // FIONBIO
        result = -WSAGetLastError();
    } else {
        result = publish(socket);
    }
    if (result < 0) {
        if (socket != invalid_socket) {
            closesocket(socket);
        }
        WSACleanup();
    }
    return result;
}

struct Sockets {
    static constexpr int ipv4 = 2, ipv6 = 23, unix_family = 1;
    static constexpr int invalid = 87, bad_descriptor = 6, unsupported = 50;
    static constexpr bool bsd = false;
    using Storage = system_detail::SocketStorage;

    static int open(int family, int type) {
        if (family == unix_family) {
            return -unsupported;
        }
        if (int error = startup()) {
            return -error;
        }
        constexpr Word no_inherit = 0x80;
        return finish(WSASocketW(family, type, 0, nullptr, 0, no_inherit));
    }
    static int pair(int, YugoSocketPair&) {
        return unsupported;
    }
    static void close(int fd) {
        winsock::close(fd);
    }
    static int buffer(int fd, int receive, int requested) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return -bad_descriptor;
        }
        int option = receive ? 0x1002 : 0x1001; // SO_RCVBUF, SO_SNDBUF
        if (requested && setsockopt(socket, socket_level, option, &requested, sizeof requested)) {
            return -WSAGetLastError();
        }
        int value = 0, size = sizeof value;
        return getsockopt(socket, socket_level, option, &value, &size) ? -WSAGetLastError() : value;
    }
    static int bind(int fd, const Storage& address) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return bad_descriptor;
        }
        return winsock::bind(socket, address.bytes, address.length) ? WSAGetLastError() : 0;
    }
    static int connect(int fd, const Storage& address) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return bad_descriptor;
        }
        return winsock::connect(socket, address.bytes, address.length) ? WSAGetLastError() : 0;
    }
    static int listen(int fd, int backlog) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return bad_descriptor;
        }
        return winsock::listen(socket, backlog) ? WSAGetLastError() : 0;
    }
    static int shutdown(int fd, int direction) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return bad_descriptor;
        }
        return winsock::shutdown(socket, direction) ? WSAGetLastError() : 0;
    }
    static int option(int fd, int operation, int value) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return bad_descriptor;
        }
        // SO_REUSEADDR, TCP_NODELAY and IPV6_V6ONLY.
        int level = operation == 5 ? socket_level : operation == 6 ? 6 : 41;
        int name = operation == 5 ? 4 : operation == 6 ? 1 : 27;
        return setsockopt(socket, level, name, &value, sizeof value) ? WSAGetLastError() : 0;
    }
    static int name(int fd, bool peer, Storage& result) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return bad_descriptor;
        }
        int size = sizeof result.bytes;
        int status = peer ? getpeername(socket, result.bytes, &size)
                          : getsockname(socket, result.bytes, &size);
        result.length = size;
        return status ? WSAGetLastError() : 0;
    }
    static int error(int fd) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return bad_descriptor;
        }
        // Wine can return a peer address and SO_ERROR == 0 while the
        // connection is still pending. A timed-out wait is not completion.
        int ready = wait(fd, 2, 0);
        if (ready <= 0) {
            return ready < 0 ? -ready : 10035; // WSAEWOULDBLOCK
        }
        int value = 0, size = sizeof value;
        return getsockopt(socket, socket_level, 0x1007, &value, &size) ? WSAGetLastError() : value;
    }
    static int accept(int fd, Storage& peer) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return -bad_descriptor;
        }
        int size = sizeof peer.bytes;
        auto client = winsock::accept(socket, peer.bytes, &size);
        if (client == invalid_socket) {
            return -WSAGetLastError();
        }
        if (int error = startup()) {
            closesocket(client);
            return -error;
        }
        peer.length = size;
        return finish(client);
    }
    static int64_t send(int fd, const void* bytes, int64_t count, const Storage& target) {
        YugoIoVector vector{const_cast<void*>(bytes), count};
        return send_vectored(fd, &vector, 1, target);
    }
    static int64_t receive(int fd, void* bytes, int64_t capacity, int datagram, Storage& source,
                           int32_t& truncated) {
        YugoIoVector vector{bytes, capacity};
        return receive_vectored(fd, &vector, 1, datagram, source, truncated);
    }
    // A zero-length datagram still requires a real buffer entry. Bounds and
    // the aggregate size were checked by SocketOperations before narrowing.
    static Word buffers(Buffer* output, const YugoIoVector* vectors, int64_t count,
                        uint8_t& empty) {
        Word used = 0;
        for (int64_t i = 0; i < count; ++i) {
            if (vectors[i].count) {
                output[used++] = {Word(vectors[i].count), vectors[i].base};
            }
        }
        if (!used) {
            output[used++] = {0, &empty};
        }
        return used;
    }
    static int64_t send_vectored(int fd, const YugoIoVector* vectors, int64_t count,
                                 const Storage& target) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return -bad_descriptor;
        }
        Buffer parts[system_detail::io_slice_limit];
        uint8_t empty = 0;
        Word used = buffers(parts, vectors, count, empty), sent = 0;
        int status = target.length ? WSASendTo(socket, parts, used, &sent, 0, target.bytes,
                                               target.length, nullptr, nullptr)
                                   : WSASend(socket, parts, used, &sent, 0, nullptr, nullptr);
        return status ? -int64_t(WSAGetLastError()) : int64_t(sent);
    }
    static int64_t receive_vectored(int fd, const YugoIoVector* vectors, int64_t count,
                                    int datagram, Storage& source, int32_t& truncated) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return -bad_descriptor;
        }
        Buffer parts[system_detail::io_slice_limit];
        uint8_t empty = 0;
        Word used = buffers(parts, vectors, count, empty), received = 0, flags = 0;
        int size = sizeof source.bytes;
        int status = datagram ? WSARecvFrom(socket, parts, used, &received, &flags, source.bytes,
                                            &size, nullptr, nullptr)
                              : WSARecv(socket, parts, used, &received, &flags, nullptr, nullptr);
        source.length = datagram ? size : 0;
        if (status) {
            int error = WSAGetLastError();
            if (datagram && error == 10040) { // WSAEMSGSIZE fills the available slices.
                truncated = 1;
                return system_detail::vector_size(vectors, count);
            }
            return -error;
        }
        return received;
    }
    static int wait(int fd, int events, int64_t timeout) {
        auto socket = lookup(fd);
        if (socket == invalid_socket) {
            return -bad_descriptor;
        }
        // A failed nonblocking connect signals the exception set. Wake the
        // caller to retrieve SO_ERROR without consuming it here.
        SocketSet reads, writes, errors;
        reads.count = writes.count = errors.count = 1;
        reads.sockets[0] = writes.sockets[0] = errors.sockets[0] = socket;
        auto micros = (timeout + 999) / 1000;
        Timeout limit{int32_t(micros / 1000000), int32_t(micros % 1000000)};
        int ready = select(0, events & 1 ? &reads : nullptr, events & 2 ? &writes : nullptr,
                           &errors, &limit);
        if (ready < 0) {
            return -WSAGetLastError();
        }
        if (!ready || errors.count) {
            return ready ? events : 0;
        }
        return events & ((reads.count ? 1 : 0) | (writes.count ? 2 : 0));
    }
};
} // namespace yugo::rt::win::winsock

namespace yugo::rt::win {
using WindowsNetwork = system_detail::SocketOperations<winsock::Sockets>;
}
#endif
