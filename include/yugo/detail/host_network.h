#ifndef YUGO_DETAIL_HOST_NETWORK_H
#define YUGO_DETAIL_HOST_NETWORK_H
#include "yugo/detail/host_processes.h"
#include "yugo/detail/socket_operations.h"
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/socket.h>
#include <sys/un.h>
namespace yugo::system_detail {
struct HostSockets {
    static constexpr int ipv4 = AF_INET, ipv6 = AF_INET6, unix_family = AF_UNIX;
    static constexpr int invalid = EINVAL, bad_descriptor = EBADF, unsupported = ENOTSUP;
#if defined(__APPLE__)
    static constexpr bool bsd = true;
#else
    static constexpr bool bsd = false;
#endif
    static int finish(int fd) {
        if (fd < 0) {
            return -errno;
        }
        if (fd < 3) {
            int replacement;
            do {
                replacement = fcntl(fd, F_DUPFD_CLOEXEC, 3);
            } while (replacement < 0 && errno == EINTR);
            int error = errno;
            ::close(fd);
            if (replacement < 0) {
                return -error;
            }
            fd = replacement;
        }
        int result;
        do {
            result = fcntl(fd, F_SETFD, FD_CLOEXEC);
        } while (result < 0 && errno == EINTR);
        if (result >= 0) {
            do {
                result = fcntl(fd, F_SETFL, O_NONBLOCK);
            } while (result < 0 && errno == EINTR);
        }
#if defined(__APPLE__)
        if (result >= 0) {
            int enabled = 1;
            do {
                result = setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &enabled, sizeof enabled);
            } while (result < 0 && errno == EINTR);
        }
#endif
        if (result < 0) {
            int error = errno;
            ::close(fd);
            return -error;
        }
        return fd;
    }
    static int64_t open(int family, int type) {
        // macOS lacks atomic SOCK_CLOEXEC/accept4. Share the spawn lock so
        // Yugo children never inherit a socket from this creation window.
        pthread_mutex_lock(&host_processes::spawn_mutex);
#if defined(__APPLE__)
        int result = finish(::socket(family, type, 0));
#else
        int result = finish(::socket(family, type | SOCK_CLOEXEC | SOCK_NONBLOCK, 0));
#endif
        pthread_mutex_unlock(&host_processes::spawn_mutex);
        return result;
    }
    static int bind(int fd, const SocketStorage& address) {
        return ::bind(fd, reinterpret_cast<const sockaddr*>(address.bytes), address.length) < 0
                   ? errno
                   : 0;
    }
    static int32_t pair(int type, YugoSocketPair& output) {
        int descriptors[2];
        pthread_mutex_lock(&host_processes::spawn_mutex);
#if defined(__APPLE__)
        auto result = socketpair(AF_UNIX, type, 0, descriptors);
#else
        auto result = socketpair(AF_UNIX, type | SOCK_CLOEXEC | SOCK_NONBLOCK, 0, descriptors);
#endif
        int error = result < 0 ? errno : 0;
        if (!error) {
            descriptors[0] = finish(descriptors[0]);
            descriptors[1] = finish(descriptors[1]);
            if (descriptors[0] < 0 || descriptors[1] < 0) {
                error = -(descriptors[0] < 0 ? descriptors[0] : descriptors[1]);
                if (descriptors[0] >= 0) {
                    ::close(descriptors[0]);
                }
                if (descriptors[1] >= 0) {
                    ::close(descriptors[1]);
                }
            } else {
                output = {descriptors[0], descriptors[1]};
            }
        }
        pthread_mutex_unlock(&host_processes::spawn_mutex);
        return error;
    }
    static int64_t buffer(int fd, int receive, int requested) {
        int option = receive ? SO_RCVBUF : SO_SNDBUF;
        if (requested && setsockopt(fd, SOL_SOCKET, option, &requested, sizeof requested) < 0) {
            return -errno;
        }
        int result = 0;
        socklen_t length = sizeof result;
        return getsockopt(fd, SOL_SOCKET, option, &result, &length) < 0 ? -errno : result;
    }
    static int connect(int fd, const SocketStorage& address) {
        if (::connect(fd, reinterpret_cast<const sockaddr*>(address.bytes), address.length) == 0) {
            return 0;
        }
        return errno == EINPROGRESS || errno == EALREADY ? EAGAIN : errno;
    }
    static int listen(int fd, int backlog) {
        return ::listen(fd, backlog) < 0 ? errno : 0;
    }
    static int shutdown(int fd, int direction) {
        return ::shutdown(fd, direction) < 0 ? errno : 0;
    }
    static int option(int fd, int kind, int value) {
        int level = kind == 5 ? SOL_SOCKET : kind == 6 ? IPPROTO_TCP : IPPROTO_IPV6;
        int option = kind == 5 ? SO_REUSEADDR : kind == 6 ? TCP_NODELAY : IPV6_V6ONLY;
        return setsockopt(fd, level, option, &value, sizeof value) < 0 ? errno : 0;
    }
    static int name(int fd, bool peer, SocketStorage& output) {
        socklen_t length = sizeof output.bytes;
        auto address = reinterpret_cast<sockaddr*>(output.bytes);
        auto result = peer ? getpeername(fd, address, &length) : getsockname(fd, address, &length);
        output.length = length;
        return result < 0 ? errno : 0;
    }
    static int error(int fd) {
        int result = 0;
        socklen_t length = sizeof result;
        return getsockopt(fd, SOL_SOCKET, SO_ERROR, &result, &length) < 0 ? errno : result;
    }
    static int64_t accept(int fd, SocketStorage& output) {
        socklen_t length = sizeof output.bytes;
        pthread_mutex_lock(&host_processes::spawn_mutex);
#if defined(__APPLE__)
        auto result = finish(::accept(fd, reinterpret_cast<sockaddr*>(output.bytes), &length));
#else
        auto result = finish(::accept4(fd, reinterpret_cast<sockaddr*>(output.bytes), &length,
                                       SOCK_CLOEXEC | SOCK_NONBLOCK));
#endif
        pthread_mutex_unlock(&host_processes::spawn_mutex);
        output.length = length;
        return result;
    }
    static void close(int fd) {
        ::close(fd);
    }
    static int64_t send(int fd, const void* bytes, int64_t count, const SocketStorage& address) {
        int flags = 0;
#if !defined(__APPLE__)
        flags = MSG_NOSIGNAL;
#endif
        auto result =
            sendto(fd, bytes, static_cast<size_t>(count), flags,
                   address.length ? reinterpret_cast<const sockaddr*>(address.bytes) : nullptr,
                   address.length);
        return result < 0 ? -errno : result;
    }
    static int64_t receive(int fd, void* bytes, int64_t capacity, bool datagram,
                           SocketStorage& address, int32_t& truncated) {
        iovec buffer{bytes, static_cast<size_t>(capacity)};
        msghdr message{};
        message.msg_iov = &buffer;
        message.msg_iovlen = 1;
        if (datagram) {
            message.msg_name = address.bytes;
            message.msg_namelen = sizeof address.bytes;
        }
        auto result = recvmsg(fd, &message, 0);
        if (result < 0) {
            return -errno;
        }
        address.length = message.msg_namelen;
        truncated = datagram && (message.msg_flags & MSG_TRUNC) ? 1 : 0;
        return result;
    }
    static int64_t send_vectored(int fd, const YugoIoVector* vectors, int64_t count,
                                 const SocketStorage& address) {
        iovec native[16]{};
        for (int64_t i = 0; i < count; ++i) {
            native[i] = {vectors[i].base, static_cast<size_t>(vectors[i].count)};
        }
        msghdr message{};
        message.msg_iov = native;
        message.msg_iovlen = static_cast<int>(count);
        message.msg_name = address.length ? const_cast<uint8_t*>(address.bytes) : nullptr;
        message.msg_namelen = address.length;
        int flags = MSG_DONTWAIT;
#ifndef __APPLE__
        flags |= MSG_NOSIGNAL;
#endif
        auto result = sendmsg(fd, &message, flags);
        return result < 0 ? -errno : result;
    }
    static int64_t receive_vectored(int fd, const YugoIoVector* vectors, int64_t count,
                                    bool datagram, SocketStorage& address, int32_t& truncated) {
        iovec native[16]{};
        for (int64_t i = 0; i < count; ++i) {
            native[i] = {vectors[i].base, static_cast<size_t>(vectors[i].count)};
        }
        msghdr message{};
        message.msg_iov = native;
        message.msg_iovlen = static_cast<int>(count);
        if (datagram) {
            message.msg_name = address.bytes;
            message.msg_namelen = sizeof address.bytes;
        }
        auto result = recvmsg(fd, &message, MSG_DONTWAIT);
        if (result < 0) {
            return -errno;
        }
        address.length = message.msg_namelen;
        truncated = datagram && (message.msg_flags & MSG_TRUNC) ? 1 : 0;
        return result;
    }
    static int32_t wait(int fd, int32_t events, int64_t timeout) {
        pollfd descriptor{
            fd, static_cast<short>(((events & 1) ? POLLIN : 0) | ((events & 2) ? POLLOUT : 0)), 0};
        auto result = poll(&descriptor, 1, static_cast<int>((timeout + 999999) / 1000000));
        if (result < 0) {
            return -errno;
        }
        if (descriptor.revents & POLLNVAL) {
            return -EBADF;
        }
        if (descriptor.revents & (POLLHUP | POLLERR)) {
            return events;
        }
        return ((descriptor.revents & POLLIN) ? 1 : 0) | ((descriptor.revents & POLLOUT) ? 2 : 0);
    }
};
using HostNetwork = SocketOperations<HostSockets>;
}
#endif
