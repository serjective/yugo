#ifndef YUGO_DETAIL_HOST_IPC_H
#define YUGO_DETAIL_HOST_IPC_H
#include "yugo/detail/descriptor_messages.h"
#include "yugo/detail/host_processes.h"
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#if defined(__linux__)
#include <sys/syscall.h>
#endif
namespace yugo::host_ipc {
inline int64_t shared_memory(int64_t size) {
    if (size <= 0) {
        return -EINVAL;
    }
    int fd = -1;
#ifdef __APPLE__
    // Darwin SHM names are limited to 31 bytes. Never leave a persistent name.
    for (unsigned attempt = 0; attempt < 16; ++attempt) {
        uint8_t random[12];
        if (getentropy(random, sizeof random)) {
            return -errno;
        }
        char name[31] = "/yugo-";
        const char hex[] = "0123456789abcdef";
        for (unsigned i = 0; i < 12; ++i) {
            name[6 + i * 2] = hex[random[i] >> 4];
            name[7 + i * 2] = hex[random[i] & 15];
        }
        pthread_mutex_lock(&host_processes::spawn_mutex);
        fd = shm_open(name, O_RDWR | O_CREAT | O_EXCL, 0600);
        auto error = errno;
        if (fd >= 0) {
            if (shm_unlink(name)) {
                error = errno;
                close(fd);
                fd = -1;
            } else {
                fd = host_processes::normalize(fd);
                if (fd < 0) {
                    error = -fd;
                    fd = -1;
                }
            }
        }
        pthread_mutex_unlock(&host_processes::spawn_mutex);
        if (fd >= 0) {
            break;
        }
        if (error != EEXIST) {
            return -error;
        }
    }
    if (fd < 0) {
        return -EEXIST;
    }
#else
    auto created = syscall(SYS_memfd_create, "yugo-shared", 1);
    if (created < 0) {
        return -errno;
    }
    fd = host_processes::normalize(static_cast<int>(created));
    if (fd < 0) {
        return fd;
    }
#endif
    if (ftruncate(fd, size)) {
        auto error = errno;
        close(fd);
        return -error;
    }
    return fd;
}
inline int socket_type(int64_t fd) {
    if (fd < 3 || fd > INT32_MAX) {
        return -EBADF;
    }
    sockaddr_storage address{};
    socklen_t length = sizeof address;
    if (getsockname(static_cast<int>(fd), reinterpret_cast<sockaddr*>(&address), &length)) {
        return -errno;
    }
    if (address.ss_family != AF_UNIX) {
        return -ENOTSUP;
    }
    int type = 0;
    length = sizeof type;
    if (getsockopt(static_cast<int>(fd), SOL_SOCKET, SO_TYPE, &type, &length)) {
        return -errno;
    }
    return type == SOCK_STREAM ? 1 : type == SOCK_DGRAM ? 2 : -ENOTSUP;
}
inline int64_t send_descriptor(int64_t socket, int64_t fd, const void* bytes, int64_t count) {
    auto type = socket_type(socket);
    if (type < 0) {
        return type;
    }
    if (fd < 0 || fd > INT32_MAX) {
        return -EBADF;
    }
    if (!bytes || count <= 0 || count > system_detail::io_byte_limit) {
        return -EINVAL;
    }
    alignas(cmsghdr) uint8_t control[CMSG_SPACE(sizeof(int))]{};
    iovec vector{const_cast<void*>(bytes), static_cast<size_t>(count)};
    msghdr message{};
    message.msg_iov = &vector;
    message.msg_iovlen = 1;
    message.msg_control = control;
    message.msg_controllen = sizeof control;
    auto header = CMSG_FIRSTHDR(&message);
    header->cmsg_len = CMSG_LEN(sizeof(int));
    header->cmsg_level = SOL_SOCKET;
    header->cmsg_type = SCM_RIGHTS;
    auto descriptor = static_cast<int>(fd);
    __builtin_memcpy(CMSG_DATA(header), &descriptor, sizeof descriptor);
    int flags = MSG_DONTWAIT;
#ifndef __APPLE__
    flags |= MSG_NOSIGNAL;
#endif
    auto result = sendmsg(static_cast<int>(socket), &message, flags);
    return result < 0 ? -errno : result;
}
inline int64_t receive_descriptor(int64_t socket, void* bytes, int64_t count,
                                  YugoDescriptorReceive& output) {
    auto type = socket_type(socket);
    if (type < 0) {
        return type;
    }
    if (!bytes || count <= 0 || count > system_detail::io_byte_limit) {
        return -EINVAL;
    }
#ifdef __APPLE__
    // XNU transfers all rights before copying control data; truncated descriptors cannot
    // be recovered for closing. Reserve its full 512-descriptor bound plus alignment.
    alignas(cmsghdr) uint8_t control[4096]{};
#else
    alignas(cmsghdr) uint8_t control[256]{};
#endif
    iovec vector{bytes, static_cast<size_t>(count)};
    msghdr message{};
    message.msg_iov = &vector;
    message.msg_iovlen = 1;
    message.msg_control = control;
    message.msg_controllen = sizeof control;
    int flags = MSG_DONTWAIT;
#ifdef __APPLE__
    constexpr bool bsd = true;
#else
    constexpr bool bsd = false;
    flags |= MSG_CMSG_CLOEXEC;
#endif
    pthread_mutex_lock(&host_processes::spawn_mutex);
    auto result = recvmsg(static_cast<int>(socket), &message, flags);
    auto error = errno;
    int64_t fd = -1;
    if (result >= 0) {
        fd = system_detail::received_descriptor(
            control, message.msg_controllen, bsd, (message.msg_flags & MSG_CTRUNC) != 0, result,
            type == 2, [](int value) { close(value); },
            [](int value) { return host_processes::normalize(value); });
    }
    pthread_mutex_unlock(&host_processes::spawn_mutex);
    if (result < 0) {
        return -error;
    }
    if (fd < 0 && !(fd == -1 && result == 0 && type == 1)) {
        return fd;
    }
    output = {fd, type == 2 && (message.msg_flags & MSG_TRUNC) ? 1 : 0, 0};
    return result;
}
}
#endif
