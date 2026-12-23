#include "yugo/system_ipc.h"
#if defined(__linux__)
#include "platform/linux_network.h"
#include "yugo/detail/descriptor_messages.h"
using namespace yugo::rt::linux_abi;
namespace {
int socket_type(int64_t fd) {
    if (fd < 3 || fd > INT32_MAX) {
        return -9;
    }
    yugo::system_detail::SocketStorage storage;
    auto result = LinuxSockets::name(static_cast<int>(fd), false, storage);
    if (result) {
        return -result;
    }
    uint16_t family = 0;
    __builtin_memcpy(&family, storage.bytes, 2);
    if (family != 1) {
        return -95;
    }
    int type = 0;
    uint32_t size = sizeof type;
    auto error = call(SocketGetOption, fd, 1, 3, address(&type), address(&size));
    return error < 0 ? static_cast<int>(error) : type == 1 || type == 2 ? type : -95;
}
} // namespace
extern "C" {
int64_t _yugo_sys_shared_memory(int64_t size) {
    if (size <= 0) {
        return -22;
    }
    auto fd = LinuxSockets::finish(call(MemoryFile, address("yugo-shared"), 1));
    if (fd < 0) {
        return fd;
    }
    auto error = call(Resize, fd, size, size >> 32);
    if (error < 0) {
        call(Close, fd);
        return error;
    }
    return fd;
}
int64_t _yugo_sys_socket_send_descriptor(int64_t socket, int64_t fd, const void* bytes,
                                         int64_t count) {
    auto type = socket_type(socket);
    if (type < 0) {
        return type;
    }
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    if (!bytes || count <= 0 || count > yugo::system_detail::io_byte_limit) {
        return -22;
    }
    struct Control {
        uintptr_t length;
        int32_t level, type, descriptor;
    } control{sizeof(uintptr_t) + 12, 1, 1, static_cast<int32_t>(fd)};
    SocketVector vector{const_cast<void*>(bytes), static_cast<uintptr_t>(count)};
    SocketMessage message{};
    message.vectors = &vector;
    message.vector_count = 1;
    message.control = &control;
    message.control_length = sizeof control;
    return call(SocketSendMessage, socket, address(&message), 0x4040);
}
int64_t _yugo_sys_socket_receive_descriptor(int64_t socket, void* bytes, int64_t count,
                                            YugoDescriptorReceive* output) {
    auto type = socket_type(socket);
    if (type < 0) {
        return type;
    }
    if (!output || !bytes || count <= 0 || count > yugo::system_detail::io_byte_limit) {
        return -22;
    }
    alignas(8) uint8_t control[256]{};
    SocketVector vector{bytes, static_cast<uintptr_t>(count)};
    SocketMessage message{};
    message.vectors = &vector;
    message.vector_count = 1;
    message.control = control;
    message.control_length = sizeof control;
    auto result = call(SocketReceiveMessage, socket, address(&message),
                       0x40000040); // CMSG_CLOEXEC | DONTWAIT
    if (result < 0) {
        return result;
    }
    auto fd = yugo::system_detail::received_descriptor(
        control, message.control_length, false, (message.flags & 8) != 0, result, type == 2,
        [](int value) { call(Close, value); },
        [](int value) { return LinuxSockets::finish(value); });
    if (fd < 0 && !(fd == -1 && result == 0 && type == 1)) {
        return fd;
    }
    *output = {fd, type == 2 && (message.flags & 0x20) ? 1 : 0, 0};
    return result;
}
}
#else
#include "yugo/detail/host_ipc.h"
extern "C" {
int64_t _yugo_sys_shared_memory(int64_t size) {
    return yugo::host_ipc::shared_memory(size);
}
int64_t _yugo_sys_socket_send_descriptor(int64_t socket, int64_t fd, const void* bytes,
                                         int64_t count) {
    return yugo::host_ipc::send_descriptor(socket, fd, bytes, count);
}
int64_t _yugo_sys_socket_receive_descriptor(int64_t socket, void* bytes, int64_t count,
                                            YugoDescriptorReceive* output) {
    return output ? yugo::host_ipc::receive_descriptor(socket, bytes, count, *output) : -22;
}
}
#endif
