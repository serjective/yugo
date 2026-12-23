#ifndef YUGO_DETAIL_DESCRIPTOR_MESSAGES_H
#define YUGO_DETAIL_DESCRIPTOR_MESSAGES_H
#include "yugo/system_io.h"
#include "yugo/system_ipc.h"
namespace yugo::system_detail {
// The kernel validates control messages before delivery. Still bound every length and
// collect all delivered rights before deciding whether the message meets our contract.
// Darwin and i386 Linux have 32-bit lengths and 4-byte alignment.
template <class Close, class Finish>
int64_t received_descriptor(const uint8_t* control, uint64_t size, bool bsd, bool truncated,
                            int64_t amount, bool datagram, Close close, Finish finish) {
    int descriptors[64]{};
    unsigned count = 0;
    bool valid = !truncated;
    const bool small = bsd || sizeof(uintptr_t) == 4;
    const uint64_t header = small ? 12 : 16, alignment = small ? 4 : 8;
    uint64_t offset = 0;
    while (offset < size) {
        if (size - offset < header) {
            valid = false;
            break;
        }
        uint64_t length = 0;
        int32_t level = 0, type = 0;
        if (small) {
            uint32_t short_length;
            __builtin_memcpy(&short_length, control + offset, 4);
            length = short_length;
        } else {
            __builtin_memcpy(&length, control + offset, 8);
        }
        __builtin_memcpy(&level, control + offset + header - 8, 4);
        __builtin_memcpy(&type, control + offset + header - 4, 4);
        if (length < header) {
            valid = false;
            break;
        }
        // Darwin can retain the original cmsg_len when MSG_CTRUNC shortens the
        // control buffer. The complete descriptors that did fit were installed
        // in this process and must still be closed before rejecting the message.
        bool overlong = length > size - offset;
        auto available = overlong ? size - offset : length;
        if (overlong) {
            valid = false;
        }
        if (level == (bsd ? 0xffff : 1) && type == 1) {
            if ((length - header) % 4) {
                valid = false;
            }
            for (uint64_t i = header; i + 4 <= available; i += 4) {
                int32_t fd;
                __builtin_memcpy(&fd, control + offset + i, 4);
                if (fd < 0) {
                    valid = false;
                } else if (count == 64) {
                    close(fd);
                    valid = false;
                } else {
                    descriptors[count++] = fd;
                }
            }
        } else {
            valid = false;
        }
        if (overlong) {
            break;
        }
        auto step = (length + alignment - 1) & ~(alignment - 1);
        if (step > size - offset) {
            offset = size;
        } else {
            offset += step;
        }
    }
    if (!datagram && amount == 0 && count == 0 && valid) {
        return -1;
    } // EOF sentinel, not errno.
    if (amount <= 0 || count != 1 || !valid) {
        for (unsigned i = 0; i < count; ++i) {
            close(descriptors[i]);
        }
        return -22;
    }
    // finish takes ownership even when normalization or CLOEXEC setup fails.
    return finish(descriptors[0]);
}
}
#endif
