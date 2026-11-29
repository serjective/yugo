#ifndef YUGO_RUNTIME_REPORT_H
#define YUGO_RUNTIME_REPORT_H
#include "platform.h"

namespace yugo::rt {
struct Writer {
    char* data;
    uint64_t capacity, size = 0;
    bool truncated = false;
    void bytes(const char* text, uint64_t count) {
        if (count > capacity - size) {
            count = capacity - size;
            truncated = true;
        }
        copy(data + size, text, count);
        size += count;
    }
    void text(const char* value) {
        uint64_t count = 0;
        while (value[count] && count < 4096) {
            ++count;
        }
        bytes(value, count);
    }
    void number(uint64_t value) {
        char reverse[20];
        unsigned count = 0;
        do {
            reverse[count++] = static_cast<char>('0' + value % 10);
            value /= 10;
        } while (value);
        while (count) {
            bytes(&reverse[--count], 1);
        }
    }
    void hex(uint64_t value, unsigned digits = 0) {
        static constexpr char alphabet[] = "0123456789abcdef";
        char reverse[16];
        unsigned count = 0;
        do {
            reverse[count++] = alphabet[value & 15];
            value >>= 4;
        } while (value);
        while (count < digits) {
            reverse[count++] = '0';
        }
        text("0x");
        while (count) {
            bytes(&reverse[--count], 1);
        }
    }
    // JSON string contents. Invalid UTF-8 becomes U+FFFD, so the record is always
    // valid JSON even for arbitrary path bytes.
    void escaped(const char* value, uint64_t count) {
        static constexpr char alphabet[] = "0123456789abcdef";
        for (uint64_t i = 0; i < count;) {
            auto c = static_cast<unsigned char>(value[i]);
            if (c == '"' || c == '\\') {
                char pair[2] = {'\\', static_cast<char>(c)};
                bytes(pair, 2);
                ++i;
            } else if (c < 0x20 || c == 0x7f) {
                char escape[6] = {'\\', 'u', '0', '0', alphabet[c >> 4], alphabet[c & 15]};
                bytes(escape, 6);
                ++i;
            } else if (c < 0x80) {
                bytes(value + i, 1);
                ++i;
            } else {
                unsigned length = c >= 0xf0 && c < 0xf5   ? 4
                                  : c >= 0xe0             ? 3
                                  : c >= 0xc2 && c < 0xe0 ? 2
                                                          : 0;
                bool valid = length && i + length <= count;
                for (unsigned k = 1; valid && k < length; ++k) {
                    valid = (static_cast<unsigned char>(value[i + k]) & 0xc0) == 0x80;
                }
                if (valid) {
                    bytes(value + i, length);
                    i += length;
                } else {
                    text("\\ufffd");
                    ++i;
                }
            }
        }
    }
};
inline void flush(int64_t fd, const Writer& writer) {
    uint64_t done = 0;
    while (done < writer.size) {
        auto written =
            _yugo_sys_write(fd, writer.data + done, static_cast<int64_t>(writer.size - done));
        if (written <= 0) {
            return;
        }
        done += static_cast<uint64_t>(written);
    }
}
inline bool environment(const char* name, char* output, uint64_t capacity) {
    uint64_t length = 0;
    while (name[length]) {
        ++length;
    }
    char entry[1100];
    auto count = _yugo_sys_process_count(1);
    for (int64_t i = 0; i < count; ++i) {
        auto size = _yugo_sys_process_bytes(1, i, nullptr, 0);
        if (size < 0 || size >= static_cast<int64_t>(sizeof entry) ||
            _yugo_sys_process_bytes(1, i, entry, static_cast<int64_t>(sizeof entry)) != size) {
            continue;
        }
        auto total = static_cast<uint64_t>(size);
        bool match = total > length && entry[length] == '=';
        for (uint64_t k = 0; match && k < length; ++k) {
            match = entry[k] == name[k];
        }
        if (!match || total - length - 1 >= capacity) {
            continue;
        }
        copy(output, entry + length + 1, total - length - 1);
        output[total - length - 1] = 0;
        return true;
    }
    return false;
}
}
#endif
