#include "../platform.h"

extern "C" {
void* memcpy(void* output, const void* input, size_t size) {
    auto to = static_cast<unsigned char*>(output);
    auto from = static_cast<const unsigned char*>(input);
    for (size_t i = 0; i < size; ++i) {
        to[i] = from[i];
    }
    return output;
}
void* memmove(void* output, const void* input, size_t size) {
    auto to = static_cast<unsigned char*>(output);
    auto from = static_cast<const unsigned char*>(input);
    if (reinterpret_cast<uintptr_t>(to) <= reinterpret_cast<uintptr_t>(from)) {
        for (size_t i = 0; i < size; ++i) {
            to[i] = from[i];
        }
    } else {
        for (size_t i = size; i; --i) {
            to[i - 1] = from[i - 1];
        }
    }
    return output;
}
void* memset(void* output, int byte, size_t size) {
    auto to = static_cast<unsigned char*>(output);
    for (size_t i = 0; i < size; ++i) {
        to[i] = static_cast<unsigned char>(byte);
    }
    return output;
}
int memcmp(const void* lhs, const void* rhs, size_t size) {
    auto a = static_cast<const unsigned char*>(lhs), b = static_cast<const unsigned char*>(rhs);
    for (size_t i = 0; i < size; ++i) {
        if (a[i] != b[i]) {
            return a[i] < b[i] ? -1 : 1;
        }
    }
    return 0;
}
}
namespace yugo::rt {
void copy(void* to, const void* from, size_t count) {
    memcpy(to, from, count);
}
void move(void* to, const void* from, size_t count) {
    memmove(to, from, count);
}
} // namespace yugo::rt
