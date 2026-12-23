#ifndef YUGO_SYSTEM_IO_H
#define YUGO_SYSTEM_IO_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct YugoIoVector {
    void* base;
    int64_t count;
} YugoIoVector;
// operation: 0 allocate range, 1 zero range, 2 punch hole (keep size),
// 3 Darwin physical-EOF preallocation (offset=0, keep size).
int32_t _yugo_sys_file_space(int64_t, int32_t, int64_t, int64_t, int32_t);
// writing=0 read, 1 write; offset=-1 uses the open-file position. No retained pointers.
// Negative errno or the short byte count. At most 16 slices and 16 MiB-136 bytes.
int64_t _yugo_sys_file_vector(int64_t, int32_t, int64_t, const YugoIoVector*, int64_t);
#ifdef __cplusplus
}
namespace yugo::system_detail {
inline bool valid_file_space(int32_t operation, int64_t offset, int64_t length, int32_t keep) {
    return operation >= 0 && operation <= 3 && offset >= 0 && length > 0 &&
           length <= INT64_MAX - offset && keep >= 0 && keep <= 1 && (operation < 2 || keep == 1) &&
           (operation != 3 || offset == 0);
}
inline constexpr int64_t io_slice_limit = 16, io_byte_limit = (16 << 20) - 136;
inline int64_t vector_size(const YugoIoVector* vectors, int64_t count) {
    if (count < 0 || count > io_slice_limit || (!vectors && count)) {
        return -1;
    }
    int64_t total = 0;
    for (int64_t i = 0; i < count; ++i) {
        if (vectors[i].count < 0 || vectors[i].count > io_byte_limit - total ||
            (!vectors[i].base && vectors[i].count)) {
            return -1;
        }
        total += vectors[i].count;
    }
    return total;
}
} // namespace yugo::system_detail
static_assert(sizeof(YugoIoVector) == (alignof(int64_t) == 4 && sizeof(void*) == 4 ? 12 : 16));
#endif
#endif
