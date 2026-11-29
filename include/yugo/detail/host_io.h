#ifndef YUGO_DETAIL_HOST_IO_H
#define YUGO_DETAIL_HOST_IO_H
#include "yugo/detail/host_files.h"
#include "yugo/system_io.h"
#include <sys/uio.h>
namespace yugo::host_files {
inline int32_t file_space(int64_t fd, int32_t operation, int64_t offset, int64_t length,
                          int32_t keep) {
    if (fd < 0 || fd > INT32_MAX) {
        return EBADF;
    }
    if (!system_detail::valid_file_space(operation, offset, length, keep)) {
        return EINVAL;
    }
#if defined(__APPLE__)
    if (operation == 2) {
        fpunchhole_t value{};
        value.fp_offset = offset;
        value.fp_length = length;
        return fcntl(static_cast<int>(fd), F_PUNCHHOLE, &value) ? errno : 0;
    }
    if (operation == 3) {
        fstore_t value{};
        value.fst_flags = F_ALLOCATEALL | F_ALLOCATEPERSIST;
        value.fst_posmode = F_PEOFPOSMODE;
        value.fst_length = length;
        return fcntl(static_cast<int>(fd), F_PREALLOCATE, &value) ? errno : 0;
    }
    return ENOTSUP;
#else
    if (operation == 3) {
        return ENOTSUP;
    }
    auto flags = (keep ? 1 : 0) | (operation == 1 ? 16 : operation == 2 ? 2 : 0);
    return syscall(SYS_fallocate, static_cast<int>(fd), flags, offset, length) ? errno : 0;
#endif
}
inline int64_t file_vector(int64_t fd, int32_t writing, int64_t offset, const YugoIoVector* vectors,
                           int64_t count) {
    if (fd < 0 || fd > INT32_MAX) {
        return -EBADF;
    }
    auto total = system_detail::vector_size(vectors, count);
    if (total < 0 || writing < 0 || writing > 1 || offset < -1 ||
        (offset >= 0 && total > INT64_MAX - offset)) {
        return -EINVAL;
    }
    iovec native[16]{};
    for (int64_t i = 0; i < count; ++i) {
        native[i] = {vectors[i].base, static_cast<size_t>(vectors[i].count)};
    }
    // pwritev must not inherit Linux O_APPEND's offset override.
    if (writing && offset >= 0) {
        auto flags = fcntl(static_cast<int>(fd), F_GETFL);
        if (flags < 0) {
            return -errno;
        }
        if (flags & O_APPEND) {
            return -EINVAL;
        }
    }
    if (writing) {
        return guarded_write(fd, offset < 0, [&] {
            return offset < 0
                       ? ::writev(static_cast<int>(fd), native, static_cast<int>(count))
                       : ::pwritev(static_cast<int>(fd), native, static_cast<int>(count), offset);
        });
    }
    auto result = offset < 0
                      ? ::readv(static_cast<int>(fd), native, static_cast<int>(count))
                      : ::preadv(static_cast<int>(fd), native, static_cast<int>(count), offset);
    return result < 0 ? -errno : result;
}
}
#endif
