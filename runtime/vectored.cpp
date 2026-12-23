#include "yugo/system_io.h"
#if defined(__linux__)
#include "platform/linux_abi.h"
using namespace yugo::rt::linux_abi;
extern "C" int32_t _yugo_sys_file_space(int64_t fd, int32_t operation, int64_t offset,
                                        int64_t length, int32_t keep) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    if (!yugo::system_detail::valid_file_space(operation, offset, length, keep)) {
        return 22;
    }
    if (operation == 3) {
        return 95;
    }
    auto flags = (keep ? 1 : 0) | (operation == 1 ? 16 : operation == 2 ? 2 : 0);
#ifdef __i386__
    return -call(FileAllocate, fd, flags, offset, offset >> 32, length, length >> 32);
#else
    return static_cast<int32_t>(-call(FileAllocate, fd, flags, offset, length));
#endif
}
extern "C" int64_t _yugo_sys_file_vector(int64_t fd, int32_t writing, int64_t offset,
                                         const YugoIoVector* vectors, int64_t count) {
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    auto total = yugo::system_detail::vector_size(vectors, count);
    if (total < 0 || writing < 0 || writing > 1 || offset < -1 ||
        (offset >= 0 && total > INT64_MAX - offset)) {
        return -22;
    }
    if (writing && offset >= 0) {
        auto flags = call(FileControl, fd, 3);
        if (flags < 0) {
            return flags;
        }
        if (flags & 02000) {
            return -22;
        }
    }
#ifdef __i386__
    struct NativeVector {
        void* base;
        uint32_t count;
    } native[16]{};
    for (int64_t i = 0; i < count; ++i) {
        native[i] = {vectors[i].base, static_cast<uint32_t>(vectors[i].count)};
    }
#else
    auto native = vectors;
#endif
    auto transfer = [&] {
        if (offset < 0) {
            return call(writing ? WriteVector : ReadVector, fd, address(native), count);
        }
        return call(writing ? WriteVectorAt : ReadVectorAt, fd, address(native), count,
                    static_cast<uint32_t>(offset), static_cast<uint64_t>(offset) >> 32);
    };
    if (!writing) {
        return transfer();
    }
    uint64_t mask = uint64_t(1) << 12, previous = 0, pending = 0;
    auto result = call(SignalMask, 0, address(&mask), address(&previous), 8);
    if (result < 0) {
        return result;
    }
    result = call(SignalPending, address(&pending), 8);
    if (result >= 0) {
        result = transfer();
        if (result == -32 && !(pending & mask)) {
            int64_t timeout[2]{};
            while (call(SignalWait, address(&mask), 0, address(timeout), 8) == -4) {
            }
        }
    }
    call(SignalMask, 2, address(&previous), 0, 8);
    return result;
}
#else
#include "yugo/detail/host_io.h"
extern "C" int32_t _yugo_sys_file_space(int64_t fd, int32_t operation, int64_t offset,
                                        int64_t length, int32_t keep) {
    return yugo::host_files::file_space(fd, operation, offset, length, keep);
}
extern "C" int64_t _yugo_sys_file_vector(int64_t fd, int32_t writing, int64_t offset,
                                         const YugoIoVector* vectors, int64_t count) {
    return yugo::host_files::file_vector(fd, writing, offset, vectors, count);
}
#endif
