#if defined(__x86_64__) || defined(__i386__)
#include "x86_detect.h"
#endif
#include "../crash.h"
#include "../platform.h"
#include "../trace.h"
#include "linux_abi.h"
#include "yugo/system_options.h"
#if !defined(YUGO_FREESTANDING)
#include <cerrno>
#include <cstdio>
#include <sys/auxv.h>
#endif
using namespace yugo::rt::linux_abi;
namespace {
bool valid_directory(int64_t directory) {
    return directory >= -1 && directory <= INT32_MAX;
}
long directory_fd(int64_t directory) {
    return directory == -1 ? -100 : directory;
}
YugoFileKind file_kind(unsigned mode) {
    switch (mode & 0170000) { // Linux S_IFMT
    case 0100000:
        return YUGO_FILE_REGULAR;
    case 0040000:
        return YUGO_FILE_DIRECTORY;
    case 0120000:
        return YUGO_FILE_SYMLINK;
    case 0140000:
        return YUGO_FILE_SOCKET;
    default:
        return YUGO_FILE_OTHER;
    }
}
int32_t stat_metadata(const StatInfo& value, YugoFileMetadata* output) {
    if (value.blocks < 0 || value.blocks > INT64_MAX / 512) {
        return 75;
    }
    *output = {value.device,
               value.inode,
               value.size,
               value.blocks * 512,
               value.links,
               value.access_seconds,
               static_cast<int64_t>(value.access_nanoseconds),
               value.modified_seconds,
               static_cast<int64_t>(value.modified_nanoseconds),
               value.changed_seconds,
               static_cast<int64_t>(value.changed_nanoseconds),
               value.mode & 0777,
               file_kind(value.mode)};
    return 0;
}
int32_t rename_at(int64_t from, const char* source, int64_t to, const char* destination,
                  bool no_replace) {
    if (!yugo::system_detail::valid_mutation_path(source) ||
        !yugo::system_detail::valid_mutation_path(destination)) {
        return 22;
    }
    if (!valid_directory(from) || !valid_directory(to)) {
        return 9;
    }
    constexpr long rename_noreplace = 1; // Linux RENAME_NOREPLACE
    auto result = call(RenameAt2, directory_fd(from), address(source), directory_fd(to),
                       address(destination), no_replace ? rename_noreplace : 0);
    return no_replace && result == -38 ? 95 : static_cast<int32_t>(-result);
}
// 32-bit openat needs O_LARGEFILE to accept positions beyond INT32_MAX.
constexpr long file_flags = 02000000 | (sizeof(long) == 4 ? 0100000 : 0);
struct DirectoryCursor {
    int64_t descriptor;
    int64_t position;
    int64_t count;
    uint64_t cookie;
    bool ended;
    unsigned char bytes[4096];
};
} // namespace
extern "C" {
uint64_t _yugo_rt_linux_page_size = 0;
uintptr_t _yugo_rt_linux_phdr = 0;
uint64_t _yugo_rt_linux_phnum = 0;
uint64_t _yugo_rt_linux_hwcap = 0;
uint64_t _yugo_rt_linux_hwcap2 = 0;
int64_t _yugo_sys_open_at(int64_t directory, const char* path, int32_t access, int32_t creation,
                          int32_t options, int32_t permissions) {
    if (!valid_directory(directory)) {
        return -9;
    }
    if (!yugo::system_detail::valid_open_options(access, creation, options, permissions) ||
        ((options & 8) && !yugo::system_detail::valid_nofollow_path(path))) {
        return -22;
    }
    long flags = access | file_flags;
    if (creation != 0) {
        flags |= 64;
    }
    if (creation == 2) {
        flags |= 128;
    }
    if (options & 1) {
        flags |= 1024;
    }
    if (options & 2) {
        flags |= 512;
    }
    if (options & 4) {
        flags |= 04000;
    }
    if (options & 8) {
        flags |= no_follow_flag;
    }
    long result;
    do {
        result = call(OpenAt, directory_fd(directory), address(path), flags, permissions);
    } while (result == -4);
    return result;
}
int64_t _yugo_sys_entry_open(int64_t directory, const char* name) {
    if (!valid_directory(directory)) {
        return -9;
    }
    if (!yugo::system_detail::valid_entry_name(name)) {
        return -22;
    }
    long result;
    do {
        result = call(OpenAt, directory_fd(directory), address(name),
                      010000000 | no_follow_flag | 02000000);
    } while (result == -4);
    return result;
}
int64_t _yugo_sys_directory_open_entry(int64_t directory, const char* name) {
    if (!valid_directory(directory)) {
        return -9;
    }
    if (!yugo::system_detail::valid_entry_name(name)) {
        return -22;
    }
    long result;
    do {
        result = call(OpenAt, directory_fd(directory), address(name),
                      directory_flag | no_follow_flag | 02000000);
    } while (result == -4);
    return result;
}
int32_t _yugo_sys_entry_permissions(int64_t fd, int32_t permissions) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    if (permissions < 0 || permissions > 0777) {
        return 22;
    }
    auto result = call(452, fd, address(""), permissions, 0x1000 | 0x100);
    return result == -38 ? 95 : static_cast<int32_t>(-result);
}
int32_t _yugo_sys_entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    if (an < 0 || an >= 1000000000 || mn < 0 || mn >= 1000000000) {
        return 22;
    }
    int64_t times[4]{as, an, ms, mn};
    return static_cast<int32_t>(-call(FileTimes, fd, address(""), address(times), 0x1000 | 0x100));
}
int32_t _yugo_sys_filesystem_info(int64_t fd, YugoFilesystemInfo* output) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    struct StatFs {
        long type, block_size;
        uint64_t blocks, free, available, files, files_free;
        int32_t id[2];
        long name_max, fragment_size, flags, spare[4];
    } value{};
    static_assert(sizeof(StatFs) == (sizeof(long) == 4 ? 84 : 120));
    auto result =
        call(FileSystemInfo, fd, sizeof(long) == 4 ? 84 : address(&value), address(&value));
    if (result < 0) {
        return static_cast<int32_t>(-result);
    }
    *output = {static_cast<uint64_t>(value.block_size),
               value.blocks,
               value.free,
               value.available,
               value.files,
               value.files_free,
               static_cast<uint64_t>(value.name_max)};
    return 0;
}
int32_t _yugo_sys_directory_position(int64_t iterator, uint64_t* cookie) {
    if (iterator <= 0) {
        return 9;
    }
    *cookie = reinterpret_cast<DirectoryCursor*>(iterator)->cookie;
    return 0;
}
int32_t _yugo_sys_directory_seek(int64_t iterator, uint64_t cookie) {
    if (iterator <= 0) {
        return 9;
    }
    auto state = reinterpret_cast<DirectoryCursor*>(iterator);
    auto result = _yugo_sys_seek(state->descriptor, static_cast<int64_t>(cookie), 0);
    if (result < 0) {
        return static_cast<int32_t>(-result);
    }
    state->cookie = cookie;
    state->position = 0;
    state->count = 0;
    state->ended = false;
    return 0;
}
int64_t _yugo_sys_directory_open(int64_t directory, const char* path) {
    if (!valid_directory(directory)) {
        return -9;
    }
    long result;
    do {
        result = call(OpenAt, directory_fd(directory), address(path), 02000000 | directory_flag);
    } while (result == -4);
    return result;
}
int64_t _yugo_sys_directory_entries(int64_t directory) {
    auto descriptor = _yugo_sys_directory_open(directory, ".");
    if (descriptor < 0) {
        return descriptor;
    }
    auto state = static_cast<DirectoryCursor*>(
        yugo::rt::allocate(sizeof(DirectoryCursor), alignof(DirectoryCursor)));
    if (!state) {
        call(Close, descriptor);
        return -12;
    }
    state->descriptor = descriptor;
    state->position = 0;
    state->count = 0;
    state->cookie = 0;
    state->ended = false;
    return reinterpret_cast<int64_t>(state);
}
int32_t _yugo_sys_directory_next(int64_t iterator, YugoDirectoryEntry* output) {
    if (iterator <= 0) {
        return -9;
    }
    auto state = reinterpret_cast<DirectoryCursor*>(iterator);
    for (;;) {
        if (state->ended) {
            return 0;
        }
        if (state->position == state->count) {
            long result;
            do {
                result =
                    call(GetDents, state->descriptor, address(state->bytes), sizeof state->bytes);
            } while (result == -4);
            if (result < 0) {
                return static_cast<int32_t>(result);
            }
            state->count = result;
            state->position = 0;
            if (!result) {
                state->ended = true;
                return 0;
            }
        }
        auto remaining = state->count - state->position;
        if (remaining < 20) {
            state->ended = true;
            return -5;
        }
        auto bytes = state->bytes + state->position;
        auto length = static_cast<int64_t>(bytes[16] | (uint32_t(bytes[17]) << 8));
        if (length < 20 || length > remaining) {
            state->ended = true;
            return -5;
        }
        state->position += length;
        __builtin_memcpy(&state->cookie, bytes + 8, sizeof state->cookie);
        int32_t count = 0;
        while (19 + count < length && bytes[19 + count] != 0) {
            ++count;
        }
        if (19 + count == length) {
            state->ended = true;
            return -5;
        }
        if (count >= 256) {
            return -36;
        }
        if ((count == 1 && bytes[19] == '.') ||
            (count == 2 && bytes[19] == '.' && bytes[20] == '.')) {
            continue;
        }
        *output = {};
        for (int32_t i = 0; i < count; ++i) {
            output->name[i] = bytes[19 + i];
        }
        output->count = count;
        // Linux d_type stores the file type bits shifted down by 12 (IFTODT).
        output->kind = file_kind(static_cast<unsigned>(bytes[18]) << 12);
        return 1;
    }
}
int32_t _yugo_sys_directory_close(int64_t iterator) {
    if (iterator <= 0) {
        return 9;
    }
    auto state = reinterpret_cast<DirectoryCursor*>(iterator);
    auto result = call(Close, state->descriptor);
    yugo::rt::deallocate(state);
    return static_cast<int32_t>(-result);
}
int32_t _yugo_sys_path_info(int64_t directory, const char* path, int32_t follow,
                            YugoPathInfo* output) {
    if (!valid_directory(directory)) {
        return 9;
    }
    if (follow != 0 && follow != 1) {
        return 22;
    }
    StatInfo info{};
    auto result =
        call(StatAt, directory_fd(directory), address(path), address(&info), follow ? 0 : 0x100);
    if (result < 0) {
        return static_cast<int32_t>(-result);
    }
    *output = {info.size,
               info.modified_seconds,
               static_cast<int32_t>(info.modified_nanoseconds),
               file_kind(info.mode),
               static_cast<int32_t>(info.mode & 0777),
               0};
    return 0;
}
int32_t _yugo_sys_entry_metadata(int64_t directory, const char* name, YugoFileMetadata* output) {
    if (!valid_directory(directory)) {
        return 9;
    }
    if (!yugo::system_detail::valid_entry_name(name)) {
        return 22;
    }
    constexpr long at_symlink_nofollow = 0x100;
    StatInfo value{};
    auto result =
        call(StatAt, directory_fd(directory), address(name), address(&value), at_symlink_nofollow);
    return result < 0 ? static_cast<int32_t>(-result) : stat_metadata(value, output);
}
int32_t _yugo_sys_mkdir(int64_t directory, const char* path, int32_t permissions) {
    if (!valid_directory(directory)) {
        return 9;
    }
    if (permissions < 0 || permissions > 0777) {
        return 22;
    }
    return static_cast<int32_t>(
        -call(MkdirAt, directory_fd(directory), address(path), permissions));
}
int32_t _yugo_sys_remove(int64_t directory, const char* path, int32_t is_directory) {
    if (!yugo::system_detail::valid_mutation_path(path)) {
        return 22;
    }
    if (!valid_directory(directory)) {
        return 9;
    }
    if (is_directory != 0 && is_directory != 1) {
        return 22;
    }
    return static_cast<int32_t>(
        -call(UnlinkAt, directory_fd(directory), address(path), is_directory ? 0x200 : 0));
}
int32_t _yugo_sys_rename(int64_t from, const char* source, int64_t to, const char* destination) {
    return rename_at(from, source, to, destination, false);
}
int32_t _yugo_sys_rename_exclusive(int64_t from, const char* source, int64_t to,
                                   const char* destination) {
    return rename_at(from, source, to, destination, true);
}
int32_t _yugo_sys_symlink(const char* target, int64_t directory, const char* name) {
    if (!valid_directory(directory)) {
        return 9;
    }
    return static_cast<int32_t>(
        -call(SymlinkAt, address(target), directory_fd(directory), address(name)));
}
int64_t _yugo_sys_readlink(int64_t directory, const char* path, void* bytes, int64_t capacity) {
    if (!valid_directory(directory)) {
        return -9;
    }
    if (capacity <= 0) {
        return -22;
    }
    return call(ReadLinkAt, directory_fd(directory), address(path), address(bytes), capacity);
}
int32_t _yugo_sys_chmod(int64_t directory, const char* path, int32_t permissions) {
    if (!valid_directory(directory)) {
        return 9;
    }
    if (permissions < 0 || permissions > 0777) {
        return 22;
    }
    return static_cast<int32_t>(
        -call(ChmodAt, directory_fd(directory), address(path), permissions));
}
int64_t _yugo_sys_cwd(void* bytes, int64_t capacity) {
    if (capacity <= 0) {
        return -22;
    }
    auto result = call(GetCwd, address(bytes), capacity);
    return result < 0 ? result : result - 1;
}
int32_t _yugo_sys_chdir(const char* path) {
    return static_cast<int32_t>(-call(Chdir, address(path)));
}
int64_t _yugo_sys_open(const char* path, int32_t mode) {
    long flags;
    switch (mode) {
    case 0:
        flags = 0;
        break;
    case 1:
        flags = 1 | 64 | 128;
        break;
    case 2:
        flags = 1 | 64 | 512;
        break;
    case 3:
        flags = 1 | 64 | 1024;
        break;
    default:
        return -22;
    }
    long result;
    do {
        result = call(OpenAt, -100, address(path), flags | file_flags, 0666);
    } while (result == -4);
    return result;
}
int64_t _yugo_sys_open_options(const char* path, int32_t access, int32_t creation, int32_t options,
                               int32_t permissions) {
    if (!yugo::system_detail::valid_open_options(access, creation, options, permissions) ||
        ((options & 8) && !yugo::system_detail::valid_nofollow_path(path))) {
        return -22;
    }
    long flags = access;
    if (creation != 0) {
        flags |= 64;
    }
    if (creation == 2) {
        flags |= 128;
    }
    if (options & 1) {
        flags |= 1024;
    }
    if (options & 2) {
        flags |= 512;
    }
    if (options & 4) {
        flags |= 04000;
    }
    if (options & 8) {
        flags |= no_follow_flag;
    }
    long result;
    do {
        result = call(OpenAt, -100, address(path), flags | file_flags, permissions);
    } while (result == -4);
    return result;
}
int64_t _yugo_sys_read_at(int64_t fd, void* bytes, int64_t count, int64_t offset) {
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    if (count < 0 || offset < 0) {
        return -22;
    }
    long result;
    do {
        result = call(ReadAt, fd, address(bytes), count, offset, offset >> 32);
    } while (result == -4);
    return result;
}
int64_t _yugo_sys_write_at(int64_t fd, const void* bytes, int64_t count, int64_t offset) {
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    if (count < 0 || offset < 0) {
        return -22;
    }
    auto flags = call(FileControl, fd, 3);
    if (flags < 0) {
        return flags;
    }
    if (flags & 1024) {
        return -22;
    }
    long result;
    do {
        result = call(WriteAt, fd, address(bytes), count, offset, offset >> 32);
    } while (result == -4);
    return result;
}
int32_t _yugo_sys_resize(int64_t fd, int64_t size) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    if (size < 0) {
        return 22;
    }
    long result;
    do {
        result = call(Resize, fd, size, size >> 32);
    } while (result == -4);
    return static_cast<int32_t>(-result);
}
int64_t _yugo_sys_close(int64_t fd) {
    return fd < 0 || fd > INT32_MAX ? -9 : call(Close, fd);
}
int64_t _yugo_sys_read(int64_t fd, void* output, int64_t count) {
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    if (count < 0) {
        return -22;
    }
    long result;
    do {
        result = call(Read, fd, address(output), count);
    } while (result == -4);
    return result;
}
int64_t _yugo_sys_write(int64_t fd, const void* bytes, int64_t count) {
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    if (count < 0) {
        return -22;
    }
    uint64_t mask = uint64_t(1) << 12, previous = 0, pending = 0;
    auto result = call(SignalMask, 0, address(&mask), address(&previous), 8);
    if (result < 0) {
        return result;
    }
    auto restore = [&] { call(SignalMask, 2, address(&previous), 0, 8); };
    result = call(SignalPending, address(&pending), 8);
    if (result < 0) {
        restore();
        return result;
    }
    bool existing = (pending & mask) != 0;
#if !defined(YUGO_FREESTANDING)
    FILE* stream = fd == 1 ? stdout : fd == 2 ? stderr : nullptr;
    if (stream && std::fflush(stream)) {
        result = -errno;
    } else
#endif
    {
        do {
            result = call(Write, fd, address(bytes), count);
        } while (result == -4);
    }
    if (result == -32 && !existing) {
        YugoTime timeout{0, 0};
        // Nonblocking: ignored signals and concurrent disposition changes must
        // never turn error reporting into an indefinite wait.
        while (call(SignalWait, address(&mask), 0, address(&timeout), 8) == -4) {
        }
    }
    restore();
    return result;
}
int64_t _yugo_sys_seek(int64_t fd, int64_t offset, int32_t origin) {
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    if (origin < 0 || origin > 4) {
        return -22;
    }
#if defined(__i386__)
    int64_t result = 0;
    long status = call(LongSeek, fd, offset >> 32, offset, address(&result), origin);
    return status ? status : result;
#else
    return call(Seek, fd, offset, origin);
#endif
}
int32_t _yugo_sys_file_metadata(int64_t fd, YugoFileMetadata* output) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    StatInfo value{};
    auto result = call(Stat, fd, address(&value));
    if (result < 0) {
        return static_cast<int32_t>(-result);
    }
    return stat_metadata(value, output);
}
int64_t _yugo_sys_descriptor_duplicate(int64_t fd) {
    if (fd < 0 || fd > INT32_MAX) {
        return -9;
    }
    long result;
    do {
        result = call(FileControl, fd, 1030, 3);
    } while (result == -4);
    return result;
}
int32_t _yugo_sys_file_lock(int64_t fd, int32_t operation, int32_t blocking) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    if (operation < 0 || operation > 2 || blocking < 0 || blocking > 1) {
        return 22;
    }
    auto flags = operation == 0 ? 8 : operation;
    if (!blocking) {
        flags |= 4;
    }
    return static_cast<int32_t>(-call(FileLock, fd, flags));
}
int32_t _yugo_sys_file_permissions(int64_t fd, int32_t permissions) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    if (permissions < 0 || permissions > 0777) {
        return 22;
    }
    return static_cast<int32_t>(-call(FilePermissions, fd, permissions));
}
int32_t _yugo_sys_file_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    if (an < 0 || an >= 1000000000 || mn < 0 || mn >= 1000000000) {
        return 22;
    }
    int64_t times[4]{as, an, ms, mn};
    return static_cast<int32_t>(-call(FileTimes, fd, 0, address(times), 0));
}
int32_t _yugo_sys_file_info(int64_t fd, YugoFileInfo* info) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    StatInfo value{};
    auto result = call(Stat, fd, address(&value));
    if (result < 0) {
        return static_cast<int32_t>(-result);
    }
    *info = {value.size, value.modified_seconds, static_cast<int32_t>(value.modified_nanoseconds),
             file_kind(value.mode)};
    return 0;
}
int32_t _yugo_sys_sync(int64_t fd) {
    if (fd < 0 || fd > INT32_MAX) {
        return 9;
    }
    long result;
    do {
        result = call(Sync, fd);
    } while (result == -4);
    return static_cast<int32_t>(-result);
}
int64_t _yugo_sys_page_size() {
#if !defined(YUGO_FREESTANDING)
    return static_cast<int64_t>(getauxval(6));
#else
    return static_cast<int64_t>(_yugo_rt_linux_page_size);
#endif
}
static bool valid_mapping(const void* pointer, uint64_t size, int32_t protection) {
    auto page = static_cast<uint64_t>(_yugo_sys_page_size());
    return page && size && size <= PTRDIFF_MAX && !(size % page) &&
           !(reinterpret_cast<uintptr_t>(pointer) % page) && protection >= 0 && protection <= 2;
}
static int native_protection(int32_t value) {
    return value == 2 ? 3 : value;
}
uint64_t _yugo_sys_capabilities() {
    return 3;
}
int32_t _yugo_sys_file_map(int64_t descriptor, int64_t offset, uint64_t size, int32_t protection,
                           int32_t shared, void** output) {
    if (!(_yugo_sys_capabilities() & 1)) {
        return 95;
    }
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return 9;
    }
    auto page = _yugo_sys_page_size();
    if (page <= 0 || offset < 0 || offset % page || !size || size > INT64_MAX ||
        size > static_cast<uint64_t>(INT64_MAX - offset) || protection < 0 || protection > 2 ||
        (shared != 0 && shared != 1) || !output) {
        return 22;
    }
    StatInfo info{};
    long status;
    do {
        status = call(Stat, descriptor, address(&info));
    } while (status == -4);
    if (status < 0) {
        return static_cast<int32_t>(-status);
    }
    if ((info.mode & 0170000) != 0100000 || info.size < offset ||
        size > static_cast<uint64_t>(info.size - offset)) {
        return 22;
    }
    // i386 mmap2 takes a 32-bit page index. Reject offsets that would wrap.
    if (sizeof(long) == 4 && offset / 4096 > UINT32_MAX) {
        return 75; // EOVERFLOW
    }
    auto result = call(Map, 0, size, native_protection(protection), shared ? 1 : 2, descriptor,
                       offset / (sizeof(long) == 4 ? 4096 : 1));
    if (error(result)) {
        return static_cast<int32_t>(-result);
    }
    *output = reinterpret_cast<void*>(result);
    return 0;
}
int32_t _yugo_sys_mapping_flush(void* pointer, uint64_t size) {
    if (!(_yugo_sys_capabilities() & 1)) {
        return 95;
    }
    if (!pointer || !valid_mapping(pointer, size, 0)) {
        return 22;
    }
    long result;
    do {
        result = call(MapSync, address(pointer), size, 4);
    } while (result == -4);
    return static_cast<int32_t>(-result);
}
int32_t _yugo_sys_map(uint64_t size, int32_t protection, void** output) {
    if (!valid_mapping(nullptr, size, protection)) {
        return 22;
    }
    auto result = call(Map, 0, static_cast<long>(size), native_protection(protection), 0x22, -1, 0);
    if (error(result)) {
        return static_cast<int32_t>(-result);
    }
    *output = reinterpret_cast<void*>(result);
    return 0;
}
int32_t _yugo_sys_map_advise(void* pointer, uint64_t size, int32_t advice) {
    if (!pointer || !valid_mapping(pointer, size, 0)) {
        return 22;
    }
    switch (advice) {
    case 0: // MADV_NORMAL
    case 1: // MADV_RANDOM
    case 2: // MADV_SEQUENTIAL
    case 3: // MADV_WILLNEED
    case 4: // MADV_DONTNEED
        return static_cast<int32_t>(-call(MapAdvise, address(pointer), size, advice));
    case 8:    // MADV_FREE
    case 14:   // MADV_HUGEPAGE
    case 22:   // MADV_POPULATE_READ
    case 23: { // MADV_POPULATE_WRITE
        auto result = call(MapAdvise, address(pointer), size, advice);
        // Linux accepts a zero-length probe for supported advice. Preserve EINVAL
        // for unsuitable mappings and report ENOTSUP for an unknown kernel hint.
        if (result == -22 && call(MapAdvise, 0, 0, advice) == -22) {
            return 95;
        }
        return static_cast<int32_t>(-result);
    }
    default:
        return 22;
    }
}
int32_t _yugo_sys_remap(void* pointer, uint64_t old_size, uint64_t new_size, int32_t may_move,
                        void** output) {
    if (!pointer || !output || (may_move != 0 && may_move != 1) ||
        !valid_mapping(pointer, old_size, 0) || !valid_mapping(nullptr, new_size, 0)) {
        return 22;
    }
    auto result = call(Remap, address(pointer), old_size, new_size, may_move);
    if (error(result)) {
        return static_cast<int32_t>(-result);
    }
    *output = reinterpret_cast<void*>(result);
    return 0;
}
int32_t _yugo_sys_protect(void* pointer, uint64_t size, int32_t protection) {
    if (!valid_mapping(pointer, size, protection)) {
        return 22;
    }
    return static_cast<int32_t>(
        -call(Protect, address(pointer), size, native_protection(protection)));
}
int32_t _yugo_sys_unmap(void* pointer, uint64_t size) {
    if (!valid_mapping(pointer, size, 0)) {
        return 22;
    }
    return static_cast<int32_t>(-call(Unmap, address(pointer), size));
}
int32_t _yugo_sys_map_reset(void* pointer, uint64_t size, int32_t protection) {
    if (!pointer || !valid_mapping(pointer, size, protection)) {
        return 22;
    }
    auto result = call(Map, address(pointer), static_cast<long>(size),
                       native_protection(protection), 0x32, -1, 0);
    return error(result) ? static_cast<int32_t>(-result) : 0;
}
int32_t _yugo_sys_time(int32_t clock, YugoTime* result) {
    if (clock < 0 || clock > 1) {
        return 22;
    }
    return static_cast<int32_t>(-call(Clock, clock == 0 ? 1 : 0, address(result)));
}
int32_t _yugo_sys_sleep(int64_t seconds, int64_t nanoseconds) {
    if (seconds < 0 || nanoseconds < 0 || nanoseconds >= 1000000000) {
        return 22;
    }
    YugoTime value{seconds, nanoseconds}, remaining{};
    for (;;) {
        auto result = sizeof(long) == 4 ? call(Sleep, 1, 0, address(&value), address(&remaining))
                                        : call(Sleep, address(&value), address(&remaining));
        if (result != -4) {
            return static_cast<int32_t>(-result);
        }
        value = remaining;
    }
}
int32_t _yugo_sys_random(void* output, uint64_t size) {
    if (size > PTRDIFF_MAX) {
        return 22;
    }
    auto bytes = static_cast<unsigned char*>(output);
    while (size) {
        auto result = call(Random, address(bytes), static_cast<long>(size), 0);
        if (result == -4) {
            continue;
        }
        if (result < 0) {
            return static_cast<int32_t>(-result);
        }
        if (!result) {
            return 5;
        }
        bytes += result;
        size -= static_cast<uint64_t>(result);
    }
    return 0;
}
int64_t _yugo_sys_pid() {
    return call(GetPid);
}
void _yugo_sys_exit(int32_t code) {
    yugo::rt::trace_finish("exit", code, nullptr, 0);
    call(ExitGroup, code);
    __builtin_trap();
}
int32_t _yugo_sys_error_kind(int32_t code) {
    switch (code) {
    case 1:
    case 13:
        return 1;
    case 3: // ESRCH
    case 2:
        return 2;
    case 17:
        return 3;
    case 22:
        return 4;
    case 9:
        return 5;
    case 4:
        return 6;
    case 11:
        return 7;
    case 12:
        return 8;
    case 38:
    case 95:
        return 9;
    case 32:
        return 10;
    case 75:
        return 11;
    case 110:
        return 13;
    case 125:
        return 14;
    case 111:
        return 15;
    case 104:
        return 16;
    case 107:
        return 17;
    case 98:
        return 18;
    case 101:
        return 19;
    case 24:
        return 20;
    case 23:
        return 20;
    case 28:
        return 20;
    case 20:
        return 21;
    case 21:
        return 22;
    case 39:
        return 23;
    case 40:
        return 24;
    default:
        return 0;
    }
}
// Private futexes in both modes; hosted libc does not own these words.
}
#if defined(__i386__)
// Restorer is in linux_x86.S.
#elif defined(__x86_64__)
__asm__(".text\n"
        ".p2align 4\n"
        ".global _yugo_linux_sigreturn\n"
        ".type _yugo_linux_sigreturn,@function\n"
        "_yugo_linux_sigreturn:\n"
        "    mov $15, %rax\n"
        "    syscall\n"
        ".size _yugo_linux_sigreturn, .-_yugo_linux_sigreturn\n");
#else
__asm__(".text\n"
        ".p2align 2\n"
        ".global _yugo_linux_sigreturn\n"
        ".type _yugo_linux_sigreturn,%function\n"
        "_yugo_linux_sigreturn:\n"
        "    mov x8, #139\n"
        "    svc #0\n"
        ".size _yugo_linux_sigreturn, .-_yugo_linux_sigreturn\n");
#endif
extern "C" void _yugo_linux_sigreturn();
namespace yugo::rt {
void force_wait_fallback(bool) {}
namespace {
constexpr uint64_t alternate_size = 64 * 1024;
struct KernelAction {
    void (*handler)(int, void*, void*);
    unsigned long flags;
    void (*restorer)();
    uint64_t mask;
};
struct KernelStack {
    void* pointer;
    int32_t flags;
    uintptr_t size;
};
#if defined(__i386__)
struct ProgramHeader {
    uint32_t type, offset, address, physical, file_size, memory_size, flags, alignment;
};
#else
struct ProgramHeader {
    uint32_t type, flags;
    uint64_t offset, address, physical, file_size, memory_size, alignment;
};
static_assert(sizeof(ProgramHeader) == 56);
#endif
char executable_path[1024];
const char* signal_name(int signal) {
    switch (signal) {
    case 11:
        return "SIGSEGV";
    case 7:
        return "SIGBUS";
    case 4:
        return "SIGILL";
    case 8:
        return "SIGFPE";
    case 5:
        return "SIGTRAP";
    }
    return "signal";
}
// Kernel and glibc ucontext layouts agree on arm64: the machine context begins at
// byte 176 with the fault address, x0-x30, sp and pc.
void fatal(int signal, void* info, void* context) {
    auto fault = *reinterpret_cast<const uintptr_t*>(static_cast<char*>(info) +
                                                     (sizeof(void*) == 4 ? 12 : 16));
#if defined(__i386__)
    auto machine = reinterpret_cast<const uint32_t*>(static_cast<char*>(context) + 20);
    crash_fatal(signal_name(signal), signal, signal == 11 || signal == 7, fault, machine[14],
                machine[6], machine[7]);
#elif defined(__x86_64__)
    // uc_mcontext follows flags, link and stack_t. Its gregs follow Linux sigcontext.
    auto machine = reinterpret_cast<const uint64_t*>(static_cast<char*>(context) + 40);
    crash_fatal(signal_name(signal), signal, signal == 11 || signal == 7, fault, machine[16],
                machine[10], machine[15]);
#else
    auto machine = reinterpret_cast<const uint64_t*>(static_cast<char*>(context) + 176);
    crash_fatal(signal_name(signal), signal, signal == 11 || signal == 7, fault, machine[33],
                machine[30], machine[32]);
#endif
}
} // namespace
void platform_image(Image& image) {
    auto length = call(ReadLinkAt, -100, address("/proc/self/exe"), address(executable_path),
                       sizeof(executable_path) - 1);
    if (length > 0) {
        executable_path[length] = 0;
        image.path = executable_path;
    }
#if !defined(YUGO_FREESTANDING)
    if (!_yugo_rt_linux_phdr) {
        _yugo_rt_linux_phdr = getauxval(AT_PHDR);
        _yugo_rt_linux_phnum = getauxval(AT_PHNUM);
    }
#endif
    auto headers = reinterpret_cast<const ProgramHeader*>(_yugo_rt_linux_phdr);
    if (!headers) {
        return;
    }
    for (uint64_t i = 0; i < _yugo_rt_linux_phnum; ++i) {
        if (headers[i].type == 6) { // PT_PHDR: the load bias of a PIE
            image.slide = _yugo_rt_linux_phdr - headers[i].address;
        }
    }
    for (uint64_t i = 0; i < _yugo_rt_linux_phnum; ++i) {
        if (headers[i].type != 4) { // PT_NOTE
            continue;
        }
        auto note = reinterpret_cast<const unsigned char*>(image.slide + headers[i].address);
        auto end = note + headers[i].memory_size;
        while (note + 12 <= end) {
            uint32_t name_size, value_size, type;
            copy(&name_size, note, 4);
            copy(&value_size, note + 4, 4);
            copy(&type, note + 8, 4);
            auto value = note + 12 + ((name_size + 3) & ~3u);
            if (type == 3 && name_size == 4 && value_size <= sizeof image.uuid &&
                value + value_size <= end) { // NT_GNU_BUILD_ID
                copy(image.uuid, value, value_size);
                image.uuid_size = value_size;
                return;
            }
            note = value + ((value_size + 3) & ~3u);
        }
    }
}
void platform_install_fatal_handlers() {
    KernelAction action{fatal, 0x4 | 0x08000000 | 0x80000000u | 0x04000000, _yugo_linux_sigreturn,
                        0};
    constexpr int signals[] = {11, 7, 4, 8, 5};
    for (int signal : signals) {
        call(SignalAction, signal, address(&action), 0, 8);
    }
}
void* platform_alternate_stack() {
    // An alternate stack installed by a sanitizer or embedder stays in place.
    KernelStack current{nullptr, 0, 0};
    if (!call(SignalStack, 0, address(&current)) && !(current.flags & 2)) {
        return nullptr;
    }
    void* memory = nullptr;
    if (_yugo_sys_map(alternate_size, 2, &memory)) {
        return nullptr;
    }
    KernelStack stack{memory, 0, alternate_size};
    if (call(SignalStack, address(&stack), 0)) {
        _yugo_sys_unmap(memory, alternate_size);
        return nullptr;
    }
    return memory;
}
void platform_release_alternate_stack(void* token) {
    if (!token) {
        return;
    }
    KernelStack disabled{nullptr, 2, 0};
    call(SignalStack, address(&disabled), 0);
    _yugo_sys_unmap(token, alternate_size);
}
uint64_t platform_thread_id() {
    return static_cast<uint64_t>(call(GetTid));
}
} // namespace yugo::rt
extern "C" {
int32_t _yugo_rt_wait(const uint32_t* word, uint32_t expected, int64_t timeout) {
    YUGO_COUNT(waits, 1);
    YugoTime relative{};
    YugoTime* limit = nullptr;
    if (timeout >= 0) {
        relative = {timeout / 1000000000, timeout % 1000000000};
        limit = &relative;
    }
    auto result = call(Futex, address(word), 128, expected, address(limit));
    if (result == -110) {
        return 1;
    }
    if (result < 0 && result != -4 && result != -11) {
        yugo::rt::fail("futex wait failed");
    }
    return 0;
}
void _yugo_rt_wake(const uint32_t* word, uint8_t all) {
    call(Futex, address(word), 129, all ? INT32_MAX : 1);
}
void _yugo_rt_thread_yield() {
    call(SchedYield);
}
int64_t _yugo_rt_monotonic_nanoseconds() {
    YugoTime now{};
    call(Clock, 1, address(&now));
    return now.seconds * 1000000000 + now.nanoseconds;
}
uint64_t _yugo_rt_cpu_features() {
#if defined(__x86_64__) || defined(__i386__)
    return yugo::rt::detect_x86_features();
#else
#if !defined(YUGO_FREESTANDING)
    uint64_t hwcap = getauxval(AT_HWCAP), hwcap2 = getauxval(AT_HWCAP2);
#else
    uint64_t hwcap = _yugo_rt_linux_hwcap, hwcap2 = _yugo_rt_linux_hwcap2;
#endif
    uint64_t features = 0;
    unsigned row = 0;
#define YUGO_CPU_FEATURE(id, architecture, name, llvm, implies, sysctl, sysctl2, mask, mask2,      \
                         simd)                                                                     \
    if ((hwcap & (mask)) == (mask) && (hwcap2 & (mask2)) == (mask2) && ((mask) | (mask2))) {       \
        features |= uint64_t(1) << row;                                                            \
    }                                                                                              \
    ++row;
#include "yugo/cpu_features.def"
#undef YUGO_CPU_FEATURE
    return features;
#endif
}
int64_t _yugo_rt_available_parallelism() {
    uint64_t mask[16] = {};
    auto bytes = call(SchedGetAffinity, 0, sizeof(mask), address(mask));
    int64_t count = 0;
    for (long i = 0; bytes > 0 && i < bytes / 8; ++i) {
        count += __builtin_popcountll(mask[i]);
    }
    return count ? count : 1;
}
#if defined(__i386__)
#if defined(__SSE2__)
void _yugo_rt_abi_6_linux_x86_freestanding_sse2() {}
#else
void _yugo_rt_abi_6_linux_x86_freestanding_x87() {}
#endif
long _yugo_linux_clock_gettime64(int32_t clock, void* value) {
    return call(Clock, clock, address(value));
}
#elif defined(__x86_64__)
#if defined(YUGO_FREESTANDING)
void _yugo_rt_abi_6_linux_x86_64_freestanding() {}
#else
void _yugo_rt_abi_6_linux_x86_64_hosted() {}
#endif
#elif defined(YUGO_FREESTANDING)
void _yugo_rt_abi_6_linux_arm64_freestanding() {}
#else
void _yugo_rt_abi_6_linux_arm64_hosted() {}
#endif
}
