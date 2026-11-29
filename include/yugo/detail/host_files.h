#ifndef YUGO_DETAIL_HOST_FILES_H
#define YUGO_DETAIL_HOST_FILES_H
// Hosted OS mechanisms shared by the native runtime and interpreter host.
// The libc-free Linux runtime supplies the same boundary using raw syscalls.
#include "yugo/system.h"
#include "yugo/system_options.h"
#include <cerrno>
#include <cstdio>
#include <cstring>
#include <dirent.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#if defined(__linux__)
#include <linux/fs.h>
#include <sys/syscall.h>
#endif
#include <unistd.h>

namespace yugo::host_files {
inline YugoFileKind file_kind(mode_t mode) {
    switch (mode & S_IFMT) {
    case S_IFREG:
        return YUGO_FILE_REGULAR;
    case S_IFDIR:
        return YUGO_FILE_DIRECTORY;
    case S_IFLNK:
        return YUGO_FILE_SYMLINK;
    case S_IFSOCK:
        return YUGO_FILE_SOCKET;
    default:
        return YUGO_FILE_OTHER;
    }
}
inline int32_t stat_metadata(const struct stat& value, YugoFileMetadata* output) {
#ifdef __APPLE__
    auto accessed = value.st_atimespec, modified = value.st_mtimespec, changed = value.st_ctimespec;
#else
    auto accessed = value.st_atim, modified = value.st_mtim, changed = value.st_ctim;
#endif
    if (value.st_blocks < 0 || value.st_blocks > INT64_MAX / 512) {
        return EOVERFLOW;
    }
    *output = {static_cast<uint64_t>(value.st_dev),
               static_cast<uint64_t>(value.st_ino),
               value.st_size,
               value.st_blocks * 512,
               static_cast<uint64_t>(value.st_nlink),
               accessed.tv_sec,
               accessed.tv_nsec,
               modified.tv_sec,
               modified.tv_nsec,
               changed.tv_sec,
               changed.tv_nsec,
               value.st_mode & 0777,
               file_kind(value.st_mode)};
    return 0;
}
inline int32_t file_metadata(int64_t descriptor, YugoFileMetadata* output) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    struct stat value{};
    return fstat(static_cast<int>(descriptor), &value) ? errno : stat_metadata(value, output);
}
inline int64_t descriptor_duplicate(int64_t descriptor) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return -EBADF;
    }
    int result;
    do {
        result = fcntl(static_cast<int>(descriptor), F_DUPFD_CLOEXEC, 3);
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
inline int32_t file_lock(int64_t descriptor, int32_t operation, int32_t blocking) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    if (operation < 0 || operation > 2 || blocking < 0 || blocking > 1) {
        return EINVAL;
    }
    int flags = operation == 0 ? LOCK_UN : operation == 1 ? LOCK_SH : LOCK_EX;
    if (!blocking) {
        flags |= LOCK_NB;
    }
    // Surface interruption so applications can cancel a blocking request.
    return flock(static_cast<int>(descriptor), flags) ? errno : 0;
}
inline int32_t file_permissions(int64_t descriptor, int32_t permissions) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    if (permissions < 0 || permissions > 0777) {
        return EINVAL;
    }
    return fchmod(static_cast<int>(descriptor), static_cast<mode_t>(permissions)) ? errno : 0;
}
inline int32_t file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    if (an < 0 || an >= 1000000000 || mn < 0 || mn >= 1000000000) {
        return EINVAL;
    }
    timespec times[2]{{as, an}, {ms, mn}};
    return futimens(static_cast<int>(descriptor), times) ? errno : 0;
}
inline int64_t seek(int64_t descriptor, int64_t offset, int32_t origin) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return -EBADF;
    }
    if (origin < 0 || origin > 4) {
        return -EINVAL;
    }
    const int origins[]{SEEK_SET, SEEK_CUR, SEEK_END, SEEK_DATA, SEEK_HOLE};
    auto result = lseek(static_cast<int>(descriptor), offset, origins[origin]);
    return result < 0 ? -errno : result;
}
template <class Operation>
inline int64_t guarded_write(int64_t descriptor, bool flush_standard_streams, Operation operation) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return -EBADF;
    }
    sigset_t blocked, previous, pending;
    sigemptyset(&blocked);
    sigaddset(&blocked, SIGPIPE);
    auto error = pthread_sigmask(SIG_BLOCK, &blocked, &previous);
    if (error) {
        return -error;
    }
    if (sigpending(&pending)) {
        error = errno;
        pthread_sigmask(SIG_SETMASK, &previous, nullptr);
        return -error;
    }
    bool already_pending = sigismember(&pending, SIGPIPE) == 1;
    FILE* stream = flush_standard_streams ? (descriptor == 1   ? stdout
                                             : descriptor == 2 ? stderr
                                                               : nullptr)
                                          : nullptr;
    ssize_t result = -1;
    if (!stream || std::fflush(stream) == 0) {
        result = operation();
    }
    error = errno;
    // Consume only the signal generated by this write. Preserve an already
    // pending signal and the calling thread's mask/disposition.
    if (result < 0 && error == EPIPE && !already_pending) {
#if defined(__APPLE__)
        if (!sigpending(&pending) && sigismember(&pending, SIGPIPE) == 1) {
            int signal;
            sigwait(&blocked, &signal);
        }
#else
        timespec timeout{};
        while (sigtimedwait(&blocked, nullptr, &timeout) < 0 && errno == EINTR) {
        }
#endif
    }
    pthread_sigmask(SIG_SETMASK, &previous, nullptr);
    return result < 0 ? -error : result;
}
inline int64_t write(int64_t descriptor, const void* source, int64_t count,
                     bool flush_standard_streams = false) {
    if (count < 0) {
        return -EINVAL;
    }
    return guarded_write(descriptor, flush_standard_streams, [&] {
        ssize_t result;
        do {
            result = ::write(static_cast<int>(descriptor), source, static_cast<size_t>(count));
        } while (result < 0 && errno == EINTR);
        return result;
    });
}
inline bool valid_directory(int64_t directory) {
    return directory >= -1 && directory <= INT32_MAX;
}
inline int directory_fd(int64_t directory) {
    return directory == -1 ? AT_FDCWD : static_cast<int>(directory);
}
inline int64_t entry_open(int64_t directory, const char* name, bool directory_only = false) {
    if (!valid_directory(directory)) {
        return -EBADF;
    }
    if (!system_detail::valid_entry_name(name)) {
        return -EINVAL;
    }
#ifdef __APPLE__
    // O_SYMLINK opens the link itself; adding O_NOFOLLOW would reject it on Darwin.
    int flags = directory_only ? O_RDONLY | O_DIRECTORY | O_NOFOLLOW : O_EVTONLY | O_SYMLINK;
#else
    int flags = (directory_only ? O_RDONLY | O_DIRECTORY : O_PATH) | O_NOFOLLOW;
#endif
    int result;
    do {
        result = openat(directory_fd(directory), name, flags | O_CLOEXEC);
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
inline int32_t entry_permissions(int64_t descriptor, int32_t permissions) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    if (permissions < 0 || permissions > 0777) {
        return EINVAL;
    }
#ifdef __APPLE__
    return file_permissions(descriptor, permissions);
#else
    // fchmodat2 (Linux 6.5) supports pinned O_PATH handles. Never fall back to
    // a pathname whose identity may have changed since the entry was pinned.
    auto result = syscall(452, static_cast<int>(descriptor), "", permissions,
                          AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW);
    return result < 0 ? (errno == ENOSYS ? ENOTSUP : errno) : 0;
#endif
}
inline int32_t entry_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    if (an < 0 || an >= 1000000000 || mn < 0 || mn >= 1000000000) {
        return EINVAL;
    }
#ifdef __APPLE__
    return file_times(descriptor, as, an, ms, mn);
#else
    timespec times[2]{{as, an}, {ms, mn}};
    return utimensat(static_cast<int>(descriptor), "", times, AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW)
               ? errno
               : 0;
#endif
}
inline int32_t filesystem_info(int64_t descriptor, YugoFilesystemInfo* output) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    struct statvfs value{};
    if (fstatvfs(static_cast<int>(descriptor), &value)) {
        return errno;
    }
    *output = {value.f_frsize ? value.f_frsize : value.f_bsize,
               value.f_blocks,
               value.f_bfree,
               value.f_bavail,
               value.f_files,
               value.f_ffree,
               value.f_namemax};
    return 0;
}
inline int64_t open_at(int64_t directory, const char* path, int32_t access, int32_t creation,
                       int32_t options, int32_t permissions) {
    if (!valid_directory(directory)) {
        return -EBADF;
    }
    if (!system_detail::valid_open_options(access, creation, options, permissions) ||
        ((options & 8) && !system_detail::valid_nofollow_path(path))) {
        return -EINVAL;
    }
    int flags = access == 0 ? O_RDONLY : access == 1 ? O_WRONLY : O_RDWR;
    if (creation != 0) {
        flags |= O_CREAT;
    }
    if (creation == 2) {
        flags |= O_EXCL;
    }
    if (options & 1) {
        flags |= O_APPEND;
    }
    if (options & 2) {
        flags |= O_TRUNC;
    }
    if (options & 4) {
        flags |= O_NONBLOCK;
    }
    if (options & 8) {
        flags |= O_NOFOLLOW;
    }
    int result;
    do {
        result = openat(directory_fd(directory), path, flags | O_CLOEXEC,
                        static_cast<mode_t>(permissions));
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
inline int64_t directory_open(int64_t directory, const char* path) {
    if (!valid_directory(directory)) {
        return -EBADF;
    }
    int result;
    do {
        result = openat(directory_fd(directory), path, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
inline int64_t directory_entries(int64_t directory) {
    auto descriptor = directory_open(directory, ".");
    if (descriptor < 0) {
        return descriptor;
    }
    auto stream = fdopendir(static_cast<int>(descriptor));
    if (!stream) {
        auto error = errno;
        close(static_cast<int>(descriptor));
        return -error;
    }
    return reinterpret_cast<int64_t>(stream);
}
inline int32_t directory_next(int64_t iterator, YugoDirectoryEntry* output) {
    if (iterator <= 0) {
        return -EBADF;
    }
    auto stream = reinterpret_cast<DIR*>(iterator);
    for (;;) {
        errno = 0;
        auto entry = readdir(stream);
        if (!entry) {
            return errno ? -errno : 0;
        }
        if (!std::strcmp(entry->d_name, ".") || !std::strcmp(entry->d_name, "..")) {
            continue;
        }
        auto count = std::strlen(entry->d_name);
        if (count >= sizeof output->name) {
            return -ENAMETOOLONG;
        }
        *output = {};
        std::memcpy(output->name, entry->d_name, count);
        output->count = static_cast<int32_t>(count);
        output->kind = file_kind(DTTOIF(entry->d_type));
        return 1;
    }
}
inline int32_t directory_close(int64_t iterator) {
    if (iterator <= 0) {
        return EBADF;
    }
    return closedir(reinterpret_cast<DIR*>(iterator)) ? errno : 0;
}
inline int32_t directory_position(int64_t iterator, uint64_t* cookie) {
    if (iterator <= 0) {
        return EBADF;
    }
    errno = 0;
    auto position = telldir(reinterpret_cast<DIR*>(iterator));
    if (position < 0 && errno) {
        return errno;
    }
    *cookie = static_cast<uint64_t>(position);
    return 0;
}
inline int32_t directory_seek(int64_t iterator, uint64_t cookie) {
    if (iterator <= 0) {
        return EBADF;
    }
    seekdir(reinterpret_cast<DIR*>(iterator), static_cast<long>(cookie));
    return 0;
}
inline int32_t path_info(int64_t directory, const char* path, int32_t follow,
                         YugoPathInfo* output) {
    if (!valid_directory(directory)) {
        return EBADF;
    }
    if (follow != 0 && follow != 1) {
        return EINVAL;
    }
    struct stat info{};
    if (fstatat(directory_fd(directory), path, &info, follow ? 0 : AT_SYMLINK_NOFOLLOW)) {
        return errno;
    }
#ifdef __APPLE__
    auto modified = info.st_mtimespec;
#else
    auto modified = info.st_mtim;
#endif
    *output = {info.st_size,
               modified.tv_sec,
               static_cast<int32_t>(modified.tv_nsec),
               file_kind(info.st_mode),
               static_cast<int32_t>(info.st_mode & 0777),
               0};
    return 0;
}
inline int32_t entry_metadata(int64_t directory, const char* name, YugoFileMetadata* output) {
    if (!valid_directory(directory)) {
        return EBADF;
    }
    if (!system_detail::valid_entry_name(name)) {
        return EINVAL;
    }
    struct stat value{};
    if (fstatat(directory_fd(directory), name, &value, AT_SYMLINK_NOFOLLOW)) {
        return errno;
    }
    return stat_metadata(value, output);
}
inline int32_t mkdir(int64_t directory, const char* path, int32_t permissions) {
    if (!valid_directory(directory)) {
        return EBADF;
    }
    if (permissions < 0 || permissions > 0777) {
        return EINVAL;
    }
    return mkdirat(directory_fd(directory), path, static_cast<mode_t>(permissions)) ? errno : 0;
}
inline int32_t remove(int64_t directory, const char* path, int32_t is_directory) {
    if (!system_detail::valid_mutation_path(path)) {
        return EINVAL;
    }
    if (!valid_directory(directory)) {
        return EBADF;
    }
    if (is_directory != 0 && is_directory != 1) {
        return EINVAL;
    }
    return unlinkat(directory_fd(directory), path, is_directory ? AT_REMOVEDIR : 0) ? errno : 0;
}
inline int32_t rename(int64_t from, const char* source, int64_t to, const char* destination,
                      bool no_replace = false) {
    if (!system_detail::valid_mutation_path(source) ||
        !system_detail::valid_mutation_path(destination)) {
        return EINVAL;
    }
    if (!valid_directory(from) || !valid_directory(to)) {
        return EBADF;
    }
    auto first = directory_fd(from), second = directory_fd(to);
    if (!no_replace) {
        return renameat(first, source, second, destination) ? errno : 0;
    }
#ifdef __APPLE__
    return renameatx_np(first, source, second, destination, RENAME_EXCL) ? errno : 0;
#elif defined(SYS_renameat2)
    if (syscall(SYS_renameat2, first, source, second, destination, RENAME_NOREPLACE) == 0) {
        return 0;
    }
    return errno == ENOSYS ? ENOTSUP : errno;
#else
    return ENOTSUP;
#endif
}
inline int32_t symlink(const char* target, int64_t directory, const char* name) {
    if (!valid_directory(directory)) {
        return EBADF;
    }
    return symlinkat(target, directory_fd(directory), name) ? errno : 0;
}
inline int64_t readlink(int64_t directory, const char* path, void* bytes, int64_t capacity) {
    if (!valid_directory(directory)) {
        return -EBADF;
    }
    if (capacity <= 0) {
        return -EINVAL;
    }
    auto result = readlinkat(directory_fd(directory), path, static_cast<char*>(bytes),
                             static_cast<size_t>(capacity));
    return result < 0 ? -errno : result;
}
inline int32_t chmod(int64_t directory, const char* path, int32_t permissions) {
    if (!valid_directory(directory)) {
        return EBADF;
    }
    if (permissions < 0 || permissions > 0777) {
        return EINVAL;
    }
    // Permissions follow links, as open does; callers can instead chmod an owned file later.
    return fchmodat(directory_fd(directory), path, static_cast<mode_t>(permissions), 0) ? errno : 0;
}
inline int64_t cwd(void* bytes, int64_t capacity) {
    if (capacity <= 0) {
        return -EINVAL;
    }
    auto result = getcwd(static_cast<char*>(bytes), static_cast<size_t>(capacity));
    return result ? static_cast<int64_t>(std::strlen(result)) : -errno;
}
inline int32_t chdir(const char* path) {
    return ::chdir(path) ? errno : 0;
}
}
#endif
