#include "../platform.h"
#include "windows_abi.h"
#include "windows_socket.h"
#include "yugo/system_io.h"
#include "yugo/system_ipc.h"
#include "yugo/system_options.h"
#include "yugo/system_process.h"
#include "yugo/system_terminal.h"

using namespace yugo::rt::win;

namespace {
int64_t last_error() {
    return -int64_t(GetLastError());
}
constexpr int invalid_parameter = 87;
constexpr int unsupported = 50;
constexpr int invalid_handle = 6;
constexpr Word max_transfer = 0x7ffff000;
constexpr Word read = 0x80000000, write = 0x40000000, append = 4;

// A synchronous Win32 handle advances its file pointer even if ReadFile is
// given an explicit OVERLAPPED offset. Lazily reopen the same file object for
// positional operations. Sequential I/O and seek still use the original
// handle directly, including the cursor shared by DuplicateHandle.
struct File {
    Handle original;
    Word rights;
    Handle positional;
    Identity identity;
    File* next;
};
struct Bucket {
    SrwLock mutex;
    File* head;
};
Bucket files[64]{};
struct LockedFiles {
    Bucket& bucket;
    explicit LockedFiles(Handle file) : bucket(files[(uintptr_t(file) >> 2) % 64]) {
        AcquireSRWLockExclusive(&bucket.mutex);
    }
    ~LockedFiles() {
        ReleaseSRWLockExclusive(&bucket.mutex);
    }
    File** find(Handle file) {
        auto link = &bucket.head;
        while (*link && (*link)->original != file) {
            link = &(*link)->next;
        }
        return link;
    }
};
} // namespace

int64_t yugo::rt::win::register_file(Handle file, Word rights, Identity identity) {
    auto memory = yugo::rt::allocate(sizeof(File), alignof(File));
    if (!memory) {
        CloseHandle(file);
        return -8; // ERROR_NOT_ENOUGH_MEMORY
    }
    LockedFiles lock(file);
    lock.bucket.head = new (memory) File{file, rights, nullptr, identity, lock.bucket.head};
    return reinterpret_cast<int64_t>(file);
}
// Wine can report a different volume serial on a handle after a rename.
// Keep the original device and file index together for the life of the handle.
// Query timestamps, size and link count afresh on every metadata request.
int32_t yugo::rt::win::file_identity(Handle file, Identity& out) {
    {
        LockedFiles lock(file);
        auto entry = *lock.find(file);
        if (entry && entry->identity.known) {
            out = entry->identity;
            return 0;
        }
    }
    FileInfo info;
    if (!GetFileInformationByHandle(file, &info)) {
        return int32_t(GetLastError());
    }
    out = {(uint64_t(info.index_high) << 32) | info.index_low, info.volume, true};
    LockedFiles lock(file);
    if (auto entry = *lock.find(file)) {
        if (!entry->identity.known) {
            entry->identity = out;
        }
        out = entry->identity;
    }
    return 0;
}

namespace {
void forget_file(Handle file) {
    File* entry;
    {
        LockedFiles lock(file);
        auto link = lock.find(file);
        entry = *link;
        if (!entry) {
            return;
        }
        *link = entry->next;
    }
    if (entry->positional) {
        CloseHandle(entry->positional);
    }
    yugo::rt::deallocate(entry);
}
int64_t positional_io(int64_t fd, void* destination, const void* source, bool writing,
                      int64_t count, int64_t offset) {
    if (fd < 0) {
        return -invalid_handle;
    }
    if (count < 0 || offset < 0 || (count && !(writing ? source : destination))) {
        return -invalid_parameter;
    }
    auto handle = file_handle(fd);
    Handle positional;
    Word rights;
    {
        LockedFiles lock(handle);
        auto entry = *lock.find(handle);
        if (!entry) {
            return -unsupported;
        }
        if (writing && (entry->rights & append)) {
            return -invalid_parameter;
        }
        if (!(entry->rights & (writing ? write : read))) {
            return -5; // ERROR_ACCESS_DENIED
        }
        if (!count) {
            return 0;
        }
        positional = entry->positional;
        rights = entry->rights & (read | write);
    }
    if (!positional) {
        // A reopen can block on the filesystem. Avoid holding the bucket
        // lock during I/O. Concurrent first callers publish only one handle.
        auto candidate = ReOpenFile(handle, rights, 7, 0);
        if (candidate == invalid()) {
            return last_error();
        }
        {
            LockedFiles lock(handle);
            auto entry = *lock.find(handle);
            if (entry && !entry->positional) {
                entry->positional = candidate;
            }
            positional = entry ? entry->positional : nullptr;
        }
        if (candidate != positional) {
            CloseHandle(candidate);
        }
        if (!positional) {
            return -invalid_handle;
        }
    }
    // The caller holds the descriptor borrow for the entire operation.
    Overlapped position{0, 0, Word(offset), Word(uint64_t(offset) >> 32), nullptr};
    Word done = 0;
    auto bytes = count > max_transfer ? max_transfer : Word(count);
    if (writing ? WriteFile(positional, source, bytes, &done, &position)
                : ReadFile(positional, destination, bytes, &done, &position)) {
        return done;
    }
    auto error = GetLastError();
    return !writing && error == 38 ? 0 : -int64_t(error); // ERROR_HANDLE_EOF
}
} // namespace

extern "C" {
int32_t _yugo_sys_error_kind(int32_t code) {
    switch (code) {
    case 10013: // WSAEACCES
    case 5:
    case 32:
        return 1;
    case 2:
    case 3:
        return 2;
    case 80:
    case 183:
        return 3;
    case 10014: // WSAEFAULT
    case 10022: // WSAEINVAL
    case 10039: // WSAEDESTADDRREQ
    case 87:
    case 123:
    case 1113:
        return 4;
    case 10009: // WSAEBADF
    case 10038: // WSAENOTSOCK
    case 6:
        return 5;
    case 10004: // WSAEINTR
        return 6;
    case 8:
    case 14:
        return 8;
    case 10041: // WSAEPROTOTYPE
    case 10042: // WSAENOPROTOOPT
    case 10043: // WSAEPROTONOSUPPORT
    case 10044: // WSAESOCKTNOSUPPORT
    case 10045: // WSAEOPNOTSUPP
    case 10046: // WSAEPFNOSUPPORT
    case 10047: // WSAEAFNOSUPPORT
    case 1:
    case 50:
    case 120:
        return 9;
    case 10035: // WSAEWOULDBLOCK
    case 10036: // WSAEINPROGRESS
    case 10037: // WSAEALREADY
    case 231:
    case 232:
        return 7;
    case 10058: // WSAESHUTDOWN
    case 109:
    case 233:
        return 10;
    case 10040: // WSAEMSGSIZE
    case 122:
    case 206:
    case 534:
        return 11;
    case 10060: // WSAETIMEDOUT
    case 1460:
        return 13;
    case 995:
        return 14;
    case 10061: // WSAECONNREFUSED
        return 15;
    case 10052: // WSAENETRESET
    case 10053: // WSAECONNABORTED
    case 10054: // WSAECONNRESET
        return 16;
    case 10057: // WSAENOTCONN
        return 17;
    case 10048: // WSAEADDRINUSE
        return 18;
    case 10050: // WSAENETDOWN
    case 10051: // WSAENETUNREACH
    case 10064: // WSAEHOSTDOWN
    case 10065: // WSAEHOSTUNREACH
        return 19;
    case 10024: // WSAEMFILE
    case 10055: // WSAENOBUFS
    case 4:
    case 112:
        return 20;
    case 267:
        return 21;
    case 145:
        return 23;
    case 1921:
        return 24;
    default:
        return 0;
    }
}
int64_t _yugo_sys_open_options(const char* path, int32_t access, int32_t creation, int32_t flags,
                               int32_t permissions) {
    return _yugo_sys_open_at(-1, path, access, creation, flags, permissions);
}
int64_t _yugo_sys_open_at(int64_t directory, const char* path, int32_t access, int32_t creation,
                          int32_t flags, int32_t permissions) {
    if (!path || !yugo::system_detail::valid_open_options(access, creation, flags, permissions)) {
        return -invalid_parameter;
    }
    if ((flags & 4) || (flags & 3) == 3) {
        return -unsupported;
    }
    const bool no_follow = flags & 8;
    if (no_follow && !valid_leaf(path)) {
        return -invalid_parameter;
    }
    wchar_t wide[path_limit];
    if (auto error = resolve_path(directory, path, wide)) {
        return -error;
    }
    auto rights = (access != 1 ? read : 0) | (access != 0 ? (flags & 1 ? append : write) : 0);
    // CREATE_NEW, CREATE_ALWAYS/TRUNCATE_EXISTING, OPEN_ALWAYS/OPEN_EXISTING.
    bool truncate = (flags & 2) && creation != 2;
    Word disposition = creation == 2            ? 1
                       : truncate && !no_follow ? (creation ? 2 : 5)
                                                : (creation ? 4 : 3);
    auto attributes = no_follow ? open_reparse_point : 0x80;
    auto file = CreateFileW(wide, rights, 7, nullptr, disposition, attributes, nullptr);
    if (file == invalid()) {
        return last_error();
    }
    if (no_follow) {
        // Check the opened object before truncating it, without a second path lookup.
        FileInfo info;
        auto error = !GetFileInformationByHandle(file, &info) ? int32_t(GetLastError())
                     : info.attributes & reparse_attribute    ? 1921
                     : truncate ? _yugo_sys_resize(reinterpret_cast<int64_t>(file), 0)
                                : 0;
        if (error) {
            CloseHandle(file);
            return -error;
        }
    }
    return register_file(file, rights);
}
int64_t _yugo_sys_open(const char* path, int32_t mode) {
    if (mode < 0 || mode > 3) {
        return -invalid_parameter;
    }
    return _yugo_sys_open_options(path, mode != 0, mode == 1 ? 2 : mode != 0,
                                  mode == 2   ? 2
                                  : mode == 3 ? 1
                                              : 0,
                                  0666);
}
int64_t _yugo_sys_close(int64_t fd) {
    if (fd < 0) {
        return -invalid_handle;
    }
    if (socket_descriptor(fd)) {
        auto close = socket_closer.load(yugo::rt::acquire);
        return close ? close(int(fd)) : -invalid_handle;
    }
    auto file = file_handle(fd);
    forget_file(file);
    return CloseHandle(file) ? 0 : last_error();
}
int64_t _yugo_sys_read(int64_t fd, void* buffer, int64_t count) {
    if (count < 0 || (!buffer && count)) {
        return -invalid_parameter;
    }
    Word done = 0;
    if (!ReadFile(file_handle(fd), buffer, count > max_transfer ? max_transfer : Word(count), &done,
                  nullptr)) {
        auto error = GetLastError();
        return error == 109 || error == 38 ? 0 : -int64_t(error);
    }
    return done;
}
int64_t _yugo_sys_write(int64_t fd, const void* buffer, int64_t count) {
    if (count < 0 || (!buffer && count)) {
        return -invalid_parameter;
    }
    Word done = 0;
    if (!WriteFile(file_handle(fd), buffer, count > max_transfer ? max_transfer : Word(count),
                   &done, nullptr)) {
        auto error = GetLastError();
        // ERROR_NO_DATA on a writer means the peer is closing the pipe.
        return error == 232 ? -109 : -int64_t(error);
    }
    // A full byte-mode PIPE_NOWAIT can report success with no progress.
    return !done && count ? -231 : int64_t(done);
}
int64_t _yugo_sys_seek(int64_t fd, int64_t offset, int32_t origin) {
    if (origin < 0 || origin > 2) {
        return -invalid_parameter;
    }
    int64_t position;
    return SetFilePointerEx(file_handle(fd), offset, &position, Word(origin)) ? position
                                                                              : last_error();
}
int32_t _yugo_sys_sync(int64_t fd) {
    return FlushFileBuffers(file_handle(fd)) ? 0 : int32_t(GetLastError());
}
int64_t _yugo_sys_descriptor_duplicate(int64_t fd) {
    if (fd < 0 || !file_handle(fd) || file_handle(fd) == invalid()) {
        return -invalid_handle;
    }
    auto process = GetCurrentProcess();
    Handle duplicate;
    if (!DuplicateHandle(process, file_handle(fd), process, &duplicate, 0, 0, 2)) {
        return last_error();
    }
    auto original = file_handle(fd);
    Word rights = 0;
    Identity identity{};
    {
        LockedFiles lock(original);
        if (auto file = *lock.find(original)) {
            rights = file->rights;
            identity = file->identity;
        }
    }
    return rights ? register_file(duplicate, rights, identity)
                  : reinterpret_cast<int64_t>(duplicate);
}
int64_t _yugo_sys_standard_file(int32_t stream) {
    return stream >= 0 && stream <= 2 ? _yugo_sys_descriptor_duplicate(stream) : -invalid_parameter;
}
int32_t _yugo_sys_terminal_is(int64_t fd) {
    Word mode;
    if (GetConsoleMode(file_handle(fd), &mode)) {
        return 1;
    }
    return GetFileType(file_handle(fd)) ? 0 : int32_t(last_error());
}
int32_t _yugo_sys_resize(int64_t fd, int64_t size) {
    if (size < 0) {
        return invalid_parameter;
    }
    // FileEndOfFileInfo changes length without moving the shared file position.
    return SetFileInformationByHandle(file_handle(fd), 6, &size, sizeof(size))
               ? 0
               : int32_t(GetLastError());
}
int64_t _yugo_sys_file_vector(int64_t fd, int32_t writing, int64_t offset,
                              const YugoIoVector* vectors, int64_t count) {
    auto size = yugo::system_detail::vector_size(vectors, count);
    if (size < 0 || writing < 0 || writing > 1 || offset < -1) {
        return -invalid_parameter;
    }
    if (size == 0) {
        return 0;
    }
    // Keep vector I/O one operation on the shared file cursor, including a
    // short read at EOF. ReadFileScatter requires unbuffered page-sized spans.
    unsigned char local[1024];
    auto buffer = count == 1 ? static_cast<unsigned char*>(vectors[0].base)
                  : size <= int64_t(sizeof(local))
                      ? local
                      : static_cast<unsigned char*>(yugo::rt::allocate(size, 16));
    if (!buffer) {
        return -8;
    }
    if (count > 1 && writing) {
        int64_t copied = 0;
        for (int64_t i = 0; i < count; ++i) {
            if (vectors[i].count) {
                yugo::rt::copy(buffer + copied, vectors[i].base, vectors[i].count);
                copied += vectors[i].count;
            }
        }
    }
    int64_t done = offset != -1 ? positional_io(fd, buffer, buffer, writing, size, offset)
                   : writing    ? _yugo_sys_write(fd, buffer, size)
                                : _yugo_sys_read(fd, buffer, size);
    if (count > 1 && !writing) {
        int64_t copied = 0;
        for (int64_t i = 0; i < count && copied < done; ++i) {
            auto remaining = done - copied;
            auto bytes = vectors[i].count < remaining ? vectors[i].count : remaining;
            if (bytes) {
                yugo::rt::copy(vectors[i].base, buffer + copied, bytes);
                copied += bytes;
            }
        }
    }
    if (count > 1 && buffer != local) {
        yugo::rt::deallocate(buffer);
    }
    return done;
}
int64_t _yugo_sys_read_at(int64_t fd, void* bytes, int64_t count, int64_t offset) {
    return positional_io(fd, bytes, nullptr, false, count, offset);
}
int64_t _yugo_sys_write_at(int64_t fd, const void* bytes, int64_t count, int64_t offset) {
    return positional_io(fd, nullptr, bytes, true, count, offset);
}

// The socket method table includes Unix descriptor passing.
int64_t _yugo_sys_socket_send_descriptor(int64_t, int64_t, const void*, int64_t) {
    return -unsupported;
}
int64_t _yugo_sys_socket_receive_descriptor(int64_t, void*, int64_t, YugoDescriptorReceive*) {
    return -unsupported;
}

// The File protocol's method table references these even for sequential files.
int32_t _yugo_sys_file_space(int64_t, int32_t, int64_t, int64_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_file_lock(int64_t, int32_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_file_permissions(int64_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_entry_permissions(int64_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_entry_times(int64_t, int64_t, int64_t, int64_t, int64_t) {
    return unsupported;
}
int32_t _yugo_sys_terminal_size(int64_t, YugoTerminalSize*) {
    return unsupported;
}
int32_t _yugo_sys_terminal_get(int64_t, YugoTerminalSettings*) {
    return unsupported;
}
int32_t _yugo_sys_terminal_set(int64_t, const YugoTerminalSettings*, int32_t) {
    return unsupported;
}
}
