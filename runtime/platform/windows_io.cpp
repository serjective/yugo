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

// Lock a single byte at INT64_MAX - 1. Cooperating Yugo opens contend on
// this byte without imposing mandatory Win32 locks on ordinary file data.
struct AdvisoryLock {
    SrwLock mutex{};
    Handle owner = nullptr;
    int mode = 0;

    int change(Handle file, int requested, bool blocking) {
        if (requested == mode) {
            return 0;
        }
        if (!owner) {
            auto process = GetCurrentProcess();
            Handle duplicate;
            if (!DuplicateHandle(process, file, process, &duplicate, 0, 0, 2)) {
                return int(GetLastError());
            }
            owner = duplicate;
        }
        constexpr uint64_t offset = INT64_MAX - 1;
        Overlapped position{0, 0, Word(offset), Word(offset >> 32), nullptr};
        // Like flock, conversion drops the old lock before competing for
        // the new mode. A failed conversion leaves the file unlocked.
        if (mode) {
            if (!UnlockFileEx(owner, 0, 1, 0, &position)) {
                return int(GetLastError());
            }
            mode = 0;
        }
        if (requested) {
            constexpr Word fail_immediately = 1, exclusive = 2;
            Word flags = (blocking ? 0 : fail_immediately) | (requested == 2 ? exclusive : 0);
            position.internal = position.transferred = 0;
            if (!LockFileEx(owner, flags, 0, 1, 0, &position)) {
                return int(GetLastError());
            }
            mode = requested;
        }
        return 0;
    }
};

// Keep the first handle registration in the same allocation as its open
// description. DuplicateHandle shares both the file cursor and advisory lock.
// The description outlives the first handle if a duplicate is still open.
struct FileDescription;
struct File {
    Handle original;
    Word rights;
    Identity identity;
    FileDescription* description;
    File* next;
};
struct FileDescription {
    File first{};
    yugo::rt::Atomic<Word> references{1};
    SrwLock cursor{};
    AdvisoryLock advisory{};

    void release() {
        if (references.fetch_sub(1, yugo::rt::acq_rel) == 1) {
            if (advisory.owner) {
                advisory.change(advisory.owner, 0, false);
                CloseHandle(advisory.owner);
            }
            yugo::rt::deallocate(this);
        }
    }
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
void track_file(File* entry, Handle file, Word rights, Identity identity,
                FileDescription* description) {
    LockedFiles lock(file);
    *entry = {file, rights, identity, description, lock.bucket.head};
    lock.bucket.head = entry;
}
// Every operation borrows its descriptor for the full call. Never wait on
// another handle's I/O while holding a registration bucket.
File* borrowed_file(Handle handle) {
    LockedFiles lock(handle);
    return *lock.find(handle);
}
struct CursorGuard {
    FileDescription* description;
    explicit CursorGuard(File* file) : description(file ? file->description : nullptr) {
        if (description) {
            AcquireSRWLockExclusive(&description->cursor);
        }
    }
    ~CursorGuard() {
        if (description) {
            ReleaseSRWLockExclusive(&description->cursor);
        }
    }
};
} // namespace

int64_t yugo::rt::win::register_file(Handle file, Word rights, Identity identity) {
    auto memory = yugo::rt::allocate(sizeof(FileDescription), alignof(FileDescription));
    if (!memory) {
        CloseHandle(file);
        return -8;
    }
    auto description = new (memory) FileDescription{};
    track_file(&description->first, file, rights, identity, description);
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
    auto description = entry->description;
    if (entry != &description->first) {
        yugo::rt::deallocate(entry);
    }
    description->release();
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
    auto file = borrowed_file(handle);
    if (!file) {
        return -unsupported;
    }
    if (writing && (file->rights & append)) {
        return -invalid_parameter;
    }
    if (!(file->rights & (writing ? write : read))) {
        return -5; // ERROR_ACCESS_DENIED
    }
    if (!count) {
        return 0;
    }
    // On Wine, ReOpenFile can select a replacement at the old pathname.
    // Use the actual handle. Synchronous Win32 I/O advances the cursor even
    // with an explicit OVERLAPPED offset, so restore it under the shared lock.
    CursorGuard guard(file);
    int64_t saved;
    if (!SetFilePointerEx(handle, 0, &saved, 1)) {
        return last_error();
    }
    Overlapped position{0, 0, Word(offset), Word(uint64_t(offset) >> 32), nullptr};
    Word done = 0;
    auto bytes = count > max_transfer ? max_transfer : Word(count);
    auto ok = writing ? WriteFile(handle, source, bytes, &done, &position)
                      : ReadFile(handle, destination, bytes, &done, &position);
    auto error = ok ? 0 : GetLastError();
    if (!SetFilePointerEx(handle, saved, nullptr, 0)) {
        return last_error();
    }
    return error && (writing || error != 38) ? -int64_t(error) : int64_t(done);
}
} // namespace

extern "C" {
int32_t _yugo_sys_error_kind(int32_t code) {
    switch (code) {
    case 10013: // WSAEACCES
    case 5:
    case 19: // ERROR_WRITE_PROTECT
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
    case 33:    // ERROR_LOCK_VIOLATION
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
    auto handle = file_handle(fd);
    CursorGuard guard(borrowed_file(handle));
    Word done = 0;
    if (!ReadFile(handle, buffer, count > max_transfer ? max_transfer : Word(count), &done,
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
    auto handle = file_handle(fd);
    CursorGuard guard(borrowed_file(handle));
    Word done = 0;
    if (!WriteFile(handle, buffer, count > max_transfer ? max_transfer : Word(count), &done,
                   nullptr)) {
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
    auto handle = file_handle(fd);
    CursorGuard guard(borrowed_file(handle));
    int64_t position;
    return SetFilePointerEx(handle, offset, &position, Word(origin)) ? position : last_error();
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
    FileDescription* description = nullptr;
    {
        LockedFiles lock(original);
        if (auto file = *lock.find(original)) {
            rights = file->rights;
            identity = file->identity;
            description = file->description;
        }
    }
    if (description) {
        auto memory = yugo::rt::allocate(sizeof(File), alignof(File));
        if (!memory) {
            CloseHandle(duplicate);
            return -8;
        }
        description->references.fetch_add(1, yugo::rt::relaxed);
        track_file(new (memory) File{}, duplicate, rights, identity, description);
    }
    return reinterpret_cast<int64_t>(duplicate);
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
int32_t _yugo_sys_file_lock(int64_t fd, int32_t operation, int32_t blocking) {
    if (fd < 0 || socket_descriptor(fd)) {
        return invalid_handle;
    }
    if (operation < 0 || operation > 2 || blocking < 0 || blocking > 1) {
        return invalid_parameter;
    }
    auto handle = file_handle(fd);
    auto file = borrowed_file(handle);
    if (!file || !(file->rights & (read | write | append))) {
        return unsupported;
    }
    auto state = &file->description->advisory;
    if (blocking) {
        AcquireSRWLockExclusive(&state->mutex);
    } else if (!TryAcquireSRWLockExclusive(&state->mutex)) {
        return 33;
    }
    auto error = state->change(handle, operation, blocking);
    ReleaseSRWLockExclusive(&state->mutex);
    return error;
}
int32_t _yugo_sys_file_permissions(int64_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_entry_permissions(int64_t, int32_t) {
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
