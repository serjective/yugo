#include "../platform.h"
#include "windows_abi.h"
#include "yugo/system_io.h"
#include "yugo/system_options.h"
#include "yugo/system_process.h"
#include "yugo/system_terminal.h"

using namespace yugo::rt::win;

namespace {
Handle handle(int64_t descriptor) {
    if (descriptor < 0) {
        return invalid();
    }
    return descriptor <= 2 ? GetStdHandle(Word(-10 - descriptor))
                           : reinterpret_cast<Handle>(descriptor);
}
int64_t last_error() {
    return -int64_t(GetLastError());
}
constexpr int invalid_parameter = 87;
constexpr int unsupported = 50;
constexpr int invalid_handle = 6;
constexpr Word max_transfer = 0x7ffff000;
} // namespace

extern "C" {
int32_t _yugo_sys_error_kind(int32_t code) {
    switch (code) {
    case 5:
    case 32:
        return 1;
    case 2:
    case 3:
        return 2;
    case 80:
    case 183:
        return 3;
    case 87:
    case 123:
    case 1113:
        return 4;
    case 6:
        return 5;
    case 8:
    case 14:
        return 8;
    case 1:
    case 50:
    case 120:
        return 9;
    case 109:
    case 232:
        return 10;
    case 534:
        return 11;
    case 1460:
        return 13;
    case 995:
        return 14;
    case 4:
    case 112:
        return 20;
    case 267:
        return 21;
    case 145:
        return 23;
    default:
        return 0;
    }
}
int64_t _yugo_sys_open_options(const char* path, int32_t access, int32_t creation, int32_t flags,
                               int32_t permissions) {
    if (!path || !yugo::system_detail::valid_open_options(access, creation, flags, permissions)) {
        return -invalid_parameter;
    }
    if (flags & 12) { // Nonblocking and no-follow require different handle contracts.
        return -unsupported;
    }
    wchar_t wide[4096];
    if (!MultiByteToWideChar(65001, 8, path, -1, wide, 4096)) {
        return last_error();
    }
    constexpr Word read = 0x80000000, write = 0x40000000, append = 4;
    if ((flags & 3) == 3) {
        return -unsupported;
    }
    auto rights = (access != 1 ? read : 0) | (access != 0 ? (flags & 1 ? append : write) : 0);
    // CREATE_NEW, CREATE_ALWAYS/TRUNCATE_EXISTING, OPEN_ALWAYS/OPEN_EXISTING.
    Word disposition = creation == 2 ? 1 : flags & 2 ? (creation ? 2 : 5) : (creation ? 4 : 3);
    auto file = CreateFileW(wide, rights, 7, nullptr, disposition, 0x80, nullptr);
    return file == invalid() ? last_error() : reinterpret_cast<int64_t>(file);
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
    return CloseHandle(handle(fd)) ? 0 : last_error();
}
int64_t _yugo_sys_read(int64_t fd, void* buffer, int64_t count) {
    if (count < 0 || (!buffer && count)) {
        return -invalid_parameter;
    }
    Word done = 0;
    if (!ReadFile(handle(fd), buffer, count > max_transfer ? max_transfer : Word(count), &done,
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
    return WriteFile(handle(fd), buffer, count > max_transfer ? max_transfer : Word(count), &done,
                     nullptr)
               ? int64_t(done)
               : last_error();
}
int64_t _yugo_sys_seek(int64_t fd, int64_t offset, int32_t origin) {
    if (origin < 0 || origin > 2) {
        return -invalid_parameter;
    }
    int64_t position;
    return SetFilePointerEx(handle(fd), offset, &position, Word(origin)) ? position : last_error();
}
int32_t _yugo_sys_sync(int64_t fd) {
    return FlushFileBuffers(handle(fd)) ? 0 : int32_t(GetLastError());
}
int32_t _yugo_sys_file_info(int64_t fd, YugoFileInfo* output) {
    if (!output) {
        return invalid_parameter;
    }
    FileInfo info;
    if (!GetFileInformationByHandle(handle(fd), &info)) {
        return int32_t(GetLastError());
    }
    auto ticks = int64_t((uint64_t(info.modified.high) << 32) | info.modified.low);
    output->size = int64_t((uint64_t(info.high) << 32) | info.low);
    output->modified_seconds = ticks / 10000000 - 11644473600LL;
    output->modified_nanoseconds = int32_t(ticks % 10000000) * 100;
    output->kind = info.attributes & 16 ? YUGO_FILE_DIRECTORY : YUGO_FILE_REGULAR;
    return 0;
}
int64_t _yugo_sys_descriptor_duplicate(int64_t fd) {
    if (fd < 0 || !handle(fd) || handle(fd) == invalid()) {
        return -invalid_handle;
    }
    auto process = GetCurrentProcess();
    Handle duplicate;
    if (!DuplicateHandle(process, handle(fd), process, &duplicate, 0, 0, 2)) {
        return last_error();
    }
    return reinterpret_cast<int64_t>(duplicate);
}
int64_t _yugo_sys_standard_file(int32_t stream) {
    return stream >= 0 && stream <= 2 ? _yugo_sys_descriptor_duplicate(stream) : -invalid_parameter;
}
int32_t _yugo_sys_terminal_is(int64_t fd) {
    Word mode;
    if (GetConsoleMode(handle(fd), &mode)) {
        return 1;
    }
    return GetFileType(handle(fd)) ? 0 : int32_t(last_error());
}
int32_t _yugo_sys_resize(int64_t fd, int64_t size) {
    if (size < 0) {
        return invalid_parameter;
    }
    // FileEndOfFileInfo changes length without moving the shared file position.
    return SetFileInformationByHandle(handle(fd), 6, &size, sizeof(size)) ? 0
                                                                          : int32_t(GetLastError());
}
int64_t _yugo_sys_file_vector(int64_t fd, int32_t writing, int64_t offset,
                              const YugoIoVector* vectors, int64_t count) {
    auto size = yugo::system_detail::vector_size(vectors, count);
    if (size < 0 || writing < 0 || writing > 1 || offset < -1) {
        return -invalid_parameter;
    }
    if (offset != -1) {
        return -unsupported;
    }
    // A short transfer is legal. Use a single system call so the operation
    // cannot interleave with another writer sharing the same file position.
    for (int64_t i = 0; i < count; ++i) {
        if (vectors[i].count) {
            return writing ? _yugo_sys_write(fd, vectors[i].base, vectors[i].count)
                           : _yugo_sys_read(fd, vectors[i].base, vectors[i].count);
        }
    }
    return 0;
}

// The File protocol's method table refers to every operation, even for a
// sequential file. Do not simulate POSIX-only behavior or change the file
// pointer behind another thread's back for positional operations.
int64_t _yugo_sys_read_at(int64_t, void*, int64_t, int64_t) {
    return -unsupported;
}
int64_t _yugo_sys_write_at(int64_t, const void*, int64_t, int64_t) {
    return -unsupported;
}
int32_t _yugo_sys_pipe_nonblocking(int64_t) {
    return unsupported;
}
int32_t _yugo_sys_file_space(int64_t, int32_t, int64_t, int64_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_file_map(int64_t, int64_t, uint64_t, int32_t, int32_t, void**) {
    return unsupported;
}
int32_t _yugo_sys_mapping_flush(void*, uint64_t) {
    return unsupported;
}
int32_t _yugo_sys_file_lock(int64_t, int32_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_file_metadata(int64_t, YugoFileMetadata*) {
    return unsupported;
}
int32_t _yugo_sys_file_permissions(int64_t, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_file_times(int64_t, int64_t, int64_t, int64_t, int64_t) {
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

int64_t _yugo_sys_page_size() {
    return 4096;
}
uint64_t _yugo_sys_capabilities() {
    return 0;
}
}
