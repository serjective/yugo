#include "../platform.h"
#include "windows_abi.h"
#include "yugo/system_options.h"

using namespace yugo::rt::win;

namespace {
constexpr int invalid_parameter = 87, unsupported = 50, too_long = 206;
constexpr Word backup_semantics = 0x02000000, list_directory = 1, read_attributes = 0x80;

bool separator(char ch) {
    return ch == '/' || ch == '\\';
}
bool valid_entry(const char* name) {
    if (!yugo::system_detail::valid_entry_name(name)) {
        return false;
    }
    for (; *name; ++name) {
        if (*name == '\\' || *name == ':' || (!name[1] && (*name == ' ' || *name == '.'))) {
            return false;
        }
    }
    return true;
}
} // namespace

bool yugo::rt::win::valid_leaf(const char* path) {
    if (!path || !yugo::system_detail::valid_mutation_path(path)) {
        return false;
    }
    const char* leaf = path;
    for (; *path; ++path) {
        if (separator(*path) || *path == ':') {
            leaf = path + 1;
        }
    }
    return path != leaf && path[-1] != '.' && path[-1] != ' ';
}

// Win32 path APIs do not take a base handle. Resolve its current name for each
// relative operation. This is not atomic with a concurrent rename of the parent.
int32_t yugo::rt::win::resolve_path(int64_t directory, const char* path,
                                    wchar_t (&wide)[path_limit]) {
    if (!path || !*path) {
        return invalid_parameter;
    }
    Word used = 0;
    if (directory != -1 && path[1] == ':' && !separator(path[2])) {
        return invalid_parameter; // A drive-relative path would ignore the supplied base.
    }
    if (directory != -1 && !separator(path[0]) && path[1] != ':') {
        used = GetFinalPathNameByHandleW(file_handle(directory), wide, path_limit, 0);
        if (!used) {
            return int32_t(GetLastError());
        }
        if (used >= path_limit - 1) {
            return too_long;
        }
        // Convert extended drive and UNC paths to DOS syntax so that ordinary
        // relative paths including "." and ".." keep their usual meaning.
        if (used >= 4 && wide[0] == '\\' && wide[1] == '\\' && wide[2] == '?' && wide[3] == '\\') {
            if (used >= 8 && wide[4] == 'U' && wide[5] == 'N' && wide[6] == 'C' &&
                wide[7] == '\\') {
                yugo::rt::move(wide + 2, wide + 8, (used - 8) * sizeof(wchar_t));
                used -= 6;
            } else if (used >= 6 && wide[5] == ':') {
                used -= 4;
                yugo::rt::move(wide, wide + 4, used * sizeof(wchar_t));
            } else {
                return unsupported;
            }
        }
        if (wide[used - 1] != '\\') {
            wide[used++] = '\\';
        }
    }
    auto count = MultiByteToWideChar(65001, 8, path, -1, wide + used, path_limit - used);
    if (!count) {
        return int32_t(GetLastError());
    }
    for (auto i = used; i < used + count - 1; ++i) {
        if (wide[i] == '/') {
            wide[i] = '\\';
        }
    }
    return 0;
}

namespace {
enum class ObjectKind { Metadata, Directory, Pinned };
int64_t open_object(int64_t directory, const char* path, ObjectKind kind, bool follow) {
    wchar_t wide[path_limit];
    if (auto error = resolve_path(directory, path, wide)) {
        return -error;
    }
    auto flags = backup_semantics | (follow ? 0 : open_reparse_point);
    bool folder = kind == ObjectKind::Directory;
    bool pin = kind == ObjectKind::Pinned;
    auto rights = read_attributes | (folder ? list_directory : 0);
    // Wine can reopen the old pathname after rename. Keep the original
    // handle for timestamp changes, with a read-only fallback for pinning.
    constexpr Word write_attributes = 0x100;
    auto object =
        CreateFileW(wide, rights | (pin ? write_attributes : 0), 7, nullptr, 3, flags, nullptr);
    if (pin && object == invalid()) {
        auto error = GetLastError();
        if (error == 5 || error == 19 || error == 32) {
            object = CreateFileW(wide, rights, 7, nullptr, 3, flags, nullptr);
        }
    }
    if (object == invalid()) {
        return -int64_t(GetLastError());
    }
    if (folder) {
        FileInfo info;
        auto error = !GetFileInformationByHandle(object, &info)         ? int32_t(GetLastError())
                     : !follow && (info.attributes & reparse_attribute) ? 1921
                     : !(info.attributes & 16)                          ? 267
                                                                        : 0;
        if (error) {
            CloseHandle(object);
            return -error;
        }
    }
    return reinterpret_cast<int64_t>(object);
}
int32_t path_metadata(int64_t directory, const char* path, bool follow, YugoFileMetadata* output) {
    auto fd = open_object(directory, path, ObjectKind::Metadata, follow);
    if (fd < 0) {
        return int32_t(-fd);
    }
    auto error = _yugo_sys_file_metadata(fd, output);
    CloseHandle(file_handle(fd));
    return error;
}
int32_t rename_path(int64_t from, const char* source, int64_t to, const char* destination,
                    Word flags) {
    if (!valid_leaf(source) || !valid_leaf(destination)) {
        return invalid_parameter;
    }
    wchar_t old_name[path_limit], new_name[path_limit];
    if (auto error = resolve_path(from, source, old_name)) {
        return error;
    }
    if (auto error = resolve_path(to, destination, new_name)) {
        return error;
    }
    return MoveFileExW(old_name, new_name, flags) ? 0 : int32_t(GetLastError());
}
} // namespace

extern "C" {
int64_t _yugo_sys_cwd(void* bytes, int64_t capacity) {
    if (!bytes || capacity <= 0 || capacity > INT32_MAX) {
        return -invalid_parameter;
    }
    wchar_t wide[path_limit];
    auto count = GetCurrentDirectoryW(path_limit, wide);
    if (!count) {
        return -int64_t(GetLastError());
    }
    if (count >= path_limit) {
        return -too_long;
    }
    auto size = WideCharToMultiByte(65001, 0x80, wide, int(count), static_cast<char*>(bytes),
                                    int(capacity), nullptr, nullptr);
    return size ? size : -int64_t(GetLastError());
}
int32_t _yugo_sys_chdir(const char* path) {
    wchar_t wide[path_limit];
    if (auto error = resolve_path(-1, path, wide)) {
        return error;
    }
    return SetCurrentDirectoryW(wide) ? 0 : int32_t(GetLastError());
}
int64_t _yugo_sys_directory_open(int64_t directory, const char* path) {
    return open_object(directory, path, ObjectKind::Directory, true);
}
int64_t _yugo_sys_directory_open_entry(int64_t directory, const char* name) {
    return valid_entry(name) ? open_object(directory, name, ObjectKind::Directory, false)
                             : -invalid_parameter;
}
int64_t _yugo_sys_entry_open(int64_t directory, const char* name) {
    if (!valid_entry(name)) {
        return -invalid_parameter;
    }
    auto fd = open_object(directory, name, ObjectKind::Pinned, false);
    if (fd < 0) {
        return fd;
    }
    auto handle = file_handle(fd);
    Identity identity;
    if (auto error = file_identity(handle, identity)) {
        CloseHandle(handle);
        return -error;
    }
    return register_file(handle, read_attributes, identity);
}
int32_t _yugo_sys_entry_metadata(int64_t directory, const char* name, YugoFileMetadata* output) {
    return valid_entry(name) ? path_metadata(directory, name, false, output) : invalid_parameter;
}
int32_t _yugo_sys_path_info(int64_t directory, const char* path, int32_t follow,
                            YugoPathInfo* output) {
    if (!output || (follow != 0 && follow != 1)) {
        return invalid_parameter;
    }
    YugoFileMetadata metadata;
    if (auto error = path_metadata(directory, path, follow, &metadata)) {
        return error;
    }
    *output = {metadata.size,
               metadata.modified_seconds,
               int32_t(metadata.modified_nanoseconds),
               int32_t(metadata.kind),
               int32_t(metadata.permissions),
               0};
    return 0;
}
int32_t _yugo_sys_mkdir(int64_t directory, const char* path, int32_t permissions) {
    if (permissions < 0 || permissions > 0777 || !valid_leaf(path)) {
        return invalid_parameter;
    }
    wchar_t wide[path_limit];
    if (auto error = resolve_path(directory, path, wide)) {
        return error;
    }
    return CreateDirectoryW(wide, nullptr) ? 0 : int32_t(GetLastError());
}
int32_t _yugo_sys_remove(int64_t directory, const char* path, int32_t folder) {
    if (!valid_leaf(path) || (folder != 0 && folder != 1)) {
        return invalid_parameter;
    }
    wchar_t wide[path_limit];
    if (auto error = resolve_path(directory, path, wide)) {
        return error;
    }
    auto removed = folder ? RemoveDirectoryW(wide) : DeleteFileW(wide);
    return removed ? 0 : int32_t(GetLastError());
}
int32_t _yugo_sys_rename(int64_t from, const char* source, int64_t to, const char* destination) {
    return rename_path(from, source, to, destination, 1); // MOVEFILE_REPLACE_EXISTING
}
int32_t _yugo_sys_rename_exclusive(int64_t from, const char* source, int64_t to,
                                   const char* destination) {
    return rename_path(from, source, to, destination, 0);
}
int32_t _yugo_sys_filesystem_info(int64_t directory, YugoFilesystemInfo* output) {
    if (!output) {
        return invalid_parameter;
    }
    if (directory < 0) {
        return 6;
    }
    wchar_t path[path_limit], root[path_limit];
    if (auto error = resolve_path(directory, ".", path)) {
        return error;
    }
    Word sectors, bytes, free_clusters, total_clusters, name_max;
    uint64_t available, total, free_bytes;
    if (!GetVolumePathNameW(path, root, path_limit) ||
        !GetDiskFreeSpaceW(root, &sectors, &bytes, &free_clusters, &total_clusters) ||
        !GetDiskFreeSpaceExW(path, &available, &total, &free_bytes) ||
        !GetVolumeInformationByHandleW(file_handle(directory), nullptr, 0, nullptr, &name_max,
                                       nullptr, nullptr, 0)) {
        return int32_t(GetLastError());
    }
    // The older API supplies cluster geometry. Use 64-bit byte counts for
    // capacity. Windows exposes no portable count of available file nodes.
    uint64_t block = uint64_t(sectors) * bytes;
    if (!block) {
        return unsupported;
    }
    *output = {block, total / block, free_bytes / block, available / block, 0, 0, name_max};
    return 0;
}
int32_t _yugo_sys_chmod(int64_t, const char*, int32_t) {
    return unsupported;
}
int32_t _yugo_sys_symlink(const char*, int64_t, const char*) {
    return unsupported;
}
int64_t _yugo_sys_readlink(int64_t, const char*, void*, int64_t) {
    return -unsupported;
}
}

namespace {
// FILE_ID_BOTH_DIR_INFO header. The name is a counted UTF-16 string that
// follows the header, without a terminator.
struct DirectoryRecord {
    Word next, index;
    int64_t created, accessed, modified, changed, size, allocated;
    Word attributes, name_bytes, extended_size;
    uint8_t short_length;
    wchar_t short_name[12];
    int64_t id;
};
static_assert(sizeof(DirectoryRecord) == 104 && offsetof(DirectoryRecord, attributes) == 56);
constexpr Word buffer_size = 8192;
struct DirectoryCursor {
    Handle directory;
    uint64_t position = 0;
    Word offset = buffer_size;
    bool restart = true, ended = false;
    alignas(8) unsigned char data[buffer_size];
};

int32_t next(DirectoryCursor& cursor, YugoDirectoryEntry* output) {
    while (!cursor.ended) {
        if (cursor.offset == buffer_size) {
            // FileIdBothDirectoryRestartInfo starts a fresh scan on this handle.
            if (!GetFileInformationByHandleEx(cursor.directory, cursor.restart ? 11 : 10,
                                              cursor.data, buffer_size)) {
                auto error = GetLastError();
                if (error == 18 || error == 2) { // ERROR_NO_MORE_FILES or empty directory
                    cursor.ended = true;
                    return 0;
                }
                return -int32_t(error);
            }
            cursor.restart = false;
            cursor.offset = 0;
        }
        auto start = cursor.data + cursor.offset;
        auto remaining = buffer_size - cursor.offset;
        auto& record = *reinterpret_cast<const DirectoryRecord*>(start);
        auto bytes = record.next ? record.next : remaining;
        if (bytes > remaining || bytes < sizeof(DirectoryRecord) || record.next % 8 ||
            (record.next && remaining - bytes < sizeof(DirectoryRecord)) || record.name_bytes % 2 ||
            !record.name_bytes || record.name_bytes > bytes - sizeof(DirectoryRecord)) {
            cursor.ended = true;
            return -13; // ERROR_INVALID_DATA
        }
        cursor.offset = record.next ? cursor.offset + bytes : buffer_size;
        auto name = reinterpret_cast<const wchar_t*>(start + sizeof(DirectoryRecord));
        auto length = int(record.name_bytes / sizeof(wchar_t));
        if (name[0] == '.' && (length == 1 || (length == 2 && name[1] == '.'))) {
            continue;
        }
        ++cursor.position;
        if (output) {
            output->count =
                WideCharToMultiByte(65001, 0x80, name, length,
                                    reinterpret_cast<char*>(output->name), 255, nullptr, nullptr);
            if (!output->count) {
                return -int32_t(GetLastError());
            }
            output->name[output->count] = 0;
            output->kind = file_kind(record.attributes);
        }
        return 1;
    }
    return 0;
}
} // namespace

extern "C" {
int64_t _yugo_sys_directory_entries(int64_t directory) {
    // DuplicateHandle shares a scan position. Each iterator needs its own.
    auto handle =
        ReOpenFile(file_handle(directory), list_directory | read_attributes, 7, backup_semantics);
    if (handle == invalid()) {
        // Wine may reject directory ReOpenFile with ERROR_ACCESS_DENIED.
        // If reopening by name, verify that we obtained the original object.
        auto error = GetLastError();
        if (error != 5) {
            return -int64_t(error);
        }
        auto fd = open_object(directory, ".", ObjectKind::Directory, true);
        if (fd < 0) {
            return fd;
        }
        handle = file_handle(fd);
    }
    // Wine may also return a different object from a successful ReOpenFile
    // when a directory was renamed and its original name was reused.
    Identity original, reopened;
    auto error = file_identity(file_handle(directory), original);
    if (!error) {
        error = file_identity(handle, reopened);
    }
    if (error || original.volume != reopened.volume || original.index != reopened.index) {
        CloseHandle(handle);
        return error ? -int64_t(error) : -2;
    }
    auto memory = yugo::rt::allocate(sizeof(DirectoryCursor), alignof(DirectoryCursor));
    if (!memory) {
        CloseHandle(handle);
        return -8;
    }
    auto cursor = new (memory) DirectoryCursor;
    cursor->directory = handle;
    return reinterpret_cast<int64_t>(cursor);
}
int32_t _yugo_sys_directory_next(int64_t iterator, YugoDirectoryEntry* output) {
    if (iterator <= 0 || !output) {
        return -invalid_parameter;
    }
    return next(*reinterpret_cast<DirectoryCursor*>(iterator), output);
}
int32_t _yugo_sys_directory_position(int64_t iterator, uint64_t* cookie) {
    if (iterator <= 0 || !cookie) {
        return invalid_parameter;
    }
    *cookie = reinterpret_cast<DirectoryCursor*>(iterator)->position;
    return 0;
}
int32_t _yugo_sys_directory_seek(int64_t iterator, uint64_t cookie) {
    if (iterator <= 0) {
        return invalid_parameter;
    }
    // Win32 supplies no portable seek cookie. Replay to a previously observed
    // ordinal in this stream, skipping conversion and allocation on the way.
    auto& cursor = *reinterpret_cast<DirectoryCursor*>(iterator);
    if (cookie < cursor.position) {
        cursor.offset = buffer_size;
        cursor.position = 0;
        cursor.restart = true;
        cursor.ended = false;
    }
    while (cursor.position < cookie) {
        auto result = next(cursor, nullptr);
        if (result <= 0) {
            return result ? -result : invalid_parameter;
        }
    }
    return 0;
}
int32_t _yugo_sys_directory_close(int64_t iterator) {
    if (iterator <= 0) {
        return invalid_parameter;
    }
    auto cursor = reinterpret_cast<DirectoryCursor*>(iterator);
    auto error = CloseHandle(cursor->directory) ? 0 : int32_t(GetLastError());
    yugo::rt::deallocate(cursor);
    return error;
}
}
