#ifndef YUGO_SYSTEM_H
#define YUGO_SYSTEM_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// Compiler-versioned native boundary. OS codes are positive; fallible scalar
// operations return -code, while pointer/aggregate operations use output slots.
// No native structure layout or errno/TLS state crosses this boundary.
typedef enum YugoFileKind {
    YUGO_FILE_OTHER = 0,
    YUGO_FILE_REGULAR = 1,
    YUGO_FILE_DIRECTORY = 2,
    YUGO_FILE_SYMLINK = 3,
    YUGO_FILE_SOCKET = 4,
} YugoFileKind;
typedef struct YugoFileInfo {
    int64_t size;
    int64_t modified_seconds;
    int32_t modified_nanoseconds;
    int32_t kind; // YugoFileKind
} YugoFileInfo;
// Fixed-width metadata, separate from the original minimal FileInfo ABI.
typedef struct YugoFileMetadata {
    uint64_t device, inode;
    int64_t size, allocated_bytes;
    uint64_t links;
    int64_t accessed_seconds, accessed_nanoseconds;
    int64_t modified_seconds, modified_nanoseconds;
    int64_t changed_seconds, changed_nanoseconds;
    int64_t permissions, kind;
} YugoFileMetadata;
int32_t _yugo_sys_file_metadata(int64_t, YugoFileMetadata*);
// A duplicate shares the open description (offset, status flags and advisory locks).
int64_t _yugo_sys_descriptor_duplicate(int64_t);
// operation: unlock=0, shared=1, exclusive=2; blocking: 0 or 1.
int32_t _yugo_sys_file_lock(int64_t, int32_t operation, int32_t blocking);
int32_t _yugo_sys_file_permissions(int64_t, int32_t permissions);
int32_t _yugo_sys_file_times(int64_t, int64_t accessed_seconds, int64_t accessed_nanoseconds,
                             int64_t modified_seconds, int64_t modified_nanoseconds);
typedef struct YugoTime {
    int64_t seconds;
    int64_t nanoseconds;
} YugoTime;
typedef struct YugoPathInfo {
    int64_t size;
    int64_t modified_seconds;
    int32_t modified_nanoseconds;
    int32_t kind; // YugoFileKind
    int32_t permissions;
    int32_t reserved;
} YugoPathInfo;
typedef struct YugoDirectoryEntry {
    uint8_t name[256];
    int32_t count;
    int32_t kind;
} YugoDirectoryEntry;
// Directory-relative operations use -1 for the current working directory.
int64_t _yugo_sys_open_at(int64_t directory, const char*, int32_t access, int32_t creation,
                          int32_t flags, int32_t permissions);
int64_t _yugo_sys_directory_open(int64_t directory, const char*);
// Iterators have independent positions and own their opened directory stream.
int64_t _yugo_sys_directory_entries(int64_t directory);
int32_t _yugo_sys_directory_next(int64_t iterator, YugoDirectoryEntry*);
int32_t _yugo_sys_directory_close(int64_t iterator);
// Single-component names only. Pin without following the final symlink.
int64_t _yugo_sys_entry_open(int64_t directory, const char* name);
int64_t _yugo_sys_directory_open_entry(int64_t directory, const char* name);
int32_t _yugo_sys_entry_metadata(int64_t directory, const char* name, YugoFileMetadata*);
int32_t _yugo_sys_entry_permissions(int64_t, int32_t permissions);
int32_t _yugo_sys_entry_times(int64_t, int64_t, int64_t, int64_t, int64_t);
int32_t _yugo_sys_directory_position(int64_t iterator, uint64_t* cookie);
int32_t _yugo_sys_directory_seek(int64_t iterator, uint64_t cookie);
typedef struct YugoFilesystemInfo {
    uint64_t block_size, blocks, blocks_free, blocks_available, files, files_free, name_max;
} YugoFilesystemInfo;
int32_t _yugo_sys_filesystem_info(int64_t descriptor, YugoFilesystemInfo*);
int32_t _yugo_sys_path_info(int64_t directory, const char*, int32_t follow, YugoPathInfo*);
int32_t _yugo_sys_mkdir(int64_t directory, const char*, int32_t permissions);
int32_t _yugo_sys_remove(int64_t directory, const char*, int32_t is_directory);
int32_t _yugo_sys_rename(int64_t from, const char*, int64_t to, const char*);
int32_t _yugo_sys_rename_exclusive(int64_t from, const char*, int64_t to, const char*);
int32_t _yugo_sys_symlink(const char* target, int64_t directory, const char* name);
int64_t _yugo_sys_readlink(int64_t directory, const char*, void*, int64_t capacity);
int32_t _yugo_sys_chmod(int64_t directory, const char*, int32_t permissions);
int64_t _yugo_sys_cwd(void*, int64_t capacity);
int32_t _yugo_sys_chdir(const char*);
// Modes: read=0, create-new=1, truncate=2, append=3. Opens set close-on-exec.
int64_t _yugo_sys_open(const char*, int32_t mode);
// access: read=0/write=1/read-write=2; creation: existing=0/create=1/new=2.
// flags: append=1/truncate=2/nonblocking=4/no-follow=8; permissions: 0000..0777.
int64_t _yugo_sys_open_options(const char*, int32_t access, int32_t creation, int32_t flags,
                               int32_t permissions);
int64_t _yugo_sys_close(int64_t);
int64_t _yugo_sys_read(int64_t, void*, int64_t);
int64_t _yugo_sys_write(int64_t, const void*, int64_t);
int64_t _yugo_sys_read_at(int64_t, void*, int64_t count, int64_t offset);
// Positional writes on append descriptors fail with EINVAL on every target.
int64_t _yugo_sys_write_at(int64_t, const void*, int64_t count, int64_t offset);
int32_t _yugo_sys_resize(int64_t, int64_t size);
int64_t _yugo_sys_seek(int64_t, int64_t offset, int32_t origin);
int32_t _yugo_sys_file_info(int64_t, YugoFileInfo*);
int32_t _yugo_sys_sync(int64_t);
int64_t _yugo_sys_page_size(void);
// Runtime capability bits: bit 0 = native file mappings, bit 1 = native descriptors.
// Bit 2 enables owned pipes on targets without native descriptor interoperability.
// Interpreter: 0 (virtual handles must never be handed to foreign code).
uint64_t _yugo_sys_capabilities(void);
// File offsets are page-aligned; size is the requested byte range, not rounded.
// Shared=1, private-copy=0. The file must currently contain the requested range.
int32_t _yugo_sys_file_map(int64_t descriptor, int64_t offset, uint64_t size, int32_t protection,
                           int32_t shared, void** output);
int32_t _yugo_sys_mapping_flush(void* pointer, uint64_t size);
// Sizes/addresses must be page aligned; protection: none=0, read=1, read-write=2.
int32_t _yugo_sys_map(uint64_t size, int32_t protection, void**);
// Advice codes follow system.MappingAdvice and system.DiscardAdvice. The caller must
// relinquish the contents of all affected pages before passing a discard code.
int32_t _yugo_sys_map_advise(void*, uint64_t size, int32_t advice);
// Both lengths are page multiples. may_move is 0 or 1. On success output owns the resized range.
int32_t _yugo_sys_remap(void*, uint64_t old_size, uint64_t new_size, int32_t may_move,
                        void** output);
int32_t _yugo_sys_protect(void*, uint64_t size, int32_t protection);
int32_t _yugo_sys_unmap(void*, uint64_t size);
// Unsafe boundary: the caller owns the complete anonymous page range. Replaces
// it with zero-filled anonymous pages without changing virtual addresses.
int32_t _yugo_sys_map_reset(void*, uint64_t size, int32_t protection);
// Clock: monotonic=0, wall=1.
int32_t _yugo_sys_time(int32_t clock, YugoTime*);
int32_t _yugo_sys_sleep(int64_t seconds, int64_t nanoseconds);
int32_t _yugo_sys_random(void*, uint64_t size);
int64_t _yugo_sys_pid(void);
void _yugo_sys_exit(int32_t);
int32_t _yugo_sys_error_kind(int32_t); // stable portable categories in system.ErrorKind
// Copies data once. Repeated initialization does not replace the initial snapshot.
int32_t _yugo_rt_process_initialize(int32_t argc, const char* const* argv, const char* const* envp);
// environment: arguments=0, environment=1. -1 means snapshot unavailable.
// A null bytes output queries size; otherwise capacity must hold the whole entry.
int64_t _yugo_sys_process_count(int32_t environment);
int64_t _yugo_sys_process_bytes(int32_t environment, int64_t index, void*, int64_t capacity);
#ifdef __cplusplus
}
#endif
#endif
