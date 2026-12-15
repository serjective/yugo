#include "../platform.h"
#include "windows_abi.h"

using namespace yugo::rt::win;

namespace {
constexpr int invalid_parameter = 87;
constexpr uint64_t page_size = 4096;
} // namespace

extern "C" {
int64_t _yugo_sys_page_size() {
    return page_size;
}
uint64_t _yugo_sys_capabilities() {
    return 1 | 4; // file mappings and owned pipes
}
int32_t _yugo_sys_map(uint64_t size, int32_t protection, void** output) {
    if (!output || !size || size % page_size || protection < 0 || protection > 2) {
        return invalid_parameter;
    }
    // PAGE_NOACCESS, PAGE_READONLY, PAGE_READWRITE.
    auto pointer = VirtualAlloc(nullptr, size, 0x3000, 1u << protection);
    if (!pointer) {
        return int32_t(GetLastError());
    }
    *output = pointer;
    return 0;
}
int32_t _yugo_sys_protect(void* pointer, uint64_t size, int32_t protection) {
    if (!pointer || uintptr_t(pointer) % page_size || !size || size % page_size || protection < 0 ||
        protection > 2) {
        return invalid_parameter;
    }
    Word previous;
    return VirtualProtect(pointer, size, 1u << protection, &previous) ? 0 : int32_t(GetLastError());
}
int32_t _yugo_sys_unmap(void* pointer, uint64_t size) {
    if (!pointer || uintptr_t(pointer) % page_size || !size || size % page_size) {
        return invalid_parameter;
    }
    // FileMapping and Mapping share this ABI. A view may start before the
    // exposed pointer, because file offsets only need to be page aligned.
    MemoryInfo info{};
    if (!VirtualQuery(pointer, &info, sizeof(info))) {
        return int32_t(GetLastError());
    }
    if (info.type == 0x40000) { // MEM_MAPPED
        return UnmapViewOfFile(info.allocation) ? 0 : int32_t(GetLastError());
    }
    if (info.type != 0x20000 || pointer != info.allocation) { // MEM_PRIVATE
        return invalid_parameter;
    }
    return VirtualFree(pointer, 0, 0x8000) ? 0 : int32_t(GetLastError());
}
int32_t _yugo_sys_map_reset(void* pointer, uint64_t size, int32_t protection) {
    if (protection < 0 || protection > 2) {
        return invalid_parameter;
    }
    // MEM_RESET does not guarantee zeroes. Keep the reservation and commit
    // intact, including when resetting a subrange of an over-aligned mapping.
    if (auto error = _yugo_sys_protect(pointer, size, 2)) {
        return error;
    }
    yugo::rt::zero(pointer, size);
    return protection == 2 ? 0 : _yugo_sys_protect(pointer, size, protection);
}
int32_t _yugo_sys_map_advise(void*, uint64_t, int32_t) {
    return 50;
}
int32_t _yugo_sys_remap(void*, uint64_t, uint64_t, int32_t, void**) {
    return 50;
}

int32_t _yugo_sys_file_map(int64_t fd, int64_t offset, uint64_t size, int32_t protection,
                           int32_t shared, void** output) {
    if (!output || offset < 0 || offset % page_size || !size ||
        size > uint64_t(INT64_MAX - offset) || protection < 0 || protection > 2 ||
        (shared != 0 && shared != 1)) {
        return invalid_parameter;
    }
    YugoFileInfo file;
    if (int error = _yugo_sys_file_info(fd, &file)) {
        return error;
    }
    if (file.kind != YUGO_FILE_REGULAR || offset > file.size ||
        size > uint64_t(file.size - offset)) {
        return invalid_parameter;
    }
    // The mapped view must start on a Win32 allocation boundary. Keep the
    // original Yugo range (including a final partial page) visible to callers.
    SystemInfo system;
    GetSystemInfo(&system);
    auto prefix = uint64_t(offset) % system.allocation_granularity;
    auto start = uint64_t(offset) - prefix;
    constexpr Word page_readonly = 2, page_readwrite = 4, page_writecopy = 8;
    constexpr Word map_copy = 1, map_write = 2, map_read = 4;
    auto page = protection != 2 ? page_readonly : shared ? page_readwrite : page_writecopy;
    auto access = protection != 2 ? map_read : shared ? map_write : map_copy;
    auto mapping = CreateFileMappingW(file_handle(fd), nullptr, page, 0, 0, nullptr);
    if (!mapping) {
        return int32_t(GetLastError());
    }
    auto base = MapViewOfFile(mapping, access, Word(start >> 32), Word(start), size + prefix);
    auto error = base ? 0 : int32_t(GetLastError());
    CloseHandle(mapping); // The view keeps the file mapping alive independently.
    if (!base) {
        return error;
    }
    auto view = static_cast<unsigned char*>(base) + prefix;
    if (protection == 0) {
        Word previous;
        if (!VirtualProtect(view, size, 1, &previous)) {
            error = int32_t(GetLastError());
            UnmapViewOfFile(base);
            return error;
        }
    }
    *output = view;
    return 0;
}
int32_t _yugo_sys_mapping_flush(void* pointer, uint64_t size) {
    if (!pointer || uintptr_t(pointer) % page_size || !size || size % page_size) {
        return invalid_parameter;
    }
    return FlushViewOfFile(pointer, size) ? 0 : int32_t(GetLastError());
}
}
