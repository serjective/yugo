#include "../platform.h"
#include "windows_abi.h"

using namespace yugo::rt::win;
namespace {
constexpr int invalid_parameter = 87;
constexpr int64_t epoch = 11644473600LL;
constexpr int64_t ticks_per_second = 10000000;
int64_t seconds(int64_t ticks) {
    return ticks / ticks_per_second - epoch;
}
int64_t nanoseconds(int64_t ticks) {
    return ticks % ticks_per_second * 100;
}
bool file_time(int64_t seconds, int64_t nanos, FileTime& result) {
    if (seconds < -epoch || seconds > INT64_MAX / ticks_per_second - epoch || nanos < 0 ||
        nanos >= 1000000000) {
        return false;
    }
    uint64_t ticks = uint64_t(seconds + epoch) * ticks_per_second + nanos / 100;
    // A zero FILETIME passed to SetFileTime leaves the field unchanged.
    if (!ticks || ticks > INT64_MAX) {
        return false;
    }
    result = {Word(ticks), Word(ticks >> 32)};
    return true;
}
} // namespace

extern "C" {
int32_t _yugo_sys_file_info(int64_t fd, YugoFileInfo* output) {
    if (!output) {
        return invalid_parameter;
    }
    FileInfo info;
    if (!GetFileInformationByHandle(file_handle(fd), &info)) {
        return int32_t(GetLastError());
    }
    auto ticks = int64_t((uint64_t(info.modified.high) << 32) | info.modified.low);
    output->size = int64_t((uint64_t(info.high) << 32) | info.low);
    output->modified_seconds = seconds(ticks);
    output->modified_nanoseconds = int32_t(nanoseconds(ticks));
    output->kind = file_kind(info.attributes);
    return 0;
}

int32_t _yugo_sys_file_metadata(int64_t fd, YugoFileMetadata* output) {
    if (!output) {
        return invalid_parameter;
    }
    auto handle = file_handle(fd);
    Identity identity;
    if (auto error = file_identity(handle, identity)) {
        return error;
    }
    BasicInfo basic;
    StandardInfo standard;
    if (!GetFileInformationByHandleEx(handle, 0, &basic, sizeof(basic)) ||
        !GetFileInformationByHandleEx(handle, 1, &standard, sizeof(standard))) {
        return int32_t(GetLastError());
    }
    // Win32 has no Unix mode. Project the directory and read-only attributes
    // for display. Access control still belongs to the filesystem.
    int permissions = (standard.directory ? 0555 : 0444) | (basic.attributes & 1 ? 0 : 0222);
    *output = {identity.volume,
               identity.index,
               standard.size,
               standard.allocated,
               standard.links,
               seconds(basic.accessed),
               nanoseconds(basic.accessed),
               seconds(basic.modified),
               nanoseconds(basic.modified),
               seconds(basic.changed),
               nanoseconds(basic.changed),
               permissions,
               file_kind(basic.attributes)};
    return 0;
}

int32_t _yugo_sys_entry_times(int64_t fd, int64_t accessed, int64_t accessed_ns, int64_t modified,
                              int64_t modified_ns) {
    return _yugo_sys_file_times(fd, accessed, accessed_ns, modified, modified_ns);
}
int32_t _yugo_sys_file_times(int64_t fd, int64_t accessed, int64_t accessed_ns, int64_t modified,
                             int64_t modified_ns) {
    FileTime access, modification;
    if (!file_time(accessed, accessed_ns, access) ||
        !file_time(modified, modified_ns, modification)) {
        return invalid_parameter;
    }
    return SetFileTime(file_handle(fd), nullptr, &access, &modification) ? 0
                                                                         : int32_t(GetLastError());
}
}
