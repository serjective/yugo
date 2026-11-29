#include "yugo/runtime.h"
#include "yugo/system.h"
// Compatibility entry points for existing generated code and C embedding users.
extern "C" {
int64_t _yugo_lib_io_open(const char* path, int32_t mode) {
    return _yugo_sys_open(path, mode);
}
int64_t _yugo_lib_io_close(int64_t fd) {
    return _yugo_sys_close(fd);
}
int64_t _yugo_lib_io_read(int64_t fd, void* data, int64_t count) {
    return _yugo_sys_read(fd, data, count);
}
int64_t _yugo_lib_io_write(int64_t fd, const void* data, int64_t count) {
    return _yugo_sys_write(fd, data, count);
}
}
