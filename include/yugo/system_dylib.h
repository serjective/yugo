#ifndef YUGO_SYSTEM_DYLIB_H
#define YUGO_SYSTEM_DYLIB_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// Loader diagnostics are copied before another loader call can invalidate them.
// They are platform byte strings, not necessarily UTF-8. No trailing NUL is counted.
typedef struct YugoLoaderError {
    uint32_t count;
    uint32_t truncated;
    uint8_t bytes[512];
} YugoLoaderError;
// Status: 0 success, 1 unsupported, 2 invalid input, 3 load, 4 symbol lookup.
// The unsafe caller owns valid opaque handles; output is untouched on failure.
int32_t _yugo_sys_dylib_supported(void);
int32_t _yugo_sys_dylib_open(const uint8_t* path, int64_t count, void** output,
                             YugoLoaderError* error);
int32_t _yugo_sys_dylib_symbol(void* handle, const uint8_t* name, int64_t count, void** output,
                               YugoLoaderError* error);
void _yugo_sys_dylib_close(void* handle);
#ifdef __cplusplus
}
static_assert(sizeof(YugoLoaderError) == 520);
#endif
#endif
