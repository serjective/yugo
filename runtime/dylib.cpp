#include "yugo/system_dylib.h"
#if !defined(YUGO_FREESTANDING)
#include <dlfcn.h>
namespace {
bool terminated(const uint8_t* bytes, int64_t count, char* output, bool path) {
    if (!bytes || count <= 0 || count > (path ? 4095 : 255)) {
        return false;
    }
    // Require an explicit absolute path. Loader dependency resolution still follows
    // the platform's policy; RTLD_LOCAL is symbol visibility, not isolation.
    if (path && bytes[0] != '/') {
        return false;
    }
    for (int64_t i = 0; i < count; ++i) {
        if (!bytes[i]) {
            return false;
        }
        output[i] = static_cast<char>(bytes[i]);
    }
    output[count] = 0;
    return true;
}
void diagnostic(YugoLoaderError* error, const char* message) {
    *error = {};
    if (message) {
        while (error->count < sizeof error->bytes && message[error->count]) {
            error->bytes[error->count] = static_cast<uint8_t>(message[error->count]);
            ++error->count;
        }
        error->truncated = error->count == sizeof error->bytes && message[error->count];
    }
}
}
extern "C" {
int32_t _yugo_sys_dylib_supported() {
    return 1;
}
int32_t _yugo_sys_dylib_open(const uint8_t* path, int64_t count, void** output,
                             YugoLoaderError* error) {
    char name[4096];
    if (!output || !error || !terminated(path, count, name, true)) {
        return 2;
    }
    dlerror();
    auto handle = dlopen(name, RTLD_NOW | RTLD_LOCAL);
    if (!handle) {
        diagnostic(error, dlerror());
        return 3;
    }
    *output = handle;
    return 0;
}
int32_t _yugo_sys_dylib_symbol(void* handle, const uint8_t* name, int64_t count, void** output,
                               YugoLoaderError* error) {
    char terminated_name[256];
    if (!handle || !output || !error || !terminated(name, count, terminated_name, false)) {
        return 2;
    }
    dlerror();
    auto address = dlsym(handle, terminated_name);
    auto message = dlerror();
    // A successful lookup can yield a null address (e.g. an ELF absolute symbol).
    if (message) {
        diagnostic(error, message);
        return 4;
    }
    *output = address;
    return 0;
}
void _yugo_sys_dylib_close(void* handle) {
    if (handle) {
        dlclose(handle);
    }
}
}
#else
extern "C" {
int32_t _yugo_sys_dylib_supported() {
    return 0;
}
int32_t _yugo_sys_dylib_open(const uint8_t*, int64_t, void**, YugoLoaderError*) {
    return 1;
}
int32_t _yugo_sys_dylib_symbol(void*, const uint8_t*, int64_t, void**, YugoLoaderError*) {
    return 1;
}
void _yugo_sys_dylib_close(void*) {}
}
#endif
