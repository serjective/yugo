#include "windows_abi.h"
#include "yugo/system_dylib.h"

using namespace yugo::rt::win;

namespace {
void diagnostic(YugoLoaderError* error, Word code) {
    *error = {};
    for (char byte : "Win32 error ") {
        if (byte) {
            error->bytes[error->count++] = byte;
        }
    }
    char digits[10];
    unsigned count = 0;
    do {
        digits[count++] = char('0' + code % 10);
        code /= 10;
    } while (code);
    while (count) {
        error->bytes[error->count++] = digits[--count];
    }
}
bool valid(const uint8_t* bytes, int64_t count, int64_t limit) {
    if (!bytes || count <= 0 || count > limit) {
        return false;
    }
    for (int64_t i = 0; i < count; ++i) {
        if (!bytes[i]) {
            return false;
        }
    }
    return true;
}
} // namespace

extern "C" {
int32_t _yugo_sys_dylib_supported() {
    return 1;
}
int32_t _yugo_sys_dylib_open(const uint8_t* path, int64_t count, void** output,
                             YugoLoaderError* error) {
    if (!output || !error || !valid(path, count, 4095) || count < 3 ||
        !((path[0] >= 'a' && path[0] <= 'z') || (path[0] >= 'A' && path[0] <= 'Z')) ||
        path[1] != ':' || (path[2] != '/' && path[2] != '\\')) {
        return 2;
    }
    wchar_t wide[4096];
    auto length =
        MultiByteToWideChar(65001, 8, reinterpret_cast<const char*>(path), int(count), wide, 4095);
    if (!length) {
        return 2;
    }
    wide[length] = 0;
    // LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_DEFAULT_DIRS.
    auto module = LoadLibraryExW(wide, nullptr, 0x1100);
    if (!module) {
        diagnostic(error, GetLastError());
        return 3;
    }
    *output = module;
    return 0;
}
int32_t _yugo_sys_dylib_symbol(void* handle, const uint8_t* name, int64_t count, void** output,
                               YugoLoaderError* error) {
    if (!handle || !output || !error || !valid(name, count, 255)) {
        return 2;
    }
    char symbol[256];
    for (int64_t i = 0; i < count; ++i) {
        symbol[i] = char(name[i]);
    }
    symbol[count] = 0;
    auto address = GetProcAddress(handle, symbol);
    if (!address) {
        diagnostic(error, GetLastError());
        return 4;
    }
    *output = address;
    return 0;
}
void _yugo_sys_dylib_close(void* handle) {
    if (handle) {
        FreeLibrary(handle);
    }
}
}
