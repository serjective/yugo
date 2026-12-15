#include <stddef.h>
#include <stdint.h>

// The UCRT exposes the common formatting routines. Supply the small adapters
// normally provided inline by the Windows C headers for SDK-free callers.
using Arguments = __builtin_va_list;
struct Stream;
extern "C" {
__declspec(dllimport) Stream* __acrt_iob_func(unsigned);
__declspec(dllimport) int __stdio_common_vfprintf(uint64_t, Stream*, const char*, void*, Arguments);
__declspec(dllimport) int __stdio_common_vsprintf(uint64_t, char*, size_t, const char*, void*,
                                                  Arguments);

int vfprintf(Stream* stream, const char* format, Arguments args) {
    return __stdio_common_vfprintf(0, stream, format, nullptr, args);
}
int vprintf(const char* format, Arguments args) {
    return vfprintf(__acrt_iob_func(1), format, args);
}
int vsnprintf(char* buffer, size_t size, const char* format, Arguments args) {
    constexpr uint64_t standard_snprintf = 2;
    return __stdio_common_vsprintf(standard_snprintf, buffer, size, format, nullptr, args);
}
int fprintf(Stream* stream, const char* format, ...) {
    Arguments args;
    __builtin_va_start(args, format);
    int result = vfprintf(stream, format, args);
    __builtin_va_end(args);
    return result;
}
int printf(const char* format, ...) {
    Arguments args;
    __builtin_va_start(args, format);
    int result = vprintf(format, args);
    __builtin_va_end(args);
    return result;
}
int snprintf(char* buffer, size_t size, const char* format, ...) {
    Arguments args;
    __builtin_va_start(args, format);
    int result = vsnprintf(buffer, size, format, args);
    __builtin_va_end(args);
    return result;
}
}
