#include "../platform.h"

// Yugo retains its own allocator, TLS and startup in both modes. Only C
// allocations may cross the UCRT malloc/free boundary.
extern "C" {
__declspec(dllimport) void* memcpy(void*, const void*, size_t);
__declspec(dllimport) void* memmove(void*, const void*, size_t);
__declspec(dllimport) __declspec(noreturn) void exit(int);

#ifdef _WIN64
void _yugo_rt_abi_6_windows_x86_64_hosted() {}
#elif defined(__SSE2__)
void _yugo_rt_abi_6_windows_x86_hosted_sse2() {}
#else
void _yugo_rt_abi_6_windows_x86_hosted_x87() {}
#endif

// Run the UCRT exit path on both return from main and explicit process exit,
// including flushing buffered C streams. DLL detach never enters this path.
void _yugo_sys_exit(int32_t code) {
    exit(code);
}
}

namespace yugo::rt {
void copy(void* to, const void* from, size_t count) {
    memcpy(to, from, count);
}
void move(void* to, const void* from, size_t count) {
    memmove(to, from, count);
}
} // namespace yugo::rt
