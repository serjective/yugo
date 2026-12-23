#include "windows_abi.h"

extern "C" {
#ifdef _WIN64
void _yugo_rt_abi_6_windows_x86_64_freestanding() {}
#elif defined(__SSE2__)
void _yugo_rt_abi_6_windows_x86_freestanding_sse2() {}
#else
void _yugo_rt_abi_6_windows_x86_freestanding_x87() {}
#endif

void _yugo_sys_exit(int32_t code) {
    yugo::rt::win::ExitProcess(static_cast<uint32_t>(code));
}
}
