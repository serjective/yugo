#include "windows_abi.h"

extern "C" {
void _yugo_rt_abi_6_windows_x86_64_freestanding() {}

void _yugo_sys_exit(int32_t code) {
    yugo::rt::win::ExitProcess(static_cast<uint32_t>(code));
}
}
