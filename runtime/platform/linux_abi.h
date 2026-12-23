#ifndef YUGO_LINUX_ABI_H
#define YUGO_LINUX_ABI_H
#include <stdint.h>
#if defined(__aarch64__)
#include "linux_abi_arm64.h"
#elif defined(__i386__)
#include "linux_abi_x86.h"
#elif defined(__x86_64__)
#include "linux_abi_x86_64.h"
#else
#error Unsupported Linux runtime architecture
#endif
namespace yugo::rt::linux_abi {
inline long address(const void* pointer) {
    return reinterpret_cast<long>(pointer);
}
inline bool error(long result) {
    return static_cast<unsigned long>(result) >= static_cast<unsigned long>(-4095L);
}
} // namespace yugo::rt::linux_abi
extern "C" uint64_t _yugo_rt_linux_page_size;
extern "C" uintptr_t _yugo_rt_linux_phdr;
extern "C" uint64_t _yugo_rt_linux_phnum;
extern "C" uint64_t _yugo_rt_linux_hwcap; // AT_HWCAP and AT_HWCAP2 (cpu_features.def masks)
extern "C" uint64_t _yugo_rt_linux_hwcap2;
#endif
