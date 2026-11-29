#include "linux_runtime.h"
extern "C" {
int main(int, const char* const*, const char* const*);
extern void (*__init_array_start[])();
extern void (*__init_array_end[])();
[[noreturn]] void _yugo_rt_linux_start(uintptr_t* stack) {
    auto count = *stack++;
    if (count > INT32_MAX) {
        _yugo_sys_exit(101);
    }
    auto arguments = reinterpret_cast<const char* const*>(stack);
    auto environment = arguments + count + 1;
    auto cursor = environment;
    while (*cursor) {
        ++cursor;
    }
    auto aux = reinterpret_cast<const uintptr_t*>(cursor + 1);
    for (; aux[0]; aux += 2) {
        if (aux[0] == 6) {
            _yugo_rt_linux_page_size = aux[1];
        } else if (aux[0] == 3) {
            _yugo_rt_linux_phdr = aux[1];
        } else if (aux[0] == 5) {
            _yugo_rt_linux_phnum = aux[1];
        } else if (aux[0] == 16) {
            _yugo_rt_linux_hwcap = aux[1];
        } else if (aux[0] == 26) {
            _yugo_rt_linux_hwcap2 = aux[1];
        }
    }
    if (_yugo_rt_linux_page_size != 4096 && _yugo_rt_linux_page_size != 16384 &&
        _yugo_rt_linux_page_size != 65536) {
        _yugo_sys_exit(101);
    }
    static yugo::rt::ThreadIdentity main_thread;
    main_thread.tid = static_cast<uint32_t>(yugo::rt::linux_abi::call(yugo::rt::linux_abi::GetTid));
    yugo::rt::initialize_thread(&main_thread.tid);
    if (_yugo_rt_process_initialize(static_cast<int32_t>(count), arguments, environment)) {
        yugo::rt::fail("process snapshot initialization failed");
    }
    for (auto entry = __init_array_start; entry != __init_array_end; ++entry) {
        (*entry)();
    }
    int result = main(static_cast<int>(count), arguments, environment);
    _yugo_sys_exit(result);
    __builtin_unreachable();
}
}
