#include "windows_abi.h"

extern "C" {
int main(int, char**, char**);
int _yugo_rt_windows_run(int (*)(int, char**, char**));

// The existing main wrapper reuses the process snapshot populated at startup.
[[noreturn]] void _yugo_windows_start() {
    yugo::rt::win::ExitProcess(_yugo_rt_windows_run(main));
}
}
