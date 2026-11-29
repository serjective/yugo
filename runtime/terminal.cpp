#include "platform.h"
#include "yugo/system_terminal.h"
#if defined(__linux__)
#include "platform/linux_abi.h"
#include "yugo/detail/linux_terminal.h"
namespace {
struct Platform {
    static int ioctl(int64_t fd, unsigned command, void* output) {
        using namespace yugo::rt::linux_abi;
        return static_cast<int>(-call(Ioctl, fd, command, address(output)));
    }
};
using Terminal = yugo::system_detail::LinuxTerminal<Platform>;
int64_t standard(int stream) {
    if (stream < 0 || stream > 2) {
        return -22;
    }
    return yugo::rt::linux_abi::call(yugo::rt::linux_abi::FileControl, stream, 1030, 3);
}
}
#else
#include "yugo/detail/host_terminal.h"
namespace Terminal = yugo::system_detail::host_terminal;
using yugo::system_detail::host_terminal::standard;
#endif
extern "C" {
int64_t _yugo_sys_standard_file(int32_t stream) {
    return standard(stream);
}
int32_t _yugo_sys_terminal_is(int64_t fd) {
    return Terminal::is(fd);
}
int32_t _yugo_sys_terminal_size(int64_t fd, YugoTerminalSize* output) {
    return Terminal::size(fd, output);
}
int32_t _yugo_sys_terminal_get(int64_t fd, YugoTerminalSettings* output) {
    return Terminal::get(fd, output);
}
int32_t _yugo_sys_terminal_set(int64_t fd, const YugoTerminalSettings* value, int32_t action) {
    return Terminal::set(fd, value, action);
}
}
