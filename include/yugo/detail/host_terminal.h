#ifndef YUGO_DETAIL_HOST_TERMINAL_H
#define YUGO_DETAIL_HOST_TERMINAL_H
#include "yugo/system_terminal.h"
#include <cerrno>
#include <fcntl.h>
#include <sys/ioctl.h>
#include <termios.h>
#if !defined(__APPLE__)
#include "yugo/detail/linux_terminal.h"
#endif
namespace yugo::system_detail::host_terminal {
inline int64_t standard(int stream) {
    if (stream < 0 || stream > 2) {
        return -EINVAL;
    }
    auto result = fcntl(stream, F_DUPFD_CLOEXEC, 3);
    return result < 0 ? -errno : result;
}
#if defined(__APPLE__)
inline int get(int64_t fd, YugoTerminalSettings* output) {
    if (fd < 0 || fd > INT32_MAX) {
        return EBADF;
    }
    if (!output) {
        return EINVAL;
    }
    termios native{};
    if (tcgetattr(static_cast<int>(fd), &native)) {
        return errno;
    }
    static_assert(NCCS == 20);
    YugoTerminalSettings value{};
    value.input = native.c_iflag;
    value.output = native.c_oflag;
    value.control = native.c_cflag;
    value.local = native.c_lflag;
    value.input_speed = native.c_ispeed;
    value.output_speed = native.c_ospeed;
    value.count = NCCS;
    value.platform = 1;
    for (unsigned i = 0; i < NCCS; ++i) {
        value.characters[i] = native.c_cc[i];
    }
    *output = value;
    return 0;
}
inline int set(int64_t fd, const YugoTerminalSettings* value, int action) {
    if (fd < 0 || fd > INT32_MAX) {
        return EBADF;
    }
    if (!value || !valid_terminal_settings(*value) || value->platform != 1 || action < 0 ||
        action > 2) {
        return EINVAL;
    }
    termios native{};
    native.c_iflag = value->input;
    native.c_oflag = value->output;
    native.c_cflag = value->control;
    native.c_lflag = value->local;
    native.c_ispeed = value->input_speed;
    native.c_ospeed = value->output_speed;
    for (unsigned i = 0; i < NCCS; ++i) {
        native.c_cc[i] = value->characters[i];
    }
    int actions[]{TCSANOW, TCSADRAIN, TCSAFLUSH};
    return tcsetattr(static_cast<int>(fd), actions[action], &native) < 0 ? errno : 0;
}
inline int size(int64_t fd, YugoTerminalSize* output) {
    if (fd < 0 || fd > INT32_MAX) {
        return EBADF;
    }
    if (!output) {
        return EINVAL;
    }
    winsize native{};
    if (ioctl(static_cast<int>(fd), TIOCGWINSZ, &native)) {
        return errno;
    }
    *output = {native.ws_row, native.ws_col, native.ws_xpixel, native.ws_ypixel};
    return 0;
}
inline int is(int64_t fd) {
    YugoTerminalSettings value{};
    auto error = get(fd, &value);
    return error == ENOTTY || error == ENODEV ? 0 : error ? -error : 1;
}
#else
struct Platform {
    static int ioctl(int64_t fd, unsigned command, void* output) {
        return ::ioctl(static_cast<int>(fd), command, output) < 0 ? errno : 0;
    }
};
inline int get(int64_t fd, YugoTerminalSettings* output) {
    return LinuxTerminal<Platform>::get(fd, output);
}
inline int set(int64_t fd, const YugoTerminalSettings* value, int action) {
    return LinuxTerminal<Platform>::set(fd, value, action);
}
inline int size(int64_t fd, YugoTerminalSize* output) {
    return LinuxTerminal<Platform>::size(fd, output);
}
inline int is(int64_t fd) {
    return LinuxTerminal<Platform>::is(fd);
}
#endif
}
#endif
