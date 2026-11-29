#ifndef YUGO_DETAIL_LINUX_TERMINAL_H
#define YUGO_DETAIL_LINUX_TERMINAL_H
#include "yugo/system_terminal.h"
namespace yugo::system_detail {
// Preserve termios2 speeds: legacy TCGETS loses custom BOTHER baud rates.
template <class Platform> struct LinuxTerminal {
    struct Settings {
        uint32_t input, output, control, local;
        uint8_t line, characters[19];
        uint32_t input_speed, output_speed;
    };
    static_assert(sizeof(Settings) == 44);
    static int get(int64_t fd, YugoTerminalSettings* output) {
        if (fd < 0 || fd > INT32_MAX) {
            return 9;
        }
        if (!output) {
            return 22;
        }
        Settings native{};
        auto error = Platform::ioctl(fd, 0x802c542a, &native);
        uint32_t platform = 2;
        if (error == 25 || error == 22) {
            error = Platform::ioctl(fd, 0x5401, &native);
            platform = 3;
        }
        if (error) {
            return error;
        }
        YugoTerminalSettings value{};
        value.input = native.input;
        value.output = native.output;
        value.control = native.control;
        value.local = native.local;
        value.input_speed = native.input_speed;
        value.output_speed = native.output_speed;
        value.line = native.line;
        value.count = 19;
        value.platform = platform;
        for (unsigned i = 0; i < 19; ++i) {
            value.characters[i] = native.characters[i];
        }
        *output = value;
        return 0;
    }
    static int set(int64_t fd, const YugoTerminalSettings* value, int action) {
        if (fd < 0 || fd > INT32_MAX) {
            return 9;
        }
        if (!value || !valid_terminal_settings(*value) || value->platform == 1 || action < 0 ||
            action > 2) {
            return 22;
        }
        Settings native{};
        native.input = static_cast<uint32_t>(value->input);
        native.output = static_cast<uint32_t>(value->output);
        native.control = static_cast<uint32_t>(value->control);
        native.local = static_cast<uint32_t>(value->local);
        native.input_speed = static_cast<uint32_t>(value->input_speed);
        native.output_speed = static_cast<uint32_t>(value->output_speed);
        native.line = static_cast<uint8_t>(value->line);
        for (unsigned i = 0; i < 19; ++i) {
            native.characters[i] = value->characters[i];
        }
        return Platform::ioctl(
            fd, (value->platform == 2 ? 0x402c542bu : 0x5402u) + static_cast<unsigned>(action),
            &native);
    }
    static int size(int64_t fd, YugoTerminalSize* output) {
        if (fd < 0 || fd > INT32_MAX) {
            return 9;
        }
        if (!output) {
            return 22;
        }
        YugoTerminalSize value{};
        auto error = Platform::ioctl(fd, 0x5413, &value);
        if (!error) {
            *output = value;
        }
        return error;
    }
    static int is(int64_t fd) {
        YugoTerminalSettings value{};
        auto error = get(fd, &value);
        return error == 25 || error == 19 ? 0 : error ? -error : 1;
    }
};
}
#endif
