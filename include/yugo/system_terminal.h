#ifndef YUGO_SYSTEM_TERMINAL_H
#define YUGO_SYSTEM_TERMINAL_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct YugoTerminalSize {
    uint16_t rows, columns, x_pixels, y_pixels;
} YugoTerminalSize;
// Complete flag/control-character snapshot. Speeds are preserved even when the
// public API edits only cooked/raw behavior. Platform1 Darwin,2 Linux termios2,
// 3 Linux legacy termios. Reserved and unused character bytes must be zero.
typedef struct YugoTerminalSettings {
    uint64_t input, output, control, local, input_speed, output_speed;
    uint8_t characters[32];
    uint32_t line, count, platform, reserved;
} YugoTerminalSettings;
// Returns a CLOEXEC duplicate >=3 of standard descriptor0..2, or negative errno.
int64_t _yugo_sys_standard_file(int32_t stream);
// 0 nonterminal,1 terminal,negative errno (including invalid/closed descriptor).
int32_t _yugo_sys_terminal_is(int64_t descriptor);
int32_t _yugo_sys_terminal_size(int64_t descriptor, YugoTerminalSize* output);
int32_t _yugo_sys_terminal_get(int64_t descriptor, YugoTerminalSettings* output);
// action0 now,1 after drain,2 after drain and input flush. Does not retry EINTR.
int32_t _yugo_sys_terminal_set(int64_t descriptor, const YugoTerminalSettings* settings,
                               int32_t action);
#ifdef __cplusplus
}
static_assert(sizeof(YugoTerminalSize) == 8);
static_assert(sizeof(YugoTerminalSettings) == 96);
namespace yugo::system_detail {
inline bool valid_terminal_settings(const YugoTerminalSettings& value) {
    if (value.reserved || value.platform < 1 || value.platform > 3 ||
        value.count != (value.platform == 1 ? 20u : 19u) || value.line > 255) {
        return false;
    }
    if (value.platform == 1 && value.line) {
        return false;
    }
    if (value.platform != 1 &&
        (value.input > UINT32_MAX || value.output > UINT32_MAX || value.control > UINT32_MAX ||
         value.local > UINT32_MAX || value.input_speed > UINT32_MAX ||
         value.output_speed > UINT32_MAX)) {
        return false;
    }
    if (value.platform == 3 && (value.input_speed || value.output_speed)) {
        return false;
    }
    for (uint32_t i = value.count; i < 32; ++i) {
        if (value.characters[i]) {
            return false;
        }
    }
    return true;
}
}
#endif
#endif
