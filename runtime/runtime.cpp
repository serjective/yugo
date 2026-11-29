#include "crash.h"
#include "platform.h"
#include "trace.h"
#include "yugo/float_text.h"
#include "yugo/unicode.h"

namespace {
void print_bytes(int fd, const char* value, uint64_t size) {
    while (size) {
        auto written = _yugo_sys_write(fd, value, static_cast<int64_t>(size));
        if (written <= 0) {
            return;
        }
        value += written;
        size -= static_cast<uint64_t>(written);
    }
}
uint64_t length(const char* text) {
    uint64_t size = 0;
    while (size < 65536 && text[size]) {
        ++size;
    }
    return size;
}
unsigned unsigned_number(uint64_t value, char* output) {
    char reverse[20];
    unsigned count = 0;
    do {
        reverse[count++] = static_cast<char>('0' + value % 10);
        value /= 10;
    } while (value);
    for (unsigned i = 0; i < count; ++i) {
        output[i] = reverse[count - i - 1];
    }
    return count;
}
void trap_prefix(const char* file, uint32_t line, uint32_t column) {
    print_bytes(2, file, length(file));
    char bytes[32];
    bytes[0] = ':';
    unsigned count = 1 + unsigned_number(line, bytes + 1);
    bytes[count++] = ':';
    count += unsigned_number(column, bytes + count);
    print_bytes(2, bytes, count);
    constexpr char prefix[] = ": runtime error[R0001]: ";
    print_bytes(2, prefix, sizeof(prefix) - 1);
}
// Frame zero of every report is the trapping code: the walk starts in this
// function's caller, identified by the frame pointer of the calling trap entry.
void report_trap(const char* file, uint32_t line, uint32_t column, const char* message,
                 uint64_t size, uint64_t fp) {
    yugo::rt::CrashSite site;
    site.file = file;
    site.line = line;
    site.column = column;
    site.message = message;
    site.message_size = size;
    yugo::rt::crash_report(site, 0, fp);
    yugo::rt::trace_finish("trap", 101, message, size);
}
}
namespace yugo::rt {
[[noreturn]] void fail(const char* message) {
    trap_prefix("<runtime>", 0, 0);
    print_bytes(2, message, length(message));
    print_bytes(2, "\n", 1);
    report_trap(nullptr, 0, 0, message, length(message),
                reinterpret_cast<uint64_t>(__builtin_frame_address(0)));
    _yugo_sys_exit(101);
    __builtin_unreachable();
}
}
extern "C" {
void* _yugo_rt_context() {
    return yugo::rt::context_block();
}
uint8_t _yugo_rt_context_installed = 0;
void _yugo_rt_console_write(int64_t stream, const char* bytes, int64_t count) {
    if (count > 0) {
        print_bytes(stream == 2 ? 2 : 1, bytes, static_cast<uint64_t>(count));
    }
}
uint64_t _yugo_rt_collection_random_word() {
    uint64_t result;
    if (_yugo_sys_random(&result, sizeof(result))) {
        yugo::rt::fail("OS entropy unavailable");
    }
    return result;
}
void _yugo_rt_print_i64(int64_t value) {
    char bytes[32];
    unsigned count = 0;
    uint64_t magnitude = static_cast<uint64_t>(value);
    if (value < 0) {
        bytes[count++] = '-';
        magnitude = uint64_t(0) - magnitude;
    }
    count += unsigned_number(magnitude, bytes + count);
    bytes[count++] = '\n';
    print_bytes(1, bytes, count);
}
void _yugo_rt_print_u64(uint64_t value) {
    char bytes[32];
    unsigned count = unsigned_number(value, bytes);
    bytes[count++] = '\n';
    print_bytes(1, bytes, count);
}
void _yugo_rt_print_f64(double value) {
    char bytes[128];
    unsigned count = yugo::rt::format_f64(value, bytes);
    bytes[count++] = '\n';
    print_bytes(1, bytes, count);
}
void _yugo_rt_print_float(uint64_t bits, uint32_t width) {
    char bytes[64];
    unsigned count = yugo::float_text::format(bits, width, bytes);
    bytes[count++] = '\n';
    print_bytes(1, bytes, count);
}
void _yugo_rt_print_bool(uint8_t value) {
    print_bytes(1, value ? "true\n" : "false\n", value ? 5 : 6);
}
void _yugo_rt_print_string(const char* value, uint64_t size) {
    print_bytes(1, value, size);
    print_bytes(1, "\n", 1);
}
void _yugo_rt_print_char(uint32_t value) {
    char bytes[5];
    auto count = yugo::encode_utf8_scalar(value, bytes);
    bytes[count++] = '\n';
    print_bytes(1, bytes, count);
}
[[noreturn]] void _yugo_rt_trap(const char* file, uint32_t line, uint32_t column,
                                const char* message) {
    trap_prefix(file, line, column);
    print_bytes(2, message, length(message));
    print_bytes(2, "\n", 1);
    report_trap(file, line, column, message, length(message),
                reinterpret_cast<uint64_t>(__builtin_frame_address(0)));
    _yugo_sys_exit(101);
    __builtin_unreachable();
}
// A failed `assert(a <op> b)`: `kind` is 0 signed, 1 unsigned, 2 Bool, 3 Char,
// 4 binary64 bits (binary32 operands are widened by the compiler).
// `suffix` follows the operands: the GPU runtime names the trapping thread there.
[[noreturn]] void _yugo_rt_assert_failed_at(const char* file, uint32_t line, uint32_t column,
                                            const char* condition, uint32_t kind, uint64_t left,
                                            uint64_t right, const char* suffix) {
    static char buffer[512];
    uint64_t size = 0;
    auto append = [&](const char* text, uint64_t count) {
        count = count < sizeof buffer - size ? count : sizeof buffer - size;
        yugo::rt::copy(buffer + size, text, count);
        size += count;
    };
    auto value = [&](uint64_t bits) {
        char digits[128];
        unsigned count = 0;
        if (kind == 2) {
            append(bits ? "true" : "false", bits ? 4 : 5);
            return;
        }
        if (kind == 3) {
            char bytes[4];
            auto length = yugo::encode_utf8_scalar(static_cast<uint32_t>(bits), bytes);
            append("'", 1);
            append(bytes, length);
            append("'", 1);
            return;
        }
        if (kind == 4) {
            double number;
            __builtin_memcpy(&number, &bits, sizeof number);
            count = yugo::rt::format_f64(number, digits);
            append(digits, count);
            return;
        }
        if (kind == 0 && static_cast<int64_t>(bits) < 0) {
            append("-", 1);
            bits = ~bits + 1;
        }
        count = unsigned_number(bits, digits);
        append(digits, count);
    };
    constexpr char prefix[] = "assertion failed: ";
    append(prefix, sizeof prefix - 1);
    append(condition, length(condition));
    append(" (left: ", 8);
    value(left);
    append(", right: ", 9);
    value(right);
    append(")", 1);
    append(suffix, length(suffix));
    trap_prefix(file, line, column);
    print_bytes(2, buffer, size);
    print_bytes(2, "\n", 1);
    report_trap(file, line, column, buffer, size,
                reinterpret_cast<uint64_t>(__builtin_frame_address(0)));
    _yugo_sys_exit(101);
    __builtin_unreachable();
}
[[noreturn]] void _yugo_rt_assert_failed(const char* file, uint32_t line, uint32_t column,
                                         const char* condition, uint32_t kind, uint64_t left,
                                         uint64_t right) {
    _yugo_rt_assert_failed_at(file, line, column, condition, kind, left, right, "");
}
[[noreturn]] void _yugo_rt_trap_string(const char* file, uint32_t line, uint32_t column,
                                       const char* message, uint64_t size) {
    trap_prefix(file, line, column);
    print_bytes(2, message, size);
    print_bytes(2, "\n", 1);
    report_trap(file, line, column, message, size,
                reinterpret_cast<uint64_t>(__builtin_frame_address(0)));
    _yugo_sys_exit(101);
    __builtin_unreachable();
}
}
