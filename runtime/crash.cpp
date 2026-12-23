#include "crash.h"
#include "report.h"
#include "trace.h"

namespace yugo::rt {
namespace {
constexpr unsigned frame_limit = 64;
constexpr uint64_t record_limit = 64 * 1024;
bool backtrace_enabled = false;
char report_path[1024];
Atomic<unsigned> reporting{0};

// Frame records are {previous frame, return address}. Return addresses lose any
// pointer-authentication bits; the chain must grow upward and stay nearby.
uint64_t code_address(uint64_t address) {
#if defined(__aarch64__)
    return address & ((uint64_t{1} << 48) - 1);
#else
    return address;
#endif
}
unsigned walk(uint64_t fp, uint64_t* frames, unsigned limit) {
#if defined(_WIN32)
    // RBP may point into a Win64 stack frame, not at a frame record.
    fp = 0;
#endif
    unsigned count = 0;
    while (count < limit && fp && (fp & (sizeof(void*) == 4 ? 3 : 15)) == 0) {
        auto record = reinterpret_cast<const uintptr_t*>(fp);
        auto next = record[0];
        auto ret = code_address(record[1]);
        if (!ret) {
            break;
        }
        frames[count++] = ret;
        if (next <= fp || next - fp > (uint64_t{1} << 24)) {
            break;
        }
        fp = next;
    }
    return count;
}
} // namespace

void crash_report(const CrashSite& site, uint64_t pc, uint64_t fp) {
    if (!backtrace_enabled && !report_path[0]) {
        return;
    }
    // Only the first failing thread reports; later failures are part of the same exit.
    if (reporting.exchange(1, acq_rel)) {
        return;
    }
    uint64_t frames[frame_limit + 1];
    unsigned count = 0;
    if (pc) {
        frames[count++] = code_address(pc);
    }
    count += walk(fp, frames + count, frame_limit - count);
    Image image;
    platform_image(image);
    static char buffer[record_limit];
    if (backtrace_enabled) {
        Writer out{buffer, sizeof buffer};
        out.text("note: backtrace (symbolize with `yugoc --symbolize`):\n");
        for (unsigned i = 0; i < count; ++i) {
            out.text("  #");
            out.number(i);
            out.text(" ");
            out.hex(frames[i], 16);
            out.text(i == 0 && pc ? " fault\n" : "\n");
        }
        out.text("note: image ");
        out.text(image.path ? image.path : "<unknown>");
        out.text(" slide ");
        out.hex(image.slide);
        out.text("\n");
        flush(2, out);
    }
    if (!report_path[0]) {
        return;
    }
    Writer json{buffer, sizeof buffer - 64};
    json.text("{\"schemaVersion\":1,\"kind\":\"yugo.crash\",\"code\":\"");
    json.text(site.code);
    json.text("\",\"message\":\"");
    json.escaped(site.message, site.message_size);
    json.text("\",\"location\":");
    if (site.file) {
        json.text("{\"file\":\"");
        uint64_t length = 0;
        while (site.file[length] && length < 4096) {
            ++length;
        }
        json.escaped(site.file, length);
        json.text("\",\"line\":");
        json.number(site.line);
        json.text(",\"column\":");
        json.number(site.column);
        json.text("}");
    } else {
        json.text("null");
    }
    json.text(",\"signal\":");
    if (site.signal) {
        json.text("{\"name\":\"");
        json.text(site.signal);
        json.text("\",\"number\":");
        json.number(static_cast<uint64_t>(site.signal_number));
        json.text(",\"faultAddress\":\"");
        json.hex(site.fault);
        json.text("\"}");
    } else {
        json.text("null");
    }
    json.text(",\"thread\":");
    json.number(platform_thread_id());
    json.text(",\"image\":{\"path\":");
    if (image.path) {
        json.text("\"");
        uint64_t length = 0;
        while (image.path[length] && length < 4096) {
            ++length;
        }
        json.escaped(image.path, length);
        json.text("\"");
    } else {
        json.text("null");
    }
    json.text(",\"slide\":\"");
    json.hex(image.slide);
    json.text("\",\"identity\":\"");
    static constexpr char alphabet[] = "0123456789abcdef";
    for (unsigned i = 0; i < image.uuid_size; ++i) {
        char pair[2] = {alphabet[image.uuid[i] >> 4], alphabet[image.uuid[i] & 15]};
        json.bytes(pair, 2);
    }
    json.text("\"},\"frames\":[");
    for (unsigned i = 0; i < count; ++i) {
        json.text(i ? ",{\"pc\":\"" : "{\"pc\":\"");
        json.hex(frames[i]);
        json.text(i == 0 && pc ? "\",\"kind\":\"fault\"}" : "\",\"kind\":\"return\"}");
    }
    // The reserved tail always closes the document, even after truncation.
    json.capacity = sizeof buffer;
    json.text(json.truncated ? "],\"truncated\":true}\n" : "],\"truncated\":false}\n");
    auto fd = _yugo_sys_open(report_path, 2);
    if (fd >= 0) {
        flush(fd, json);
        _yugo_sys_close(fd);
    }
}

void crash_fatal(const char* signal, int number, bool memory_fault, uint64_t fault, uint64_t pc,
                 uint64_t fp, uint64_t sp) {
    constexpr uint64_t window = 256 * 1024;
    bool overflow = memory_fault && fault + window >= sp && fault <= sp + window;
    static char buffer[256];
    Writer line{buffer, sizeof buffer};
    line.text("<native>:0:0: runtime error[");
    line.text(overflow ? "R0003]: " : "R0002]: ");
    auto message = line.data + line.size;
    if (overflow) {
        line.text("stack overflow");
    } else {
        line.text("fatal signal ");
        line.text(signal);
        if (memory_fault) {
            line.text(" at address ");
            line.hex(fault);
        }
    }
    auto message_size = static_cast<uint64_t>(line.data + line.size - message);
    line.text("\n");
    flush(2, line);
    CrashSite site;
    site.code = overflow ? "R0003" : "R0002";
    site.message = message;
    site.message_size = message_size;
    site.signal = signal;
    site.signal_number = number;
    site.fault = fault;
    crash_report(site, pc, fp);
    trace_finish("signal", 128 + number, message, message_size);
}
} // namespace yugo::rt

extern "C" {
void _yugo_rt_crash_initialize() {
    using namespace yugo::rt;
    static Atomic<unsigned> once{0};
    if (once.exchange(1, acq_rel)) {
        return;
    }
    char value[sizeof report_path];
    if (environment("YUGO_BACKTRACE", value, sizeof value)) {
        backtrace_enabled = value[0] && !(value[0] == '0' && !value[1]);
    }
    if (environment("YUGO_CRASH_REPORT", value, sizeof value)) {
        copy(report_path, value, sizeof report_path);
    }
    platform_install_fatal_handlers();
    // The main thread's alternate stack lives for the whole process.
    platform_alternate_stack();
}
__attribute__((noinline, used)) void _yugo_sys_debug_break() {
    __asm__ volatile("" ::: "memory");
}
}
