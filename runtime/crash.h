#ifndef YUGO_RUNTIME_CRASH_H
#define YUGO_RUNTIME_CRASH_H
#include "platform.h"

namespace yugo::rt {
struct CrashSite {
    const char* code = "R0001"; // R0001 trap, R0002 fatal signal, R0003 stack overflow
    const char* file = nullptr;
    uint32_t line = 0, column = 0;
    const char* message = "";
    uint64_t message_size = 0;
    const char* signal = nullptr;
    int signal_number = 0;
    uint64_t fault = 0;
};
void crash_report(const CrashSite& site, uint64_t pc, uint64_t fp);
// Called by platform fatal-signal handlers on their alternate stack; the handler
// then returns and the reset default disposition ends the process.
void crash_fatal(const char* signal, int number, bool memory_fault, uint64_t fault, uint64_t pc,
                 uint64_t fp, uint64_t sp);

struct Image {
    const char* path = nullptr;
    uint64_t slide = 0;
    uint8_t uuid[20] = {};
    unsigned uuid_size = 0; // 16 for a Mach-O UUID, up to 20 for an ELF build ID.
};
void platform_image(Image& image);
void platform_install_fatal_handlers();
// Registers an alternate signal stack for the calling thread unless one is already
// installed (by a sanitizer or an embedder); the token (null if none) releases it.
void* platform_alternate_stack();
void platform_release_alternate_stack(void* token);
uint64_t platform_thread_id();
struct AlternateStack {
    void* token = platform_alternate_stack();
    ~AlternateStack() {
        platform_release_alternate_stack(token);
    }
};
}
extern "C" {
void _yugo_rt_crash_initialize(void);
void _yugo_sys_debug_break(void);
}
#endif
