#ifndef YUGO_RUNTIME_TRACE_H
#define YUGO_RUNTIME_TRACE_H
#include "platform.h"

namespace yugo::rt {
struct Writer;
// Must remain async-signal-safe and allocation-free: fatal handlers call this.
void trace_finish(const char* reason, int64_t code, const char* message, uint64_t message_size);
uint64_t platform_trace_clock();
// Appends runtime counter events (instrumented runtime flavor only).
void trace_counters(Writer& out);
struct Counters {
    Atomic<uint64_t> allocations, deallocations, allocated_bytes;
    Atomic<uint64_t> shared_retains, shared_releases, weak_retains, weak_releases;
    Atomic<uint64_t> threads, lock_acquisitions, lock_contentions, waits;
};
extern Counters counters;
} // namespace yugo::rt
#if defined(YUGO_INSTRUMENTED) && YUGO_INSTRUMENTED
#define YUGO_COUNT(field, amount)                                                                  \
    ::yugo::rt::counters.field.fetch_add((amount), ::yugo::rt::relaxed)
#else
#define YUGO_COUNT(field, amount) ((void)0)
#endif
extern "C" {
void _yugo_rt_trace_enter(const char* function);
void _yugo_rt_trace_exit(const char* function);
void _yugo_rt_trace_finish(int32_t code);
// `debug.trace(StaticString)`: an instant event with a static label.
void _yugo_sys_trace_mark(const char* text, uint64_t size);
}
#endif
