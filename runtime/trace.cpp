#include "trace.h"
#include "report.h"

namespace yugo::rt {
namespace {
constexpr unsigned ring_slots = 256;
constexpr uint64_t ring_capacity = uint64_t{1} << 15;
enum : uint32_t { enter_event, exit_event, mark_event };
struct Event {
    uint64_t time;
    const char* text; // NUL-terminated for functions; `size` bytes for marks.
    uint32_t size, kind;
};
struct Ring {
    Atomic<uint64_t> key{0}; // Thread register value | 1; zero marks a free slot.
    Atomic<uint64_t> written{0};
    Atomic<Event*> events{nullptr};
    uint32_t number = 0;
};
Ring rings[ring_slots];
Atomic<uint32_t> state{0}; // 0 unconfigured, 1 recording, 2 off
Atomic<uint32_t> threads{0}, finished{0}, full{0};
char path[1024];

// The architectural thread register: unique per live thread. Darwin keeps the CPU
// number in its low bits; the libc-free Linux runtime sets it for every thread.
inline uint64_t thread_key() {
    uint64_t value = 0;
#if defined(__x86_64__) || defined(__i386__)
    return reinterpret_cast<uintptr_t>(context_block()) | 1;
#elif defined(__APPLE__)
    __asm__ volatile("mrs %0, tpidrro_el0" : "=r"(value));
    value &= ~uint64_t{7};
#else
    __asm__ volatile("mrs %0, tpidr_el0" : "=r"(value));
#endif
    return value | 1;
}
// Timestamps: the virtual counter on Linux (readable at EL0, as the vDSO uses it);
// Darwin does not expose a usable counter to user code, so its platform layer
// supplies a nanosecond clock (a commpage read, no system call).
#if defined(__x86_64__) || defined(__i386__)
inline uint64_t ticks() {
    return static_cast<uint64_t>(_yugo_rt_monotonic_nanoseconds());
}
inline uint64_t frequency() {
    return 1000000000;
}
#elif defined(__APPLE__)
inline uint64_t ticks() {
    return platform_trace_clock();
}
inline uint64_t frequency() {
    return 1000000000;
}
#else
inline uint64_t ticks() {
    uint64_t value;
    __asm__ volatile("isb; mrs %0, cntvct_el0" : "=r"(value)::"memory");
    return value;
}
inline uint64_t frequency() {
    uint64_t value;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(value));
    return value ? value : 1;
}
#endif
uint64_t start_ticks = 0;

bool recording() {
    auto current = state.load(acquire);
    if (current) [[likely]] {
        return current == 1;
    }
    char value[sizeof path];
    bool configured = environment("YUGO_TRACE", value, sizeof value) && value[0];
    // One thread configures (state 3 meanwhile); racing threads skip those events.
    uint32_t expected = 0;
    if (!state.compare_exchange_strong(expected, 3, acq_rel)) {
        return false;
    }
    if (configured) {
        copy(path, value, sizeof path);
        start_ticks = ticks();
    }
    state.store(configured ? 1 : 2, release);
    return configured;
}
Ring* ring() {
    auto key = thread_key();
    auto slot = static_cast<unsigned>((key >> 4) * 0x9e3779b97f4a7c15ull >> 56);
    for (unsigned probe = 0; probe < ring_slots; ++probe) {
        auto& ring = rings[(slot + probe) % ring_slots];
        auto current = ring.key.load(acquire);
        if (current == key) {
            return ring.events.load(acquire) ? &ring : nullptr;
        }
        if (!current) {
            uint64_t expected = 0;
            if (ring.key.compare_exchange_strong(expected, key, acq_rel)) {
                ring.number = threads.fetch_add(1, relaxed);
                ring.events.store(
                    static_cast<Event*>(allocate(ring_capacity * sizeof(Event), alignof(Event))),
                    release);
                return ring.events.load(acquire) ? &ring : nullptr;
            }
            if (expected == key) {
                return ring.events.load(acquire) ? &ring : nullptr;
            }
        }
    }
    full.store(1, relaxed);
    return nullptr;
}
void record(uint32_t kind, const char* text, uint32_t size) {
    if (!recording() || finished.load(relaxed)) {
        return;
    }
    auto* current = ring();
    if (!current) {
        return;
    }
    auto index = current->written.load(relaxed);
    current->events.load(relaxed)[index % ring_capacity] = {ticks(), text, size, kind};
    current->written.store(index + 1, release);
}
} // namespace

Counters counters;
void trace_counters(Writer& out) {
#if defined(YUGO_INSTRUMENTED) && YUGO_INSTRUMENTED
    struct Entry {
        const char* name;
        Atomic<uint64_t>& value;
    };
    Entry entries[] = {{"allocations", counters.allocations},
                       {"deallocations", counters.deallocations},
                       {"allocatedBytes", counters.allocated_bytes},
                       {"sharedRetains", counters.shared_retains},
                       {"sharedReleases", counters.shared_releases},
                       {"weakRetains", counters.weak_retains},
                       {"weakReleases", counters.weak_releases},
                       {"threads", counters.threads},
                       {"lockAcquisitions", counters.lock_acquisitions},
                       {"lockContentions", counters.lock_contentions},
                       {"waits", counters.waits}};
    for (auto& entry : entries) {
        out.text("{\"event\":\"counter\",\"name\":\"");
        out.text(entry.name);
        out.text("\",\"value\":");
        out.number(entry.value.load(relaxed));
        out.text("}\n");
    }
    auto live = counters.allocations.load(relaxed) - counters.deallocations.load(relaxed);
    if (live) {
        out.text("{\"event\":\"leaks\",\"code\":\"R0008\",\"live\":");
        out.number(live);
        out.text("}\n");
    }
#else
    (void)out;
#endif
}

void trace_finish(const char* reason, int64_t code, const char* message, uint64_t message_size) {
#if defined(YUGO_INSTRUMENTED) && YUGO_INSTRUMENTED
    recording(); // Counters are reported even when no event was recorded.
#endif
    if (state.load(acquire) != 1 || finished.exchange(1, acq_rel)) {
        return;
    }
    auto fd = _yugo_sys_open(path, 2);
    if (fd < 0) {
        return;
    }
    static char buffer[64 * 1024];
    Writer out{buffer, sizeof buffer};
    auto drain = [&] {
        flush(fd, out);
        out.size = 0;
    };
    auto hz = frequency();
    auto nanoseconds = [&](uint64_t time) {
        auto elapsed = time - start_ticks;
        return elapsed / hz * 1000000000 + elapsed % hz * 1000000000 / hz;
    };
    out.text("{\"event\":\"begin\",\"kind\":\"yugo.trace\",\"schemaVersion\":1,"
             "\"clock\":\"ns\",\"target\":\"native\"}\n");
    uint64_t dropped = 0;
    for (auto& ring : rings) {
        auto* events = ring.events.load(acquire);
        if (!ring.key.load(acquire) || !events) {
            continue;
        }
        auto written = ring.written.load(acquire);
        auto first = written > ring_capacity ? written - ring_capacity : 0;
        dropped += first;
        for (auto i = first; i < written; ++i) {
            const auto& event = events[i % ring_capacity];
            out.text(event.kind == enter_event  ? "{\"event\":\"enter\",\"function\":\""
                     : event.kind == exit_event ? "{\"event\":\"exit\",\"function\":\""
                                                : "{\"event\":\"mark\",\"name\":\"");
            uint64_t length = event.size;
            if (event.kind != mark_event) {
                while (event.text[length] && length < 4096) {
                    ++length;
                }
            }
            out.escaped(event.text, length);
            out.text("\",\"thread\":");
            out.number(ring.number);
            out.text(",\"time\":");
            out.number(nanoseconds(event.time));
            out.text("}\n");
            if (out.size > sizeof buffer - 8192) {
                drain();
            }
        }
    }
    trace_counters(out);
    if (dropped || full.load(relaxed)) {
        out.text("{\"event\":\"truncated\",\"dropped\":");
        out.number(dropped);
        out.text(full.load(relaxed) ? ",\"threadsOmitted\":true}\n" : "}\n");
    }
    out.text("{\"event\":\"end\",\"reason\":\"");
    out.text(reason);
    out.text("\",\"exitCode\":");
    if (code < 0) {
        out.text("-");
        out.number(static_cast<uint64_t>(-code));
    } else {
        out.number(static_cast<uint64_t>(code));
    }
    if (message) {
        out.text(",\"message\":\"");
        out.escaped(message, message_size);
        out.text("\"");
    }
    out.text(",\"time\":");
    out.number(nanoseconds(ticks()));
    out.text("}\n");
    drain();
    _yugo_sys_close(fd);
}
} // namespace yugo::rt

extern "C" {
void _yugo_rt_trace_enter(const char* function) {
    yugo::rt::record(yugo::rt::enter_event, function, 0);
}
void _yugo_rt_trace_exit(const char* function) {
    yugo::rt::record(yugo::rt::exit_event, function, 0);
}
void _yugo_rt_trace_finish(int32_t code) {
    yugo::rt::recording();
    yugo::rt::trace_finish("exit", code, nullptr, 0);
}
void _yugo_sys_trace_mark(const char* text, uint64_t size) {
    yugo::rt::record(yugo::rt::mark_event, text, static_cast<uint32_t>(size < 4096 ? size : 4096));
}
}
