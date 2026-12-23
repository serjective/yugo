#include "../crash.h"
#include "windows_abi.h"

using namespace yugo::rt;
using namespace yugo::rt::win;

namespace {
using Constructor = void (*)();
#pragma section(".CRT$XCA", read)
#pragma section(".CRT$XCZ", read)
__declspec(allocate(".CRT$XCA")) Constructor first[] = {nullptr};
__declspec(allocate(".CRT$XCZ")) Constructor last[] = {nullptr};

// The PE loader provides a zeroed per-image TLS block, including for threads
// already running when a DLL is loaded. No callbacks or heap allocation.
#pragma section(".tls", read, write)
#pragma section(".tls$ZZZ", read, write)
__declspec(allocate(".tls")) char tls_start;
__declspec(allocate(".tls$ZZZ")) char tls_end;
alignas(16) __declspec(thread) unsigned char slots[128];
struct TlsDirectory {
    char* start;
    char* end;
    Word* index;
    void** callbacks;
    Word zero_fill;
    Word characteristics;
};
void* callbacks[] = {nullptr};

// Bound the temporary UTF-8 vector to the process snapshot's byte budget.
struct Strings {
    char** entries = nullptr;
    ~Strings() {
        deallocate(entries);
    }
    void convert(wchar_t** argv, wchar_t* block, int count) {
        constexpr size_t limit = 64 * 1024 * 1024;
        if (count < 0 || count >= 1048576) {
            fail("too many Windows process entries");
        }
        size_t bytes = (count + 1) * sizeof(char*);
        auto current = block;
        for (int i = 0; i < count; ++i) {
            auto value = argv ? argv[i] : current;
            int length = WideCharToMultiByte(65001, 0, value, -1, nullptr, 0, nullptr, nullptr);
            if (!length || size_t(length) > limit - bytes) {
                fail("Windows process snapshot exceeds its size limit");
            }
            bytes += length;
            if (!argv) {
                while (*current++) {
                }
            }
        }
        entries = static_cast<char**>(allocate(bytes, alignof(char*)));
        if (!entries) {
            fail("cannot allocate Windows process snapshot");
        }
        auto output = reinterpret_cast<char*>(entries + count + 1);
        auto end = reinterpret_cast<char*>(entries) + bytes;
        for (int i = 0; i < count; ++i) {
            auto value = argv ? argv[i] : block;
            entries[i] = output;
            int length = WideCharToMultiByte(65001, 0, value, -1, output, int(end - output),
                                             nullptr, nullptr);
            if (!length) {
                fail("Windows process string conversion failed");
            }
            output += length;
            if (!argv) {
                while (*block++) {
                }
            }
        }
        entries[count] = nullptr;
    }
};
int snapshot(Strings& arguments, Strings& environment) {
    int argc = 0;
    auto argv = CommandLineToArgvW(GetCommandLineW(), &argc);
    auto block = GetEnvironmentStringsW();
    if (!argv || !block) {
        fail("Windows process arguments or environment unavailable");
    }
    int variables = 0;
    for (auto p = block; *p && variables < 1048576; ++variables) {
        while (*p++) {
        }
    }
    arguments.convert(argv, nullptr, argc);
    environment.convert(nullptr, block, variables);
    LocalFree(argv);
    FreeEnvironmentStringsW(block);
    if (_yugo_rt_process_initialize(argc, arguments.entries, environment.entries)) {
        fail("Windows process snapshot initialization failed");
    }
    return argc;
}
Atomic<uint32_t> state{0};
Atomic<Word> owner{0};
int initialize(Strings& arguments, Strings& environment) {
    owner.store(GetCurrentThreadId(), release);
    int argc = snapshot(arguments, environment);
    _yugo_rt_crash_initialize();
    for (auto address = uintptr_t(first) + sizeof(Constructor); address < uintptr_t(last);
         address += sizeof(Constructor)) {
        if (auto init = *reinterpret_cast<Constructor*>(address)) {
            init();
        }
    }
    state.store(2, release);
    _yugo_rt_wake(state.address(), 1);
    return argc;
}
} // namespace
unsigned char* yugo::rt::context_block() {
    return slots;
}
extern "C" {
Word _tls_index;
extern const TlsDirectory _tls_used = {&tls_start, &tls_end, &_tls_index, callbacks, 0, 0};
#ifdef _WIN64
#pragma comment(linker, "/include:_tls_used")
#else
#pragma comment(linker, "/include:__tls_used")
#endif

void _yugo_rt_windows_initialize() {
    // The first EXE startup or exported call owns initialization. An initializer
    // may itself call an export on the same thread.
    if (state.load(acquire) == 2) {
        return;
    }
    uint32_t expected = 0;
    if (!state.compare_exchange_strong(expected, 1, acq_rel)) {
        if (owner.load(acquire) == GetCurrentThreadId()) {
            return;
        }
        while (state.load(acquire) != 2) {
            _yugo_rt_wait(state.address(), 1, -1);
        }
        return;
    }
    Strings arguments, environment;
    initialize(arguments, environment);
}

// The EXE is entered once, before any user code. Keep writable argument
// buffers alive for native C main, separate from Yugo's immutable snapshot.
int _yugo_rt_windows_run(int (*entry)(int, char**, char**)) {
    state.store(1, release);
    Strings arguments, environment;
    int argc = initialize(arguments, environment);
    return entry(argc, arguments.entries, environment.entries);
}
}
