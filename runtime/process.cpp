#include "platform.h"

namespace {
using namespace yugo::rt;
struct Entry {
    const char* data;
    uint64_t size;
};
struct Snapshot {
    Entry* entries = nullptr;
    uint64_t count = 0;
    void* memory = nullptr;
};
Atomic<unsigned> initialized{0}; // 0 absent, 1 initializing, 2 ready
Snapshot arguments, environment;
bool capture(Snapshot& out, uint64_t count, const char* const* values) {
    constexpr uint64_t limit = 64 * 1024 * 1024;
    if (count > limit / sizeof(Entry) || (count && !values)) {
        return false;
    }
    uint64_t size = count * sizeof(Entry);
    for (uint64_t i = 0; i < count; ++i) {
        if (!values[i]) {
            return false;
        }
        for (uint64_t j = 0;; ++j) {
            if (size == limit) {
                return false;
            }
            ++size;
            if (!values[i][j]) {
                break;
            }
        }
    }
    auto memory = allocate(size, alignof(Entry));
    if (!memory) {
        return false;
    }
    auto entries = static_cast<Entry*>(memory);
    auto bytes = reinterpret_cast<char*>(entries + count);
    for (uint64_t i = 0; i < count; ++i) {
        entries[i] = {bytes, 0};
        while (values[i][entries[i].size]) {
            *bytes++ = values[i][entries[i].size++];
        }
        *bytes++ = 0;
    }
    out = {entries, count, memory};
    return true;
}
} // namespace
extern "C" {
#if defined(_WIN32)
// Never initialize Yugo under the loader lock. On explicit FreeLibrary,
// release the two image-local process buffers if an export initialized them.
int __stdcall _yugo_windows_dll_start(void*, uint32_t reason, void* reserved) {
    if (reason == 0 && !reserved) {
        yugo::rt::deallocate(arguments.memory);
        yugo::rt::deallocate(environment.memory);
    }
    return 1;
}
#endif
int32_t _yugo_rt_process_initialize(int32_t argc, const char* const* argv,
                                    const char* const* envp) {
    if (argc < 0) {
        return 22;
    }
    unsigned expected = 0;
    if (!initialized.compare_exchange_strong(expected, 1, yugo::rt::acquire)) {
        return expected == 2 ? 0 : 16; // EBUSY
    }
    uint64_t count = 0;
    if (envp) {
        while (count < 1048576 && envp[count]) {
            ++count;
        }
    }
    Snapshot args, env;
    if (count == 1048576 || !capture(args, static_cast<uint64_t>(argc), argv) ||
        !capture(env, count, envp)) {
        yugo::rt::deallocate(args.memory);
        yugo::rt::deallocate(env.memory);
        initialized.store(0, yugo::rt::release);
        return 12; // ENOMEM (including the bounded snapshot budget)
    }
    arguments = args;
    environment = env;
    initialized.store(2, yugo::rt::release);
    return 0;
}
int64_t _yugo_sys_process_count(int32_t env) {
    if (env != 0 && env != 1) {
        return -22;
    }
    if (initialized.load(yugo::rt::acquire) != 2) {
        return -1;
    }
    return static_cast<int64_t>((env ? environment : arguments).count);
}
int64_t _yugo_sys_process_bytes(int32_t env, int64_t index, void* output, int64_t capacity) {
    auto count = _yugo_sys_process_count(env);
    if (count < 0) {
        return count;
    }
    if (index < 0 || index >= count || capacity < 0) {
        return -22;
    }
    auto entry = (env ? environment : arguments).entries[index];
    if (!output) {
        return static_cast<int64_t>(entry.size);
    }
    if (static_cast<uint64_t>(capacity) < entry.size) {
        return -22;
    }
    yugo::rt::copy(output, entry.data, entry.size);
    return static_cast<int64_t>(entry.size);
}
}
