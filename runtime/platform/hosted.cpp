#include "../platform.h"
#include <cerrno>
#include <cstddef>
#include <cstdlib>
#include <cstring>
#include <pthread.h>

namespace yugo::rt {
void* allocate(uint64_t size, uint64_t alignment) {
    if (size > PTRDIFF_MAX || !alignment || alignment > PTRDIFF_MAX ||
        (alignment & (alignment - 1))) {
        return nullptr;
    }
    // malloc already aligns to max_align_t and is faster than posix_memalign. On 64-bit
    // targets Darwin's, glibc's and musl's malloc align every block to 16 bytes, more than
    // max_align_t on arm64 macOS (8), which storage blocks ask for.
#if defined(__LP64__) && (defined(__APPLE__) || defined(__linux__))
    constexpr uint64_t malloc_alignment = 16;
#else
    constexpr uint64_t malloc_alignment = alignof(std::max_align_t);
#endif
    if (alignment <= malloc_alignment) {
        return std::malloc(static_cast<size_t>(size ? size : 1));
    }
    void* result = nullptr;
    return posix_memalign(&result, static_cast<size_t>(alignment),
                          static_cast<size_t>(size ? size : 1))
               ? nullptr
               : result;
}
void deallocate(void* pointer) {
    std::free(pointer);
}
void zero(void* pointer, size_t size) {
    std::memset(pointer, 0, size);
}
void* allocate_zeroed(uint64_t size, uint64_t alignment) {
    if (size > PTRDIFF_MAX || !alignment || alignment > PTRDIFF_MAX ||
        (alignment & (alignment - 1))) {
        return nullptr;
    }
#if defined(__LP64__) && (defined(__APPLE__) || defined(__linux__))
    constexpr uint64_t calloc_alignment = 16;
#else
    constexpr uint64_t calloc_alignment = alignof(std::max_align_t);
#endif
    if (alignment <= calloc_alignment) {
        return std::calloc(1, static_cast<size_t>(size ? size : 1));
    }
    auto result = allocate(size, alignment);
    if (result) {
        zero(result, static_cast<size_t>(size));
    }
    return result;
}
unsigned char* context_block() {
    alignas(16) static thread_local unsigned char block[128];
    return block;
}
void copy(void* to, const void* from, size_t count) {
    std::memcpy(to, from, count);
}
void move(void* to, const void* from, size_t count) {
    std::memmove(to, from, count);
}
struct Mutex {
    pthread_mutex_t native;
};
Mutex* mutex_create() {
    auto result = static_cast<Mutex*>(allocate(sizeof(Mutex), alignof(Mutex)));
    if (!result) {
        return nullptr;
    }
    pthread_mutexattr_t attributes;
    if (pthread_mutexattr_init(&attributes)) {
        deallocate(result);
        return nullptr;
    }
    bool ready = !pthread_mutexattr_settype(&attributes, PTHREAD_MUTEX_ERRORCHECK) &&
                 !pthread_mutex_init(&result->native, &attributes);
    pthread_mutexattr_destroy(&attributes);
    if (!ready) {
        deallocate(result);
        return nullptr;
    }
    return result;
}
void mutex_destroy(Mutex* mutex) {
    if (pthread_mutex_destroy(&mutex->native)) {
        fail("Mutex destroyed with a live guard");
    }
    deallocate(mutex);
}
bool mutex_lock(Mutex* mutex, bool blocking) {
    int result =
        blocking ? pthread_mutex_lock(&mutex->native) : pthread_mutex_trylock(&mutex->native);
    if (!result) {
        return true;
    }
    if (result == EBUSY || result == EDEADLK) {
        return false;
    }
    fail("Mutex lock failed");
}
void mutex_unlock(Mutex* mutex) {
    if (pthread_mutex_unlock(&mutex->native)) {
        fail("invalid Mutex guard release");
    }
}
}
