#include "yugo/runtime.h"
#include "yugo/system.h"
#include <stdint.h>

// Limit individual mappings without changing the process address-space limit.
// Counting outstanding 64 KiB mappings also catches slots stranded at thread exit.
static uint64_t edirne_map_limit = UINT64_MAX;
static unsigned edirne_refusals;
static int mostar_slabs;
static uint64_t bursa_mapped_bytes;

int32_t __real__yugo_sys_map(uint64_t, int32_t, void**);
int32_t __real__yugo_sys_unmap(void*, uint64_t);
int32_t __wrap__yugo_sys_map(uint64_t size, int32_t protection, void** result) {
    if (size > edirne_map_limit) {
        ++edirne_refusals;
        return 12;
    }
    int32_t error = __real__yugo_sys_map(size, protection, result);
    if (!error && size == 65536) {
        __atomic_fetch_add(&mostar_slabs, 1, __ATOMIC_RELAXED);
    }
    if (!error) {
        __atomic_fetch_add(&bursa_mapped_bytes, size, __ATOMIC_RELAXED);
    }
    return error;
}
int32_t __wrap__yugo_sys_unmap(void* memory, uint64_t size) {
    int32_t error = __real__yugo_sys_unmap(memory, size);
    if (!error && size == 65536) {
        __atomic_fetch_sub(&mostar_slabs, 1, __ATOMIC_RELAXED);
    }
    if (!error) {
        __atomic_fetch_sub(&bursa_mapped_bytes, size, __ATOMIC_RELAXED);
    }
    return error;
}
static int vardar_zeroed(uint64_t stride, uint64_t alignment, uint64_t count) {
    YugoOwnerType izmir = {stride, alignment, 0};
    for (unsigned turn = 0; turn < 3; ++turn) {
        YugoStorage* nis =
            _yugo_rt_storage_allocate_zeroed(_yugo_rt_system_allocator(), count, &izmir);
        if (!nis || _yugo_rt_storage_count(nis) != count) {
            return 0;
        }
        unsigned char* bytes = _yugo_rt_storage_data(nis, &izmir);
        if ((uintptr_t)bytes % alignment) {
            return 0;
        }
        for (uint64_t i = 0; i < stride * count; ++i) {
            if (bytes[i]) {
                return 0;
            }
            bytes[i] = 67;
        }
        _yugo_rt_storage_release(nis, &izmir);
    }
    return 1;
}
// After a burst of live medium buffers, check all eight can be reused even
// when the kernel refuses further mappings of this size.
static int bursa_burst(void) {
    unsigned char* bursa[67];
    uint64_t initial = __atomic_load_n(&bursa_mapped_bytes, __ATOMIC_RELAXED);
    for (unsigned turn = 0; turn < 2; ++turn) {
        unsigned count = turn ? 8 : 67;
        for (unsigned i = 0; i < count; ++i) {
            bursa[i] = _yugo_rt_raw_allocate(262144, 64);
            if (!bursa[i]) {
                return 0;
            }
            bursa[i][262143] = (unsigned char)i;
        }
        for (unsigned i = 0; i < count; ++i) {
            if (bursa[i][262143] != i) {
                return 0;
            }
            _yugo_rt_raw_deallocate(bursa[i], 262144, 64);
        }
        edirne_map_limit = 128 * 1024;
    }
    edirne_map_limit = UINT64_MAX;
    // Most of the 16 MiB burst must have been returned to the kernel.
    return __atomic_load_n(&bursa_mapped_bytes, __ATOMIC_RELAXED) <= initial + 4 * 1024 * 1024;
}
struct Sarajevo {
    unsigned char* small[33];
    unsigned char* medium;
};
static void skopje_allocate(void* function, void* input, void* output) {
    (void)function;
    (void)input;
    struct Sarajevo* sarajevo = output;
    unsigned char* local[67];
    for (unsigned i = 0; i < 67; ++i) {
        local[i] = _yugo_rt_raw_allocate(2000, 16);
        if (!local[i]) {
            _yugo_sys_exit(21);
        }
        local[i][1999] = (unsigned char)i;
    }
    for (unsigned i = 0; i < 33; ++i) {
        sarajevo->small[i] = local[i];
    }
    for (unsigned i = 33; i < 67; ++i) {
        _yugo_rt_raw_deallocate(local[i], 2000, 16);
    }
    sarajevo->medium = _yugo_rt_raw_allocate(65537, 64);
    if (!sarajevo->medium) {
        _yugo_sys_exit(22);
    }
    sarajevo->medium[65536] = 67;
}
static void skopje_free(void* storage) {
    struct Sarajevo* sarajevo = storage;
    for (unsigned i = 0; i < 33; ++i) {
        if (sarajevo->small[i][1999] != i) {
            _yugo_sys_exit(23);
        }
        _yugo_rt_raw_deallocate(sarajevo->small[i], 2000, 16);
    }
    if (sarajevo->medium[65536] != 67) {
        _yugo_sys_exit(24);
    }
    _yugo_rt_raw_deallocate(sarajevo->medium, 65537, 64);
}
static unsigned plovdiv_done;
static void plovdiv_destroy(void* storage) {
    skopje_free(storage);
    __atomic_fetch_add(&plovdiv_done, 1, __ATOMIC_RELEASE);
}
int main(void) {
    // This class is cold. Deny its region refill but permit a page-rounded request.
    edirne_map_limit = 128 * 1024;
    void* edirne = _yugo_rt_raw_allocate(69001, 64);
    if (!edirne || !edirne_refusals || (uintptr_t)edirne % 64) {
        return 1;
    }
    _yugo_rt_raw_deallocate(edirne, 69001, 64);
    if (_yugo_rt_raw_allocate(2 * 1024 * 1024, 64)) {
        return 2;
    }
    edirne_map_limit = UINT64_MAX;
    if (!vardar_zeroed(1, 1, 67) || !vardar_zeroed(1, 1, 65537) || !vardar_zeroed(4096, 4096, 5) ||
        !vardar_zeroed(1, 1, 327681)) {
        return 3;
    }
    if (!bursa_burst()) {
        return 6;
    }
    int skopje_baseline = 0;
    for (unsigned wave = 0; wave < 67; ++wave) {
        YugoThread* belgrade[4];
        for (unsigned i = 0; i < 4; ++i) {
            belgrade[i] = _yugo_rt_thread_spawn((void*)1, &i, sizeof(i), _Alignof(unsigned),
                                                sizeof(struct Sarajevo), _Alignof(struct Sarajevo),
                                                skopje_allocate, plovdiv_destroy);
            if (!belgrade[i]) {
                return 4;
            }
        }
        for (unsigned i = 0; i < 4; ++i) {
            if (i % 2) {
                _yugo_rt_thread_release(belgrade[i]);
            } else {
                struct Sarajevo sarajevo;
                _yugo_rt_thread_join(belgrade[i], &sarajevo);
                skopje_free(&sarajevo);
            }
        }
        while (__atomic_load_n(&plovdiv_done, __ATOMIC_ACQUIRE) != 2 * (wave + 1)) {
            _yugo_sys_sleep(0, 1000000);
        }
        if (wave == 4) {
            skopje_baseline = __atomic_load_n(&mostar_slabs, __ATOMIC_RELAXED);
        }
    }
    return __atomic_load_n(&mostar_slabs, __ATOMIC_RELAXED) <= skopje_baseline + 16 ? 67 : 5;
}
