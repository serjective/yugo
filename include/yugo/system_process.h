#ifndef YUGO_SYSTEM_PROCESS_H
#define YUGO_SYSTEM_PROCESS_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct YugoResourceLimits {
    uint64_t soft, hard;
    int32_t soft_unlimited, hard_unlimited;
} YugoResourceLimits;
// resource=CPU seconds / AS bytes / open files / file bytes / core bytes (0..4).
// setting=0 query, 1 set current process. Unlimited values have a zero count.
int32_t _yugo_sys_resource_limit(int32_t, int32_t, YugoResourceLimits*);
// Serialized spawn request: eight little-endian u32 fields (version=1 or 2, argc,
// envc, stdin/out/err modes 0=inherit/1=null/2=pipe, program bytes including NUL,
// cwd bytes including NUL or zero for inherited cwd). Version 2 appends a ninth
// u32 new-process-group field (0/1). Then program, cwd, argv,
// envp. Each argument/environment entry ends in NUL. Exact size, no padding.
// Bounds: 4096 argv/env entries each, 4096 bytes per path including NUL,
// 1 MiB argv+env storage, and 1 MiB+8228 bytes for the complete request. Version 1 implies
// inherited group.
typedef struct YugoChildSpawn {
    int64_t handle;
    int64_t input, output, error; // Owned parent pipe descriptors; -1 when absent.
} YugoChildSpawn;
typedef struct YugoChildStatus {
    int32_t kind; // 0 exited, 1 signaled
    int32_t code;
    int32_t core_dumped;
    int32_t reserved;
} YugoChildStatus;
// Spawn writes output only on success. Handles own process identity independently
// of pipe descriptors. Release detaches/reaps; it does not terminate the child.
int32_t _yugo_sys_child_spawn(const void* request, int64_t size, YugoChildSpawn* output);
// Blocking close-on-exec pipe. Writes owned read/write descriptors only on success.
int32_t _yugo_sys_pipe(int64_t* read_end, int64_t* write_end);
// Startup-only fork. Returns the child PID to its parent, zero to its child,
// or negative errno. Only the parent receives a registered child handle.
int64_t _yugo_sys_fork_single_threaded(int64_t* handle);
// wait: 1 ready, 0 pending (only when blocking=0), or negative native errno.
int32_t _yugo_sys_child_wait(int64_t handle, int32_t blocking, YugoChildStatus* output);
int32_t _yugo_sys_child_terminate(int64_t handle, int32_t force);
int32_t _yugo_sys_child_terminate_group(int64_t handle, int32_t force);
int32_t _yugo_sys_child_release(int64_t handle);
int32_t _yugo_sys_pipe_nonblocking(int64_t descriptor);
// -1 excludes a descriptor; input waits for writes, output/error for reads.
int32_t _yugo_sys_child_poll(int64_t input, int64_t output, int64_t error,
                             int64_t timeout_nanoseconds);
#ifdef __cplusplus
}
static_assert(sizeof(YugoChildSpawn) == 32);
static_assert(sizeof(YugoResourceLimits) == 24);
static_assert(sizeof(YugoChildStatus) == 16);
namespace yugo::system_detail {
inline bool valid_resource_limits(const YugoResourceLimits& value) {
    return value.soft_unlimited >= 0 && value.soft_unlimited <= 1 && value.hard_unlimited >= 0 &&
           value.hard_unlimited <= 1 && (!value.soft_unlimited || !value.soft) &&
           (!value.hard_unlimited || !value.hard) &&
           (value.hard_unlimited || (!value.soft_unlimited && value.soft <= value.hard));
}
inline bool valid_child_spawn(const YugoChildSpawn& value) {
    int64_t descriptors[] = {value.input, value.output, value.error};
    if (value.handle < 256) {
        return false;
    }
    for (unsigned i = 0; i < 3; ++i) {
        if (descriptors[i] != -1 && (descriptors[i] < 3 || descriptors[i] > INT32_MAX)) {
            return false;
        }
        for (unsigned j = 0; j < i; ++j) {
            if (descriptors[i] != -1 && descriptors[i] == descriptors[j]) {
                return false;
            }
        }
    }
    return true;
}
inline bool valid_child_status(const YugoChildStatus& value) {
    return value.reserved == 0 && value.code >= 0 &&
           ((value.kind == 0 && value.code <= 255 && value.core_dumped == 0) ||
            (value.kind == 1 && value.code > 0 && value.code <= 127 &&
             (value.core_dumped == 0 || value.core_dumped == 1)));
}
}
#endif
#endif
