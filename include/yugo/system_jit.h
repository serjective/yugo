#ifndef YUGO_SYSTEM_JIT_H
#define YUGO_SYSTEM_JIT_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// Compiler-versioned opaque owners. Entry pointers are unsafe: the caller must
// keep the allocation alive and quiesce execution before patching or release.
int32_t _yugo_sys_jit_supported(void);
int32_t _yugo_sys_jit_arena(uint64_t capacity, void** output);
void _yugo_sys_jit_arena_close(void*);
int32_t _yugo_sys_jit_allocate(void* arena, uint64_t size, void** output);
void _yugo_sys_jit_release(void* allocation);
int32_t _yugo_sys_jit_write(void* allocation, uint64_t offset, const void* bytes, uint64_t size,
                            int32_t patch);
int32_t _yugo_sys_jit_publish(void* allocation);
int32_t _yugo_sys_jit_entry(void* allocation, uint64_t offset, void** output);
void _yugo_sys_jit_synchronize(void);
#ifdef __cplusplus
}
#endif
#endif
