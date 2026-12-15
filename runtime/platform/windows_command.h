#ifndef YUGO_RT_WINDOWS_COMMAND_H
#define YUGO_RT_WINDOWS_COMMAND_H
#include "windows_abi.h"
#include "yugo/detail/child_registry.h"

namespace yugo::rt::win {
// Decoded pointers borrow the serialized request until CreateProcessW returns.
// Allocate this object off the stack, including the two bounded pointer tables.
struct SpawnCommand {
    system_detail::ChildRequest request;
    wchar_t program[path_limit], directory[path_limit];
    wchar_t* line = nullptr;
    wchar_t* environment = nullptr;
    ~SpawnCommand();
    int32_t prepare(const void* bytes, int64_t size);
};
} // namespace yugo::rt::win
#endif
