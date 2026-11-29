#ifndef YUGO_EXECUTABLE_H
#define YUGO_EXECUTABLE_H

#include <string>
#include <string_view>

namespace yugo {
// Resolve the running image once at CLI startup, following symlinks. If the OS cannot
// identify it, resolve argv[0] (including PATH search), or retain it on lookup failure.
// Embedding callers' explicit compiler paths must not be replaced with the host image.
std::string current_executable(std::string_view invocation);
} // namespace yugo

#endif
