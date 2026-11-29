#ifndef YUGO_TEST_HOSTED_COMPILE_H
#define YUGO_TEST_HOSTED_COMPILE_H
#include "yugo/frontend.h"
namespace yugo {
// These compiler/FFI fixtures link with the host C toolchain and hosted runtime.
// Keep that choice explicit now that ordinary Linux CLI builds are libc-free.
// Target-default semantics and freestanding binaries have separate acceptance tests.
inline std::unique_ptr<Compilation> compile_for_host(std::vector<SourceInput> inputs,
                                                     CompileOptions options = {}) {
    auto target = options.target;
    if (!options.target.link_libc && resolve_target(target).empty() && target_is_host(target)) {
        options.target.link_libc = true;
    }
    return compile(std::move(inputs), std::move(options));
}
}
#endif
