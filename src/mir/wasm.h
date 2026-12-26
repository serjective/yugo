#ifndef YUGO_MIR_WASM_H
#define YUGO_MIR_WASM_H
#include "yugo/mir.h"

namespace yugo::mir {
struct WasmProblem {
    SourceSpan span;
    std::string message;
    bool linkage = false;
    uint32_t function = 0;
};
// Recheck the same target contract for users of the MIR embedding API.
std::optional<WasmProblem> wasm_problem(const Module& module, const EnvironmentReach& reach,
                                        RuntimeFeatures& features);
} // namespace yugo::mir
#endif
