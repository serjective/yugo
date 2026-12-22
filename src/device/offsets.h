#ifndef YUGO_DEVICE_OFFSETS_H
#define YUGO_DEVICE_OFFSETS_H
#include "yugo/mir.h"

namespace yugo::device {
// Indexed by MIR block and instruction. Empty tables and rows prove nothing.
// The proof applies only to the original, verified function.
using ProvenOffsets = std::vector<std::vector<bool>>;
ProvenOffsets prove_offsets(const mir::Function& function);
} // namespace yugo::device
#endif
