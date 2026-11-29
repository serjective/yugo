#include "yugo/target_layout.h"

namespace yugo {
std::string TargetDataLayout::identity() const {
    // The cache layout version includes pointer niches and alignment-based field placement.
    std::string result = "layout-3";
    auto add = [&](uint64_t value) { result += "/" + std::to_string(value); };
    add(integers.default_bits);
    add(integers.size_bits);
    for (const auto& pointer : {data_pointer, function_pointer}) {
        add(pointer.bits);
        add(pointer.alignment);
        add(pointer.index_bits);
    }
    add(little_endian);
    for (auto alignment : integer_alignments) {
        add(alignment);
    }
    for (auto alignment : float_alignments) {
        add(alignment);
    }
    add(max_object_size);
    return result;
}
}
