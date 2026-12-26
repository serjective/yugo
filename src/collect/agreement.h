#ifndef YUGO_COLLECT_AGREEMENT_H
#define YUGO_COLLECT_AGREEMENT_H
#include "../conditional_declarations.h"
#include <string>

namespace yugo::detail {
// In a test build: the source of one `@test` per `@reference` pair declared from
// `first_declaration` on. Each test builds seeded inputs (integers, Bool, fixed arrays, simd
// vectors, and spans of those inside guarded buffers), runs the paired function and its
// reference on equal copies, and compares results, inout values and whole buffers. Integer
// ranges and span sizes come from the `where:` of the attribute, else from `requires`.
// Empty when there are no pairs. A pair the sampler cannot feed, or whose asm is not built
// in this compilation, gets a skipped test saying why.
std::string agreement_tests(Compilation& c, size_t first_declaration, const TargetFlags& flags);
struct ReferenceSelection {
    NodeId where;
    bool valid = true, unbuilt = false;
};
ReferenceSelection reference_selection(Compilation& c, NodeId attribute, NodeId body,
                                       const TargetFlags& flags);
inline constexpr const char* agreement_file = "<Yugo/agreement.test.yugo>";
}
#endif
