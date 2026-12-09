#ifndef YUGO_COLLECT_AGREEMENT_H
#define YUGO_COLLECT_AGREEMENT_H
#include "yugo/frontend.h"
#include <string>

namespace yugo::detail {
// In a test build: the source of one `@test` per `@reference` pair declared from
// `first_declaration` on, comparing the paired function with its reference on fixed edge
// values and seeded random ones. Empty when there are no pairs. A pair the sampler cannot
// feed, or whose asm is not built in this compilation, gets a skipped test saying why.
std::string agreement_tests(const Compilation& c, size_t first_declaration);
inline constexpr const char* agreement_file = "<Yugo/agreement.test.yugo>";
}
#endif
