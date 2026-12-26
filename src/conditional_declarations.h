#ifndef YUGO_CONDITIONAL_DECLARATIONS_H
#define YUGO_CONDITIONAL_DECLARATIONS_H
#include "yugo/frontend.h"
#include <map>

namespace yugo::detail {
// Populated once, when the compiler-provided target module is requested.
using TargetFlags = std::map<std::string, bool, std::less<>>;
std::string target_module_source(const Compilation& c, TargetFlags& flags);
// Called after the unconditional imports of this file have been bound.
std::optional<bool> target_condition(Compilation& c, NodeId id, const TargetFlags& flags);
void select_declarations(Compilation& c, FileId file, size_t start, const TargetFlags& flags);
} // namespace yugo::detail
#endif
