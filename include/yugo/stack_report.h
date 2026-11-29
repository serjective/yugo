#ifndef YUGO_STACK_REPORT_H
#define YUGO_STACK_REPORT_H
#include "yugo/json.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace yugo::stack {
struct Location {
    std::string file;
    uint32_t line = 0, column = 0;
};
struct Function {
    std::string symbol;
    std::string name;
    std::optional<Location> location;
    std::optional<uint64_t> frame;
    bool dynamic = false;
    std::vector<uint32_t> calls;
    // Defined callees entered by a guaranteed tail call (`become`): the callee's frame
    // replaces this one, so it adds nothing to the stack, and cycles of tail calls alone
    // are bounded.
    std::vector<uint32_t> tail_calls;
    std::vector<std::string> external;
    bool indirect = false;
    bool root = false;
};
enum class Cause : uint8_t { None, Recursion, Indirect, Dynamic, Unmeasured };
struct Estimate {
    // Frame plus the deepest callee path; none when the path can reach a Cause.
    std::optional<uint64_t> stack;
    Cause cause = Cause::None;
    uint32_t culprit = 0;
    std::optional<uint32_t> next;
};
std::vector<Estimate> estimate(const std::vector<Function>& functions);
std::vector<uint32_t> path(const std::vector<Estimate>& estimates, uint32_t from);
std::string describe(const std::vector<Function>& functions, const Estimate& estimate);
struct Header {
    std::string target;
    unsigned optimization = 0;
    uint64_t limit = 0;
};
json::Value report(const Header& header, const std::vector<Function>& functions,
                   const std::vector<Estimate>& estimates);
}
#endif
