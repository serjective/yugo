#ifndef YUGO_TESTS_HOL4_SUPPORT_H
#define YUGO_TESTS_HOL4_SUPPORT_H
#include "yugo/support.h"
#include <optional>
#include <string>

namespace {
inline std::optional<std::string> hol4_test_tool() {
    if (auto tool = yugo::process_environment("YUGO_TEST_HOL4")) {
        return tool;
    }
#ifdef YUGO_TEST_HOL4_HOLMAKE
    return std::string(YUGO_TEST_HOL4_HOLMAKE);
#else
    return std::nullopt;
#endif
}
inline std::optional<std::string> hol4_test_cache() {
    if (auto cache = yugo::process_environment("YUGO_TEST_PROOF_CACHE")) {
        return cache;
    }
#ifdef YUGO_TEST_HOL4_CACHE
    return std::string(YUGO_TEST_HOL4_CACHE);
#else
    return std::nullopt;
#endif
}
}
#endif
