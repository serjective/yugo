#ifndef YUGO_TEST_RUNNER_H
#define YUGO_TEST_RUNNER_H
#include "yugo/driver.h"
#include "yugo/support.h"
#include <functional>
#include <iosfwd>
#include <optional>
#include <string>
#include <vector>

namespace yugo {
struct Compilation;
enum class TestMode { Native, Interpreter };
struct TestRunOptions {
    TestMode mode = TestMode::Native;
    std::vector<std::string> filters;
    bool exact = false;
    bool include_skipped = false;
    unsigned jobs = 0;                  // 0: the hardware concurrency, at most 64.
    unsigned timeout_seconds = 60;
    uint64_t steps = 50'000'000;
    bool fail_on_leaks = false;
    std::string program = "test";
    std::vector<std::string> arguments;
    BuildOptions build;
    std::string entitlements;
    size_t output_limit = size_t{16} << 20;
};
enum class TestOutcome { Passed, Failed, Skipped };
struct TestResult {
    size_t index = 0;
    std::string name;
    TestOutcome outcome = TestOutcome::Passed;
    std::optional<Diagnostic> failure;
    std::optional<Diagnostic> warning;
    std::string out, err;              // The interpreter's output is all in out.
    double milliseconds = 0;
};
struct TestRun {
    std::vector<TestResult> results;
    size_t filtered_out = 0;
    double milliseconds = 0;
    bool ok() const;
};
std::vector<size_t> select_tests(const mir::Module& module, const TestRunOptions& options);
std::optional<TestRun> run_tests(Compilation& compilation, const TestRunOptions& options,
                                 const std::function<void(const TestResult&)>& reported = {});
int run_test_command(Compilation& compilation, const TestRunOptions& options, bool list, bool json,
                     std::ostream& out);
}
#endif
