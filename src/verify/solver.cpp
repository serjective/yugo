#include "yugo/verify.h"
#include <algorithm>
#include <chrono>
#include <optional>
#include <sstream>
#include <stdexcept>

namespace yugo {
namespace {
class Z3Solver final : public VerificationSolver {
    VerificationOptions options_;
    std::string identity_;

  public:
    explicit Z3Solver(VerificationOptions options) : options_(std::move(options)) {}
    std::string identity() override {
        if (!identity_.empty()) {
            return identity_;
        }
        auto version = run_process({options_.solver, "-version"}, 5, 4096);
        if (!version.ok()) {
            throw std::runtime_error("cannot run Z3: " + version.error + version.err);
        }
        const auto expected = "Z3 version " + options_.solver_version + " ";
        if (!version.out.starts_with(expected)) {
            throw std::runtime_error("verification requires Z3 " + options_.solver_version +
                                     "; found " + version.out);
        }
        identity_ = options_.solver + ": " + version.out;
        while (!identity_.empty() && (identity_.back() == '\n' || identity_.back() == '\r')) {
            identity_.pop_back();
        }
        return identity_;
    }
    std::vector<SolverAnswer> solve(const std::vector<SolverQuery>& queries,
                                    const VerificationLimits& limits) override {
        if (queries.empty()) {
            return {};
        }
        (void)identity();
        const auto start = std::chrono::steady_clock::now();
        if (auto answers = batch(queries, limits, true, start)) {
            return std::move(*answers);
        }
        // The models exceeded the output budget: decide the queries again without them.
        return *batch(queries, limits, false, start);
    }

  private:
    static bool expression(std::istream& input, std::string& text, size_t limit) {
        std::string line;
        int depth = 0;
        bool started = false, quoted = false;
        while (std::getline(input, line)) {
            if (!line.empty() && line.back() == '\r') {
                line.pop_back();
            }
            if (!started && line.empty()) {
                continue;
            }
            text += line + "\n";
            for (char ch : line) {
                if (quoted) {
                    quoted = ch != '"';
                } else if (ch == '"') {
                    quoted = true;
                } else if (ch == '(') {
                    ++depth;
                    started = true;
                } else if (ch == ')') {
                    --depth;
                }
            }
            if (!started || depth <= 0 || text.size() > limit) {
                break;
            }
        }
        return started && depth == 0;
    }
    // Certificate witnesses need a fresh solver: incremental models can express arrays
    // through auxiliary functions that the witness translators cannot read.
    static bool wants_model(const SolverQuery& query, bool models) {
        return models && !query.values && !query.consistency;
    }
    std::optional<std::vector<SolverAnswer>> batch(const std::vector<SolverQuery>& queries,
                                                   const VerificationLimits& limits, bool models,
                                                   std::chrono::steady_clock::time_point start) {
        std::vector<SolverAnswer> answers(queries.size());
        auto spent = [&]() {
            return static_cast<unsigned>(
                std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start)
                    .count());
        };
        TempDirectory temporary;
        const auto path = temporary.path() / "obligations.smt2";
        std::string options = "(set-option :timeout " + std::to_string(limits.obligation_ms) +
                              ")\n" + "(set-option :rlimit " +
                              std::to_string(limits.solver_resources) + ")\n";
        std::string input, last_context;
        bool modeling = false;
        for (size_t i = 0; i < queries.size(); ++i) {
            const auto& script = queries[i].script;
            auto split = script.find("\n; query\n");
            split = split == std::string::npos ? script.rfind("(assert ") : split + 1;
            if (split == std::string::npos) {
                throw std::logic_error("invalid solver query");
            }
            auto context = script.substr(0, split);
            if (context != last_context) {
                input += "(reset)\n" + options + context;
                last_context = std::move(context);
            }
            const bool model = wants_model(queries[i], models);
            modeling |= model;
            input += "(echo \"q" + std::to_string(i) + "\")\n(push 1)\n" + script.substr(split) +
                     (model ? "(get-model)\n" : "") + "(pop 1)\n";
            if (input.size() > 64 * 1024 * 1024) {
                throw std::length_error("solver input exceeds 64 MiB");
            }
        }
        std::string error;
        if (!write_file(path, input, error)) {
            throw std::runtime_error(error);
        }
        const auto deadline = limits.function_ms > spent() ? limits.function_ms - spent() : 1;
        auto run = run_process({options_.solver, "-smt2", path.string()},
                               std::max(1u, (deadline + 999) / 1000), limits.output_bytes);
        double elapsed = spent();
        // `get-value` or `get-model` after an unsatisfiable check is an error to Z3, which
        // answers it, continues and exits with status 1: such a batch is judged by its
        // output alone.
        const bool sampling = std::any_of(queries.begin(), queries.end(),
                                          [](const SolverQuery& query) { return query.values; });
        const bool answered = (sampling || modeling) && run.error.empty() && !run.timed_out &&
                              !run.signal && run.exit_code == 1;
        const bool overflow = run.error.find("capture limit") != std::string::npos;
        if (overflow && modeling) {
            return std::nullopt;
        }
        if (!run.ok() && !answered) {
            auto reason = run.timed_out ? std::string("solver function deadline exceeded")
                                        : run.error + run.err + run.out;
            if (reason.size() > 4096) {
                reason.resize(4096);
            }
            for (auto& answer : answers) {
                answer.status = run.timed_out || overflow ? VerificationStatus::ResourceLimit
                                                          : VerificationStatus::ToolError;
                answer.reason = reason;
                answer.milliseconds = elapsed;
            }
            return answers;
        }
        std::istringstream output(run.out);
        std::string line;
        size_t next = 0;
        bool marker = false, malformed = false;
        while (std::getline(output, line)) {
            if (!line.empty() && line.back() == '\r') {
                line.pop_back();
            }
            if (line.empty()) {
                continue;
            }
            if (next < queries.size() && !marker && line == "q" + std::to_string(next)) {
                marker = true;
                continue;
            }
            if (next >= queries.size() || !marker ||
                (line != "sat" && line != "unsat" && line != "unknown")) {
                malformed = true;
                break;
            }
            auto& answer = answers[next];
            const auto& query = queries[next];
            if (query.values) {
                const auto status = line;
                std::string text;
                if (!expression(output, text, limits.output_bytes)) {
                    malformed = true;
                    break;
                }
                answer.status = status == "sat"     ? VerificationStatus::Proved
                                : status == "unsat" ? VerificationStatus::Unproven
                                                    : VerificationStatus::Unknown;
                if (status == "sat") {
                    answer.values = std::move(text);
                } else if (status == "unknown") {
                    answer.reason = "solver could not decide within its theory/resource limits";
                }
                answer.milliseconds = elapsed / queries.size();
                ++next;
                marker = false;
                continue;
            }
            const bool model = wants_model(query, models);
            std::string model_text;
            if (model && !expression(output, model_text, limits.output_bytes)) {
                malformed = true;
                break;
            }
            // Quantifier heuristics and accumulated incremental state can make
            // a query unknown even when a fresh context decides it cheaply.
            // Retry only inconclusive queries, within the same function budget.
            std::string unknown_reason;
            auto retry_status = VerificationStatus::Unknown;
            if (line == "unknown" && query.isolated && spent() < limits.function_ms) {
                auto isolated_input = options + query.script + (model ? "(get-model)\n" : "") +
                                      "(get-info :reason-unknown)\n";
                if (!write_file(path, isolated_input, error)) {
                    throw std::runtime_error(error);
                }
                auto isolated = run_process(
                    {options_.solver, "-smt2", path.string()},
                    std::max(1u,
                             (std::min(limits.obligation_ms, limits.function_ms - spent()) + 999) /
                                 1000),
                    limits.output_bytes);
                // A model request after an undecided check exits with status 1 too.
                const bool isolated_answered =
                    isolated.ok() || (model && isolated.error.empty() && !isolated.timed_out &&
                                      !isolated.signal && isolated.exit_code == 1);
                if (isolated_answered) {
                    std::istringstream response(isolated.out);
                    std::string status, reason, extra;
                    std::getline(response, status);
                    model_text.clear();
                    const bool read =
                        !model || expression(response, model_text, limits.output_bytes);
                    std::getline(response, reason);
                    if (!read || (status != "sat" && status != "unsat" && status != "unknown") ||
                        !reason.starts_with("(:reason-unknown ") || !reason.ends_with(')') ||
                        (std::getline(response, extra) && !extra.empty())) {
                        malformed = true;
                        break;
                    }
                    line = std::move(status);
                    unknown_reason = std::move(reason);
                } else {
                    unknown_reason = isolated.timed_out ? "isolated query deadline exceeded"
                                                        : isolated.error + isolated.err;
                    retry_status = isolated.timed_out ||
                                           isolated.error.find("capture limit") != std::string::npos
                                       ? VerificationStatus::ResourceLimit
                                       : VerificationStatus::ToolError;
                }
            }
            answer.status = line == "unknown"                      ? retry_status
                            : (line == "sat") == query.consistency ? VerificationStatus::Proved
                                                                   : VerificationStatus::Unproven;
            answer.reason = line == "unknown"
                                ? (unknown_reason.empty()
                                       ? "solver could not decide within its theory/resource limits"
                                       : unknown_reason)
                                : "";
            answer.milliseconds = elapsed / queries.size();
            if (answer.reason.size() > 4096) {
                answer.reason.resize(4096);
            }
            if (line == "sat" && model && !model_text.starts_with("(error")) {
                answer.model = std::move(model_text);
            }
            if (line == "sat" && query.consistency && query.witness &&
                spent() < limits.function_ms) {
                auto witness_input = options + query.script + "(get-model)\n";
                if (write_file(path, witness_input, error)) {
                    auto witness = run_process(
                        {options_.solver, "-smt2", path.string()},
                        std::max(1u, std::min(limits.obligation_ms, limits.function_ms - spent()) /
                                         1000),
                        limits.output_bytes);
                    if (witness.ok() && witness.out.starts_with("sat\n")) {
                        answer.witness = witness.out.substr(4);
                    }
                }
            }
            ++next;
            marker = false;
        }
        if (malformed || marker || next != queries.size()) {
            for (auto& answer : answers) {
                answer.status = VerificationStatus::ToolError;
                answer.reason = "malformed or incomplete solver response";
            }
        }
        return answers;
    }
};
}
std::unique_ptr<VerificationSolver> make_z3_solver(const VerificationOptions& options) {
    return std::make_unique<Z3Solver>(options);
}
std::string_view verification_status_name(VerificationStatus status) {
    switch (status) {
    case VerificationStatus::Proved:
        return "proved";
    case VerificationStatus::Unproven:
        return "unproven";
    case VerificationStatus::Unknown:
        return "unknown";
    case VerificationStatus::Unsupported:
        return "unsupported";
    case VerificationStatus::ResourceLimit:
        return "resource-limit";
    case VerificationStatus::ToolError:
        return "tool-error";
    case VerificationStatus::Blocked:
        return "blocked";
    }
    return "tool-error";
}
}
