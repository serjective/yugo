#ifndef YUGO_VERIFY_ENCODINGS_H
#define YUGO_VERIFY_ENCODINGS_H
#include "engine.h"
#include <functional>

namespace yugo::proof {
struct Encodings {
    Generation integer;
    std::vector<SolverQuery> bits;
    std::vector<bool> bits_first;
    std::string bit_declarations;
    std::vector<LeanGoal> bit_goals;
    std::string note;
    bool attempted = false;
};
struct Generating {
    Compilation& compilation;
    FunctionId id;
    const VerificationOptions& options;
    const std::set<uint32_t>& recursive_group;
    const std::set<uint32_t>& available_specs;
    const std::map<uint32_t, uint32_t>& spec_groups;
    bool builtin_solver = false;
};
std::vector<int64_t> paired_obligations(const Generation& integer, const Generation& bits);
Encodings generate(const Generating& generating);
void generate_bits(const Generating& generating, Encodings& encodings);
struct Decision {
    VerificationSolver& solver;
    const VerificationOptions& options;
    std::string environment, solver_identity;
    bool certify = false;
    std::function<std::optional<VerificationLimits>()> budget;
    size_t& model_bytes;
};
void decide(Decision& decision, const Generating& generating, FunctionVerification& function,
            Encodings& encodings, const std::vector<size_t>& indices,
            std::vector<std::string>* witnesses);
}
#endif
