#include "backend.h"
#include <stdexcept>

namespace yugo::proof {
VerificationOptions normalized_options(const VerificationOptions& supplied) {
    auto options = supplied;
    const auto& proof = options.proof;
    if (proof.certify) {
        options.lean.certify = *proof.certify;
    }
    if (proof.jobs) {
        options.lean.jobs = *proof.jobs;
    }
    if (proof.module_ms) {
        options.limits.lean_module_ms = *proof.module_ms;
    }
    if (proof.theorem_ms) {
        options.limits.proof_theorem_ms = *proof.theorem_ms;
    }
    if (proof.library_cache) {
        options.lean.library_cache = *proof.library_cache;
    }
    if (proof.emit_directory) {
        options.lean.emit_directory = *proof.emit_directory;
    }
    return options;
}
std::string option_problem(const VerificationOptions& options) {
    if (backend_name(options.proof.backend) == "unknown") {
        return "unknown proof backend";
    }
    if (options.proof.backend != Backend::Lean && options.lean.trust_native) {
        return "native-trust mode requires the lean proof backend";
    }
    if (options.lean.jobs > 64 || !options.limits.lean_module_ms ||
        options.limits.lean_module_ms > 3600000 || options.limits.proof_theorem_ms > 3600000 ||
        !options.limits.lean_invocation_ms || !options.limits.lean_memory_mb ||
        !options.limits.lean_bytes) {
        return "invalid proof backend resource budget";
    }
    return {};
}
bool external_obligation(std::string_view kind) {
    return kind == "lean-lemma" || kind == "external-lemma";
}
}

namespace yugo {
std::unique_ptr<VerificationChecker> make_proof_checker(const VerificationOptions& supplied) {
    auto options = proof::normalized_options(supplied);
    if (auto problem = proof::option_problem(options); !problem.empty()) {
        throw std::invalid_argument(problem);
    }
    switch (options.proof.backend) {
    case proof::Backend::Lean:
        return make_lean_checker(options);
    case proof::Backend::Hol4:
        return make_hol4_checker(options);
    }
    throw std::invalid_argument("unknown proof backend");
}
}
