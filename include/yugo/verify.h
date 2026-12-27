#ifndef YUGO_VERIFY_H
#define YUGO_VERIFY_H
#include "yugo/proof.h"
#include <functional>
#include <memory>

namespace yugo {
struct SourceInput;
enum class VerificationStatus {
    Proved,
    Unproven,
    Unknown,
    Unsupported,
    ResourceLimit,
    ToolError,
    Blocked
};
std::string_view verification_status_name(VerificationStatus status);
// Outcome of re-checking a solver result with a proof backend. Only Checked removes the
// solver from the trusted base for that obligation.
enum class CertificateStatus {
    NotRequested,
    NotApplicable,
    Checked,
    Failed,
    Unsupported,
    ResourceLimit,
    ToolError
};
std::string_view certificate_status_name(CertificateStatus status);
struct VerificationLimits {
    unsigned obligation_ms = 5000;
    unsigned function_ms = 30000;
    unsigned invocation_ms = 300000;
    uint64_t solver_resources = 1000000;
    size_t terms = 200000, obligations = 10000, output_bytes = 4 * 1024 * 1024;
    // Ground unfoldings of recursive specifications at literal measures, per application
    // in a contract or proof and per function. Exhaustion stops unfolding (incomplete,
    // never unsound).
    unsigned literal_unfoldings = 64, function_unfoldings = 512;
    // Proof backends: per compilation, whole invocation, Lean elaboration heartbeats
    // (thousands, as `maxHeartbeats`), memory and printed statement bytes per function.
    // Legacy field names remain for source compatibility. Subprocess memory is a sampled
    // direct-process RSS limit; HOL4 memory is Poly/ML's maximum heap.
    unsigned lean_module_ms = 120000;
    unsigned lean_invocation_ms = 900000;
    unsigned lean_heartbeats = 400000;
    unsigned lean_memory_mb = 4096;
    size_t lean_bytes = 64 * 1024 * 1024;
    // HOL4 proves the generated goals of a batched certificate module one at a time, each
    // within this budget; 0 uses lean_module_ms. The module deadline grows with its goals.
    unsigned proof_theorem_ms = 0;
    uint64_t run_steps = 10000000;
    unsigned run_elements = 8, replays = 8;
};
struct LeanOptions {
    std::string lean = "lean";
    std::string version = "4.34.1";
    bool certify = false;
    // Accept native-computation axioms (bv_decide, native_decide) in compiler-generated
    // proofs only. User proof files never may use them.
    bool trust_native = false;
    unsigned jobs = 0; // parallel Lean processes; 0 selects min(2, hardware threads)
    std::filesystem::path library_cache, emit_directory;
    std::vector<std::string> translate;
    std::vector<std::string> refine;
    std::vector<std::string> agreements;
    std::vector<std::filesystem::path> theorems;
};
struct RunOptions {
    unsigned count = 0;
    uint64_t seed = 67;
};
// Backend-neutral settings take precedence over their legacy Lean equivalents when set.
// Leaving them unset preserves existing embedding clients and command-line behavior.
struct ProofOptions {
    proof::Backend backend = proof::Backend::Lean;
    std::optional<bool> certify;
    std::optional<unsigned> jobs, module_ms, theorem_ms;
    std::optional<std::filesystem::path> library_cache, emit_directory;
};
struct Hol4Options {
    std::string executable = "Holmake", version = "trindemossen-2";
};
enum class VerificationEncoding { Auto, Integer, Cross };
std::optional<VerificationEncoding> parse_verification_encoding(std::string_view name);
struct VerificationOptions {
    std::string solver = "z3";
    std::string solver_version = "4.15.4";
    std::vector<std::string> only;
    std::string manifest;
    std::filesystem::path cache_directory, export_directory;
    VerificationLimits limits;
    LeanOptions lean;
    RunOptions runs;
    std::function<std::unique_ptr<Compilation>(const SourceInput&)> recompile;
    ProofOptions proof;
    Hol4Options hol4;
    VerificationEncoding encoding = VerificationEncoding::Auto;
};
struct Execution {
    std::string call;
    std::string outcome; // passed, trap, postcondition, frame or inconclusive
    std::string detail;
    SourceSpan span;
};
struct FunctionRuns {
    unsigned requested = 0, passed = 0, failed = 0, inconclusive = 0;
    std::string untestable;
    std::vector<Execution> failures;
};
struct Replay {
    std::string status; // confirmed, not-reproduced or not-replayable
    std::string hint, reason;
    Execution execution;
    std::string test;
};
struct Certificate {
    CertificateStatus status = CertificateStatus::NotRequested;
    std::string kind; // theorem, witness or lean-lemma
    std::string reason, replay;
    std::vector<std::string> axioms;
    double milliseconds = 0;
    bool cached = false;
    std::string backend;
    std::string encoding;
};
struct VerificationObligation {
    std::string id, kind, goal;
    SourceSpan span;
    std::vector<Label> related;
    VerificationStatus status = VerificationStatus::Unknown;
    std::string reason, model;
    // A model of an inductive VC is not necessarily a reachable execution.
    std::string model_scope = "abstract-state";
    std::string replay;
    double milliseconds = 0;
    bool cached = false;
    // "bits" when the bit-vector encoding decided it; empty for the integer encoding.
    std::string encoding;
    Certificate certificate;
    std::optional<Replay> execution;
};
struct FunctionVerification {
    std::string name, contract_hash;
    SourceSpan span;
    bool partial = false, selected = true;
    // "solver" for generated obligations, "lean" for a Lean-proved lemma.
    std::string proof = "solver";
    std::string model, operation, refinement;
    VerificationStatus status = VerificationStatus::Unknown;
    std::vector<std::string> dependencies;
    std::vector<VerificationObligation> obligations;
    FunctionRuns runs;
    // Whether a bit-vector encoding was generated: empty when none was needed, "used", or
    // why it was not (it then proves nothing; the integer encoding still decides).
    std::string bit_vector;
    // Dynamic calls assume every conformer meets its requirement contract. Record these
    // unproved assumptions sorted and without duplicates.
    std::vector<std::string> assumptions;
    // @reference selects an implementation. Contract checking does not compare the bodies.
    std::string unchecked_reference;
};
// A user theorem about translated definitions (--verify-lean-theorems): its statement is
// the author's, so the report gives a digest of its type for review and pinning.
struct LeanTheoremReport {
    std::string file, name, digest, goal;
    Certificate certificate;
};
struct RefinementReport {
    std::string name, executable, model, operation, goal, digest;
    Certificate certificate;
};
struct VerificationReport {
    unsigned schema_version = 3;
    std::string semantics_version = "yugo-proof-1";
    std::string solver, target;
    std::string checker;
    bool overflow_checked = true, complete = false;
    bool certify = false, native = false;
    std::vector<std::string> omitted;
    std::vector<std::string> unmarked;
    std::vector<FunctionVerification> functions;
    std::vector<std::string> translated;
    std::string translation_error;
    std::vector<LeanTheoremReport> theorems;
    std::vector<RefinementReport> refinements;
    unsigned runs = 0;
    uint64_t run_seed = 0;
    std::string error;
    std::string error_code;
    // Empty for legacy reports; explicitly identifies new backend/binding workflows.
    std::string proof_backend;
    bool ok() const {
        return complete && error.empty();
    }
};
struct SolverQuery {
    std::string id, script;
    bool consistency = false;
    bool witness = false;
    bool values = false;
    // Retry an inconclusive answer once in a fresh solver process. Off when another
    // encoding of the same obligation is tried next instead.
    bool isolated = true;
};
struct SolverAnswer {
    VerificationStatus status = VerificationStatus::Unknown;
    std::string reason, model;
    std::string witness;
    std::string values;
    double milliseconds = 0;
};
// Implementations are trusted solver adapters. Production results identify them;
// injection permits deterministic failure/budget tests without an installed solver.
class VerificationSolver {
  public:
    virtual ~VerificationSolver() = default;
    virtual std::string identity() = 0;
    virtual std::vector<SolverAnswer> solve(const std::vector<SolverQuery>& queries,
                                            const VerificationLimits& limits) = 0;
};
std::unique_ptr<VerificationSolver> make_z3_solver(const VerificationOptions& options);
// A named theorem and its compiler-generated goal. The selected checker must
// independently establish that exact goal, with no unapproved assumptions.
// `tactic` is a generated proof of this goal alone, for checkers that prove the theorems
// of a module individually (HOL4 certificate batches); empty when `proof` proves them.
struct ProofTheorem {
    std::string theorem, goal;
    std::string tactic{};
};
using LeanTheorem = ProofTheorem;
// A compiler-owned statement module and a proof module that proves its goals.
// `generated` is false for handwritten proofs, which never use native axioms.
// Only Lean currently supports staging the listed sibling user source modules.
struct ProofModule {
    std::string name, statement;
    std::string proof_name, proof;
    bool generated = true;
    std::vector<std::pair<std::string, std::string>> user_sources;
    std::vector<ProofTheorem> theorems;
    proof::Backend backend = proof::Backend::Lean;
};
using LeanModule = ProofModule;
struct CheckerAnswer {
    CertificateStatus status = CertificateStatus::ToolError;
    std::string reason, digest;
    std::vector<std::string> axioms;
    double milliseconds = 0;
};
// Implementations are trusted like solver adapters. The production checker compiles the
// modules with a pinned Lean, inspects the compiled environment (exact goal type,
// axioms) and replays all declarations in the kernel.
class VerificationChecker {
  public:
    virtual ~VerificationChecker() = default;
    virtual std::string identity() = 0;
    // One answer list per module, with one answer per theorem in module order.
    virtual std::vector<std::vector<CheckerAnswer>> check(const std::vector<LeanModule>& modules,
                                                          const VerificationLimits& limits,
                                                          bool trust_native) = 0;
};
std::unique_ptr<VerificationChecker> make_lean_checker(const VerificationOptions& options);
std::unique_ptr<VerificationChecker> make_proof_checker(const VerificationOptions& options);
const VerificationReport& verify(Compilation& compilation, const VerificationOptions& options = {},
                                 VerificationSolver* solver = nullptr,
                                 VerificationChecker* checker = nullptr);
std::string verification_json(const VerificationReport& report, const Sources& sources);
std::string verification_manifest(const Compilation& compilation,
                                  const std::vector<std::string>& roots = {});
}
#endif
