#ifndef YUGO_PROOF_EXPORT_H
#define YUGO_PROOF_EXPORT_H
#include "yugo/verify.h"

namespace yugo {
// Executable proof export is independent of contract verification and never starts Z3.
// Inputs must have completed full frontend/borrow checking. Reports own their artifacts;
// source spans refer to the input Compilation's Sources.
struct ProofExportOptions {
    proof::Backend backend = proof::Backend::Lean;
    std::vector<std::string> roots;
    size_t functions = 4096, instructions = 200000, bytes = 64 * 1024 * 1024;
};
struct ProofArtifact {
    std::filesystem::path path;
    std::string text;
};
struct ProofExportSymbol {
    std::string source_name, name, digest;
    SourceSpan span;
    std::vector<std::string> dependencies;
    std::filesystem::path artifact;
    std::string interface_name;
    std::vector<std::string> loop_rules;
};
struct ProofSourceMapping {
    std::string symbol;
    uint32_t block = 0, instruction = 0;
    SourceSpan source;
    uint32_t generated_line = 0;
};
struct ProofExportReport {
    unsigned schema_version = 1;
    std::string semantics_version = "yugo-exec-1";
    std::string backend, target, data_layout, digest, error, error_code;
    bool overflow_checked = true;
    std::vector<ProofExportSymbol> symbols;
    std::vector<ProofArtifact> artifacts;
    std::vector<ProofSourceMapping> source_map;
    bool ok() const {
        return error.empty();
    }
};
ProofExportReport export_proof(Compilation& compilation, const ProofExportOptions& options);
std::string proof_export_json(const ProofExportReport& report, const Sources& sources);

struct ProofClaim {
    std::string theorem, goal, expected_digest;
};
struct ProofProject {
    proof::Backend backend = proof::Backend::Lean;
    std::filesystem::path directory;
    std::vector<ProofClaim> claims;
};
struct ProofProjectOptions {
    std::filesystem::path root, output_directory;
    std::vector<std::string> roots;
    std::vector<ProofProject> projects;
    // Existing pinned tools, checking budgets and axiom policy; solver settings are unused.
    VerificationOptions tools;
    bool fresh = false;
    std::vector<std::string> claims;
};
struct ProofInputChange {
    std::filesystem::path path;
    std::string previous_digest, digest;
};
struct ProofToolLocation {
    std::filesystem::path generated_file;
    uint32_t generated_line = 0;
    SourceSpan related_source;
};
struct ProofProjectResult {
    ProofExportReport exported;
    std::vector<LeanTheoremReport> claims;
    std::string error, error_code;
    std::string checker_identity, dependency_digest;
    bool checked = false;
    std::vector<std::string> expected_digests;
    std::vector<ProofInputChange> changed_inputs;
    std::filesystem::path tool_log;
    bool previous_inputs_available = false;
    std::vector<ProofToolLocation> tool_locations;
};
struct ProofProjectReport {
    std::vector<ProofProjectResult> projects;
    std::vector<std::string> selected_claims;
    bool ok() const;
};
// Emits compiler-owned files only. init additionally creates missing handwritten templates.
ProofProjectReport emit_proof_projects(Compilation& compilation, const ProofProjectOptions& options,
                                       bool initialize = false);
ProofProjectReport check_proof_projects(Compilation& compilation,
                                        const ProofProjectOptions& options);
std::string proof_project_json(const ProofProjectReport& report, const Sources& sources);
std::string proof_project_text(const ProofProjectReport& report, const Sources& sources);
}
#endif
