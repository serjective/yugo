#pragma once
#include "tree.h"

namespace yugo::project {
bool forbidden_patch_path(std::string path);
bool patchable_dependency(const Manifest& manifest, std::string_view alias,
                          const PackageNode& node);
// Local checkouts exclude Git metadata and Yugo's own generated state. Use
// this same selection for hashing, staging, editor inputs and patch diff.
bool inspect_checkout(const std::filesystem::path& root, bool native,
                      const std::filesystem::path& copy, TreeFiles* files, std::string& error);
// A missing verified base selects a local checkout. Its hash is recorded in
// the patch entry, leaving the unpatched path dependency semantics unchanged.
std::optional<std::filesystem::path>
prepare_patches(const std::filesystem::path& root, const std::filesystem::path& upstream,
                std::optional<std::string> verified_base, const std::string& id,
                const std::vector<PatchFile>& patches, bool locked, Lock& lock, Sources& sources,
                Diagnostics& diagnostics);
void explain_patched_sources(const PackageGraph& graph, const Sources& inputs,
                             Compilation& compilation);
// Publish a complete new project-relative patch without overwriting an existing file.
bool publish_patch(const std::filesystem::path& root, const std::string& output,
                   std::string_view text, Diagnostics& diagnostics);
struct PatchOrigin {
    std::string path;
    uint32_t offset;
    SourceSpan patch;
};
bool apply_structural_patch(const std::filesystem::path& stage, FileId file,
                            std::vector<PatchOrigin>& origins, Sources& sources,
                            Diagnostics& diagnostics);
std::optional<std::string> initial_patch(const std::filesystem::path& root, std::string_view module,
                                         std::string_view selector, std::string_view operation,
                                         Sources& sources, Diagnostics& diagnostics);
} // namespace yugo::project
