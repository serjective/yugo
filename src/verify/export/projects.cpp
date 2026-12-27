#include "program.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <fstream>
#include <set>

namespace yugo {
namespace {
bool contains_path(const std::filesystem::path& root, const std::filesystem::path& path) {
    const auto relative = std::filesystem::weakly_canonical(path).lexically_relative(
        std::filesystem::weakly_canonical(root));
    return !relative.empty() && !relative.is_absolute() && *relative.begin() != "..";
}
void discard_obsolete_export(const std::filesystem::path& root,
                             const std::vector<ProofArtifact>& artifacts) {
    if (std::filesystem::is_symlink(root)) {
        throw std::runtime_error("generated output must not be a symlink: " + root.string());
    }
    if (!std::filesystem::exists(root / "export.json")) {
        return;
    }
    std::string error;
    auto previous = read_file(root / "export.json", error, 64 * 1024 * 1024);
    auto parsed = previous ? json::parse(*previous, {64 * 1024 * 1024, 64}) : json::ParseResult{};
    const auto* files = parsed.value ? parsed.value->find("artifacts") : nullptr;
    if (!files || !files->is_array()) {
        throw std::runtime_error("invalid previous generated export: " + root.string());
    }
    std::set<std::string> current;
    for (const auto& artifact : artifacts) {
        current.insert(artifact.path.generic_string());
    }
    for (const auto& file : files->items()) {
        auto path = file.string_field("path");
        if (!path) {
            throw std::runtime_error("invalid previous generated artifact identity");
        }
        if (!current.contains(std::string(*path))) {
            // Removed/renamed functions must not remain importable through stale native
            // objects. This entire directory is compiler-owned; handwritten projects
            // are separate. Ordinary body edits retain the native incremental cache.
            std::filesystem::remove_all(root);
            return;
        }
    }
}
void write_generated(const std::filesystem::path& root, const ProofArtifact& artifact) {
    const auto path = root / artifact.path;
    if (artifact.path.is_absolute() ||
        artifact.path.generic_string().find("..") != std::string::npos) {
        throw std::runtime_error("invalid generated artifact path");
    }
    for (auto cursor = path; cursor != root.parent_path() && !cursor.empty();
         cursor = cursor.parent_path()) {
        std::error_code ec;
        if (std::filesystem::is_symlink(cursor, ec)) {
            throw std::runtime_error("generated output must not traverse a symlink: " +
                                     cursor.string());
        }
    }
    std::string error;
    auto previous = read_file(path, error);
    if (previous && *previous == artifact.text) {
        return;
    }
    std::filesystem::create_directories(path.parent_path());
    if (!write_file_atomic(path, artifact.text, error)) {
        throw std::runtime_error(error);
    }
}
void create_missing(const std::filesystem::path& path, const std::string& text) {
    if (std::filesystem::exists(path)) {
        return;
    }
    std::filesystem::create_directories(path.parent_path());
    std::string error;
    if (!write_file_atomic(path, text, error)) {
        throw std::runtime_error(error);
    }
}
std::string toml_string(const std::string& s) {
    return json::Value(s).dump();
}
void project_files(const ProofProject& project, const std::filesystem::path& generated,
                   const ProofExportReport& exported, bool initialize) {
    const auto relative = std::filesystem::relative(generated, project.directory).generic_string();
    if (project.backend == proof::Backend::Lean) {
        std::string roots;
        for (const auto& artifact : exported.artifacts) {
            if (artifact.path.extension() != ".lean") {
                continue;
            }
            auto name = artifact.path;
            name.replace_extension();
            auto module = name.generic_string();
            std::replace(module.begin(), module.end(), '/', '.');
            roots += (roots.empty() ? "" : ", ") + toml_string(module);
        }
        write_generated(generated,
                        {"lakefile.toml",
                         "name = \"YugoGenerated\"\nversion = \"0.1.0\"\ndefaultTargets = "
                         "[\"YugoGenerated\"]\n[[lean_lib]]\nname = \"YugoGenerated\"\nroots = [" +
                             roots + "]\n"});
        write_generated(generated, {"lean-toolchain", "leanprover/lean4:v4.34.1\n"});
        if (initialize) {
            create_missing(project.directory / "lakefile.toml",
                           "name = \"YugoProofs\"\nversion = \"0.1.0\"\ndefaultTargets = "
                           "[\"Proofs\"]\n[[require]]\nname = \"YugoGenerated\"\npath = " +
                               toml_string(relative) +
                               "\n[[lean_lib]]\nname = \"Proofs\"\nroots = [\"Spec\", \"Goals\", "
                               "\"Proofs\"]\n");
            create_missing(project.directory / "lean-toolchain", "leanprover/lean4:v4.34.1\n");
            create_missing(project.directory / "Spec.lean",
                           "-- Handwritten reference semantics, independent of generated "
                           "definitions.\nnamespace Spec\nend Spec\n");
            create_missing(project.directory / "Goals.lean",
                           "import YugoExport\nimport Spec\n-- Define reviewed propositions here; "
                           "use YugoExec.TotalRefines for total correctness.\n");
            create_missing(project.directory / "Proofs.lean",
                           "import Goals\n-- Prove the reviewed goals here. Register "
                           "MODULE:DECLARATION claims in yugo.toml.\n");
        }
    } else {
        const bool machine = std::ranges::any_of(
            exported.artifacts, [](const auto& file) { return file.path == "YugoArm8Script.sml"; });
        const auto includes =
            machine ? std::string("INCLUDES = ") + proof::exec::arm8_include + "\n"
                    : "# Generated executable model; use the pinned logging kernel.\n";
        write_generated(generated, {"Holmakefile", includes});
        if (initialize) {
            create_missing(project.directory / "Holmakefile", "INCLUDES = " + relative + "\n");
            create_missing(
                project.directory / "SpecScript.sml",
                "open HolKernel Parse boolLib bossLib;\nval _ = new_theory \"Spec\";\n(* "
                "Independent reference semantics. *)\nval _ = export_theory();\n");
            create_missing(project.directory / "GoalsScript.sml",
                           "open HolKernel Parse boolLib bossLib YugoExportTheory SpecTheory;\nval "
                           "_ = new_theory \"Goals\";\n(* Define reviewed propositions using "
                           "ygx_total_refines. *)\nval _ = export_theory();\n");
            create_missing(project.directory / "ProofsScript.sml",
                           "open HolKernel Parse boolLib bossLib GoalsTheory;\nval _ = new_theory "
                           "\"Proofs\";\n(* Prove the goals and register Proofs:THEOREM claims in "
                           "yugo.toml. *)\nval _ = export_theory();\n");
        }
    }
}
}
bool ProofProjectReport::ok() const {
    return !projects.empty() && std::all_of(projects.begin(), projects.end(), [](const auto& p) {
        return p.exported.ok() && p.error.empty();
    });
}
ProofProjectReport emit_proof_projects(Compilation& c, const ProofProjectOptions& options,
                                       bool initialize) {
    ProofProjectReport report;
    for (const auto& project : options.projects) {
        ProofProjectResult result;
        ProofExportOptions settings;
        settings.backend = project.backend;
        settings.roots = options.roots;
        result.exported = export_proof(c, settings);
        if (result.exported.ok()) {
            try {
                const auto generated =
                    options.output_directory / proof::backend_name(project.backend) / "generated";
                if (contains_path(generated, project.directory) ||
                    contains_path(project.directory, generated)) {
                    throw proof::exec::Failure(
                        {},
                        "handwritten and generated proof projects must have separate directories",
                        "E0406");
                }
                discard_obsolete_export(generated, result.exported.artifacts);
                for (const auto& artifact : result.exported.artifacts) {
                    write_generated(generated, artifact);
                }
                project_files(project, generated, result.exported, initialize);
                write_generated(generated, {"export.json",
                                            proof_export_json(result.exported, c.sources) + "\n"});
            } catch (const proof::exec::Failure& e) {
                result.error = e.what();
                result.error_code = e.code;
                c.diagnostics.error(e.code, e.span, result.error);
            } catch (const std::exception& e) {
                result.error = e.what();
                result.error_code = "E0002";
                c.diagnostics.error(result.error_code, {}, result.error);
            }
        }
        report.projects.push_back(std::move(result));
    }
    if (report.projects.empty()) {
        c.diagnostics.error("E0408", {}, "no proof backend selected");
    }
    return report;
}
ProofProjectReport check_proof_projects(Compilation& c, const ProofProjectOptions& options) {
    auto selection_error = [&](std::string code, std::string message) {
        ProofProjectReport report;
        ProofProjectResult result;
        result.error_code = std::move(code);
        result.error = std::move(message);
        c.diagnostics.error(result.error_code, {}, result.error);
        report.projects.push_back(std::move(result));
        return report;
    };
    if (options.claims.size() > 10000) {
        return selection_error("E0900", "proof claim selection budget exhausted");
    }
    if (std::any_of(options.claims.begin(), options.claims.end(),
                    [](const auto& name) { return name.empty() || name.size() > 1024; })) {
        return selection_error(
            "E0405", "proof claim selections must name MODULE:DECLARATION (up to 1024 bytes)");
    }
    auto selected = options;
    if (!options.claims.empty()) {
        const std::set<std::string> requested(options.claims.begin(), options.claims.end());
        auto pending = requested;
        for (auto& project : selected.projects) {
            std::erase_if(project.claims, [&](const auto& claim) {
                if (!requested.contains(claim.theorem)) {
                    return true;
                }
                pending.erase(claim.theorem);
                return false;
            });
        }
        if (!pending.empty()) {
            auto report = selection_error(
                "E0405", "no registered claim matches '" + *pending.begin() +
                             "' in the selected backends; use its exact MODULE:DECLARATION name");
            report.selected_claims = options.claims;
            return report;
        }
        std::erase_if(selected.projects,
                      [](const auto& project) { return project.claims.empty(); });
    }
    selected.claims.clear();
    auto report = emit_proof_projects(c, selected);
    report.selected_claims = options.claims;
    for (size_t i = 0; i < report.projects.size(); ++i) {
        auto& result = report.projects[i];
        if (!result.exported.ok() || !result.error.empty()) {
            continue;
        }
        try {
            proof::exec::check_project(selected.projects[i], selected, result);
        } catch (const proof::exec::Failure& e) {
            result.error = e.what();
            result.error_code = e.code;
            c.diagnostics.error(e.code, e.span, result.error);
        } catch (const std::exception& e) {
            result.error = e.what();
            result.error_code = "E0406";
            c.diagnostics.error(result.error_code, {}, result.error);
        }
        if (!result.error.empty()) {
            result.checked = false;
            for (auto& claim : result.claims) {
                if (claim.certificate.status == CertificateStatus::NotRequested) {
                    claim.certificate.status = result.error_code == "E0900"
                                                   ? CertificateStatus::ResourceLimit
                                                   : CertificateStatus::ToolError;
                    claim.certificate.reason = result.error;
                }
            }
        }
    }
    return report;
}
std::string proof_project_json(const ProofProjectReport& report, const Sources& sources) {
    auto root = json::Value::object();
    auto projects = json::Value::array();
    root.set("schema", 1);
    root.set("complete", report.ok());
    auto selection = json::Value::array();
    for (const auto& name : report.selected_claims) {
        selection.push(name);
    }
    root.set("selectedClaims", std::move(selection));
    for (const auto& p : report.projects) {
        auto item = *json::parse(proof_export_json(p.exported, sources)).value;
        item.set("checked", p.checked);
        item.set("checkerIdentity", p.checker_identity);
        item.set("dependencyDigest", p.dependency_digest);
        item.set("projectError", p.error);
        item.set("projectErrorCode", p.error_code);
        item.set("toolLog", p.tool_log.generic_string());
        item.set("previousInputsAvailable", p.previous_inputs_available);
        auto changes = json::Value::array();
        for (const auto& change : p.changed_inputs) {
            auto value = json::Value::object();
            value.set("path", change.path.generic_string());
            value.set("previousDigest", change.previous_digest);
            value.set("digest", change.digest);
            changes.push(std::move(value));
        }
        item.set("changedInputs", std::move(changes));
        auto locations = json::Value::array();
        for (const auto& location : p.tool_locations) {
            auto value = json::Value::object();
            value.set("generatedFile", location.generated_file.generic_string());
            value.set("generatedLine", location.generated_line);
            const auto position = sources.position(location.related_source);
            value.set("relatedSource", sources.output_name(location.related_source.file));
            value.set("line", position.line);
            value.set("column", position.column);
            locations.push(std::move(value));
        }
        item.set("toolLocations", std::move(locations));
        auto claims = json::Value::array();
        for (size_t i = 0; i < p.claims.size(); ++i) {
            const auto& claim = p.claims[i];
            auto value = json::Value::object();
            auto axioms = json::Value::array();
            for (const auto& a : claim.certificate.axioms) {
                axioms.push(a);
            }
            value.set("theorem", claim.name);
            value.set("goal", claim.goal);
            value.set("digest", claim.digest);
            value.set("expectedDigest", i < p.expected_digests.size() ? p.expected_digests[i] : "");
            value.set("status", certificate_status_name(claim.certificate.status));
            value.set("reason", claim.certificate.reason);
            value.set("axioms", std::move(axioms));
            claims.push(std::move(value));
        }
        item.set("claims", std::move(claims));
        projects.push(std::move(item));
    }
    root.set("projects", std::move(projects));
    return root.dump();
}
std::string proof_project_text(const ProofProjectReport& report, const Sources& sources) {
    std::string text;
    if (!report.selected_claims.empty()) {
        text = "Checking selected claims only.\n";
    }
    for (const auto& p : report.projects) {
        text += (p.exported.backend.empty() ? "proof" : p.exported.backend) + ": ";
        text += p.checked                            ? "checked\n"
                : p.exported.ok() && p.error.empty() ? "exported\n"
                                                     : "failed\n";
        for (size_t i = 0; i < p.claims.size(); ++i) {
            const auto& claim = p.claims[i];
            text += "  " + std::string(certificate_status_name(claim.certificate.status)) + " " +
                    claim.name + "\n";
            if (!claim.certificate.reason.empty()) {
                text += "    " + claim.certificate.reason + "\n";
            }
            if (i < p.expected_digests.size() && !p.expected_digests[i].empty() &&
                !claim.digest.empty() && p.expected_digests[i] != claim.digest) {
                text += "    reviewed goal: " + p.expected_digests[i] +
                        "\n    current goal:  " + claim.digest +
                        "\n    Review the goal and its dependencies before updating the pin.\n";
            }
        }
        for (size_t i = 0; i < std::min(p.changed_inputs.size(), size_t(20)); ++i) {
            text += "  changed input: " + p.changed_inputs[i].path.string() + "\n";
        }
        if (p.changed_inputs.size() > 20) {
            text += "  " + std::to_string(p.changed_inputs.size() - 20) +
                    " more changed inputs; use --format json for the complete list.\n";
        }
        if (!p.error.empty()) {
            text += "  " + p.error + "\n";
        }
        if (!p.tool_log.empty()) {
            text += "  tool log: " + p.tool_log.string() + "\n";
        }
        for (const auto& location : p.tool_locations) {
            const auto position = sources.position(location.related_source);
            text += "  related Yugo source: " + sources.output_name(location.related_source.file) +
                    ":" + std::to_string(position.line) + ":" + std::to_string(position.column) +
                    " (" + location.generated_file.string() + ":" +
                    std::to_string(location.generated_line) + ")\n";
        }
    }
    return text;
}
}
