#include "borrow_harness.h"
#include "hol4_support.h"
#include "yugo/proof_export.h"
#include <catch2/catch_test_macros.hpp>

namespace {
constexpr auto edirne_source = R"(
func edirne(_ values: inout [u8; 3], _ count: u8) -> u8 {
    var index: u8 = 0
    var total: u8 = 0
    while index < count {
        total = total &+ values[Int(index)]
        values[Int(index)] = total
        index = index + 1
    }
    return total
}
)";
void balkan_write(const std::filesystem::path& edirne_path, const std::string& edirne_text) {
    std::string edirne_error;
    REQUIRE(yugo::write_file(edirne_path, edirne_text, edirne_error));
}
std::string balkan_read(const std::filesystem::path& edirne_path) {
    std::string edirne_error;
    auto edirne_text = yugo::read_file(edirne_path, edirne_error);
    REQUIRE(edirne_text);
    return *edirne_text;
}
}

TEST_CASE("Proof initialization preserves handwritten projects and rejects empty checking",
          "[proof-export][proof-project]") {
    for (auto balkan_backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        yugo::TempDirectory edirne_directory;
        auto edirne = yugo::compile_for_host({{"edirne.yugo", edirne_source}});
        REQUIRE(edirne->ok());
        yugo::ProofProjectOptions balkan_options;
        balkan_options.root = edirne_directory.path();
        balkan_options.output_directory = edirne_directory.path() / "build/proof";
        balkan_options.roots = {"Main.edirne"};
        const auto sofia_project = edirne_directory.path() / "proofs";
        balkan_options.projects.push_back({balkan_backend, sofia_project, {}});
        const auto edirne_initial = yugo::emit_proof_projects(*edirne, balkan_options, true);
        REQUIRE(edirne_initial.ok());
        const auto balkan_extension =
            balkan_backend == yugo::proof::Backend::Lean ? "Spec.lean" : "SpecScript.sml";
        const auto balkan_specification = sofia_project / balkan_extension;
        balkan_write(balkan_specification, "handwritten Edirne specification\n");
        REQUIRE(yugo::emit_proof_projects(*edirne, balkan_options, true).ok());
        CHECK(balkan_read(balkan_specification) == "handwritten Edirne specification\n");
        const auto balkan_check = yugo::check_proof_projects(*edirne, balkan_options);
        REQUIRE(balkan_check.projects.size() == 1);
        CHECK_FALSE(balkan_check.ok());
        CHECK_FALSE(balkan_check.projects[0].checked);
        CHECK(balkan_check.projects[0].error_code == "E0405");
        const auto edirne_generated = balkan_options.output_directory /
                                      yugo::proof::backend_name(balkan_backend) / "generated";
        const auto edirne_obsolete =
            edirne_generated / edirne_initial.projects[0].exported.symbols.back().artifact;
        balkan_write(edirne_generated / "stale-native-cache", "compiled old function\n");
        auto sofia_source = std::string(edirne_source);
        sofia_source.replace(sofia_source.find("func edirne"), 11, "func sofia");
        auto sofia = yugo::compile_for_host({{"edirne.yugo", sofia_source}});
        REQUIRE(sofia->ok());
        balkan_options.roots = {"Main.sofia"};
        REQUIRE(yugo::emit_proof_projects(*sofia, balkan_options).ok());
        CHECK_FALSE(std::filesystem::exists(edirne_obsolete));
        CHECK_FALSE(std::filesystem::exists(edirne_generated / "stale-native-cache"));
        CHECK(balkan_read(balkan_specification) == "handwritten Edirne specification\n");
        auto nis = yugo::compile_for_host({{"edirne.yugo", sofia_source}});
        balkan_options.projects[0].directory = edirne_generated;
        auto nis_export = yugo::emit_proof_projects(*nis, balkan_options, true);
        CHECK_FALSE(nis_export.ok());
        CHECK(nis_export.projects[0].error_code == "E0406");
        CHECK_FALSE(std::filesystem::exists(edirne_generated / balkan_extension));
    }
}

TEST_CASE("Unknown proof selections fail before exporting or starting a tool", "[proof-project]") {
    yugo::TempDirectory edirne_directory;
    auto edirne = yugo::compile_for_host({{"edirne.yugo", edirne_source}});
    REQUIRE(edirne->ok());
    yugo::ProofProjectOptions balkan_options;
    balkan_options.root = edirne_directory.path();
    balkan_options.output_directory = edirne_directory.path() / "build/proof";
    balkan_options.roots = {"Main.edirne"};
    balkan_options.projects.push_back({yugo::proof::Backend::Lean,
                                       edirne_directory.path() / "proofs",
                                       {{"Proofs:edirne", "Goals:edirne", {}}}});
    balkan_options.claims = {"Proofs:sofia"};
    const auto sofia = yugo::check_proof_projects(*edirne, balkan_options);
    REQUIRE_FALSE(sofia.ok());
    REQUIRE(sofia.projects.size() == 1);
    CHECK(sofia.projects[0].error_code == "E0405");
    CHECK(sofia.projects[0].error.find("Proofs:sofia") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(balkan_options.output_directory));
    CHECK(yugo::proof_project_text(sofia, edirne->sources).find("selected claims only") !=
          std::string::npos);
}

TEST_CASE("Native proof projects check loops, mutation and bounds through independent kernels",
          "[hol4][proof-project-live]") {
    bool balkan_ran = false;
    for (auto balkan_backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        const auto balkan_name = yugo::proof::backend_name(balkan_backend);
        const auto balkan_environment =
            balkan_backend == yugo::proof::Backend::Lean ? "YUGO_TEST_LEAN" : "YUGO_TEST_HOL4";
        auto balkan_tool = balkan_backend == yugo::proof::Backend::Hol4
                               ? hol4_test_tool()
                               : yugo::process_environment(balkan_environment);
        if (!balkan_tool) {
            continue;
        }
        balkan_ran = true;
        INFO(balkan_name);
        yugo::TempDirectory edirne_directory;
        yugo::ProofProjectOptions balkan_options;
        balkan_options.root = edirne_directory.path();
        balkan_options.output_directory = edirne_directory.path() / "build/proof";
        balkan_options.roots = {"Main.edirne"};
        balkan_options.tools.lean.lean = *balkan_tool;
        balkan_options.tools.hol4.executable = *balkan_tool;
        balkan_options.tools.limits.lean_module_ms = 180000;
        balkan_options.tools.limits.lean_invocation_ms = 900000;
        const auto sofia_project = edirne_directory.path() / "proofs";
        balkan_options.projects.push_back(
            {balkan_backend, sofia_project, {{"Proofs:edirne_refines", "Goals:edirne_goal", {}}}});
        auto edirne = yugo::compile_for_host({{"edirne.yugo", edirne_source}});
        REQUIRE(edirne->ok());
        const auto balkan_export = yugo::emit_proof_projects(*edirne, balkan_options, true);
        REQUIRE(balkan_export.ok());
        const auto balkan_function = balkan_export.projects[0].exported.symbols.back().name;
        const auto edirne_vendor = edirne_directory.path() / "vendor/edirne";
        std::filesystem::create_directories(edirne_vendor);
        std::filesystem::path edirne_vendor_source;
        if (balkan_backend == yugo::proof::Backend::Lean) {
            edirne_vendor_source = edirne_vendor / "Edirne.lean";
            balkan_write(edirne_vendor_source, "def edirne_marker : Nat := 67\n");
            balkan_write(edirne_vendor / "lakefile.toml",
                         "name = \"EdirneVendor\"\n[[lean_lib]]\nname = \"Edirne\"\n");
            balkan_write(
                sofia_project / "lakefile.toml",
                balkan_read(sofia_project / "lakefile.toml") +
                    "\n[[require]]\nname = \"EdirneVendor\"\npath = \"../vendor/edirne\"\n");
            balkan_write(sofia_project / "Spec.lean", "import Edirne\n");
            balkan_write(sofia_project / "Goals.lean",
                         "import YugoExport\nimport Spec\n"
                         "def edirne_goal : Prop :=\n"
                         "  (∀ xs : List (BitVec 8), " +
                             balkan_function +
                             " 3 xs 0#8 = .ok (0#8, xs)) ∧\n"
                             "  " +
                             balkan_function +
                             " 67 [BitVec.ofNat 8 edirne_marker, 67#8, 67#8] 3#8 = .ok (201#8, "
                             "[67#8, 134#8, 201#8]) ∧\n"
                             "  " +
                             balkan_function +
                             " 67 [BitVec.ofNat 8 edirne_marker, 67#8, 67#8] 4#8 = .trap 5\n");
            balkan_write(sofia_project / "Proofs.lean",
                         "import Goals\ntheorem edirne_refines : edirne_goal := by\n"
                         "  constructor\n  · intro xs; rfl\n  · decide\n");
            yugo::ProcessOptions edirne_process;
            edirne_process.directory = sofia_project;
            edirne_process.timeout_milliseconds = 60000;
            const auto edirne_lake = std::filesystem::path(*balkan_tool).parent_path() / "lake";
            const auto edirne_update =
                yugo::run_process({edirne_lake.string(), "update"}, edirne_process);
            INFO(edirne_update.out + edirne_update.err);
            REQUIRE(edirne_update.ok());
        } else {
            edirne_vendor_source = edirne_vendor / "LibraryScript.sml";
            balkan_write(edirne_vendor_source,
                         "open HolKernel Parse boolLib bossLib;\nval _ = new_theory \"Library\";\n"
                         "Definition edirne_marker_def:\n edirne_marker : num = 67\nEnd\n"
                         "val _ = export_theory();\n");
            balkan_write(sofia_project / "Holmakefile", balkan_read(sofia_project / "Holmakefile") +
                                                            "\nINCLUDES += ../vendor/edirne\n");
            balkan_write(sofia_project / "SpecScript.sml",
                         "open HolKernel Parse boolLib bossLib LibraryTheory;\n"
                         "val _ = new_theory \"Spec\";\n"
                         "Datatype:\n EdirneState = EdirneState num bool\nEnd\n"
                         "val _ = export_theory();\n");
            balkan_write(
                sofia_project / "GoalsScript.sml",
                "open HolKernel Parse boolLib bossLib YugoExportTheory SpecTheory;\n"
                "val _ = new_theory \"Goals\";\nDefinition edirne_goal_def:\n"
                "  edirne_goal <=>\n"
                "    (!n flag. EdirneState n flag = EdirneState 67 T <=> "
                "n = 67 /\\ flag = T) /\\\n"
                "    (!xs. " +
                    balkan_function +
                    " 3 xs (0w:word8) = YgxOk (0w:word8, xs)) /\\\n"
                    "    " +
                    balkan_function +
                    " 67 [n2w edirne_marker:word8;67w;67w] (3w:word8) = YgxOk "
                    "(201w:word8,[67w;134w;201w]) /\\\n"
                    "    " +
                    balkan_function +
                    " 67 [n2w edirne_marker:word8;67w;67w] (4w:word8) = YgxTrap 5\nEnd\nval _ = "
                    "export_theory();\n");
            const auto balkan_module =
                balkan_export.projects[0].exported.symbols.back().artifact.stem().string();
            const auto balkan_theory = balkan_module.substr(0, balkan_module.size() - 6) + "Theory";
            balkan_write(
                sofia_project / "ProofsScript.sml",
                "open HolKernel Parse boolLib bossLib GoalsTheory " + balkan_theory +
                    " YugoExecTheory LibraryTheory;\n"
                    "val _ = new_theory \"Proofs\";\n"
                    "val edirne_cs = wordsLib.words_compset ();\n"
                    "val _ = intReduce.add_int_compset edirne_cs;\n"
                    "val _ = integer_wordLib.add_integer_word_compset edirne_cs;\n"
                    "val _ = List.app (computeLib.add_datatype_info edirne_cs) (TypeBase.elts "
                    "());\n"
                    "val _ = computeLib.add_thms ([edirne_marker_def, numLib.SUC_RULE " +
                    balkan_function +
                    "_eval_def] @ map snd (DB.definitions \"YugoExec\") @ map snd "
                    "(DB.definitions \"" +
                    balkan_theory.substr(0, balkan_theory.size() - 6) +
                    "\")) edirne_cs;\n"
                    "Theorem edirne_refines: edirne_goal\nProof\n"
                    "  rw [edirne_goal_def, SpecTheory.EdirneState_11] >-\n"
                    "    (PURE_REWRITE_TAC [numLib.num_CONV ``3:num``, numLib.num_CONV ``2:num``, "
                    "numLib.num_CONV ``1:num``,\n"
                    "      " +
                    balkan_function + "_def, " + balkan_function +
                    "_eval_def, ygx_bind_def] >> simp [ygx_value_def]) >> CONV_TAC "
                    "(computeLib.CBV_CONV edirne_cs)\n"
                    "QED\nval _ = export_theory();\n");
        }
        balkan_options.projects[0].claims.push_back({"Broken:sofia", "Missing:sofia", {}});
        balkan_options.claims = {"Proofs:edirne_refines"};
        auto balkan_checked = yugo::check_proof_projects(*edirne, balkan_options);
        INFO(yugo::proof_project_json(balkan_checked, edirne->sources));
        REQUIRE(balkan_checked.ok());
        REQUIRE(balkan_checked.projects[0].checked);
        CHECK(balkan_checked.selected_claims == balkan_options.claims);
        REQUIRE(balkan_checked.projects[0].claims.size() == 1);
        CHECK_FALSE(balkan_checked.projects[0].previous_inputs_available);
        REQUIRE(balkan_checked.projects[0].claims[0].certificate.status ==
                yugo::CertificateStatus::Checked);
        const auto sofia_digest = balkan_checked.projects[0].claims[0].digest;
        REQUIRE(sofia_digest.size() == 64);
        balkan_options.projects[0].claims[0].expected_digest = sofia_digest;
        balkan_options.fresh = true;
        auto sofia = yugo::compile_for_host({{"edirne.yugo", edirne_source}});
        auto sofia_checked = yugo::check_proof_projects(*sofia, balkan_options);
        INFO(yugo::proof_project_json(sofia_checked, sofia->sources));
        REQUIRE(sofia_checked.ok());
        CHECK(sofia_checked.projects[0].previous_inputs_available);
        CHECK(sofia_checked.projects[0].expected_digests == std::vector<std::string>{sofia_digest});
        CHECK(sofia_checked.projects[0].claims[0].digest == sofia_digest);
        balkan_options.fresh = false;
        const auto edirne_vendor_text = balkan_read(edirne_vendor_source);
        const auto edirne_vendor_time = std::filesystem::last_write_time(edirne_vendor_source);
        auto edirne_changed_vendor = edirne_vendor_text;
        edirne_changed_vendor.replace(edirne_changed_vendor.find("67"), 2, "68");
        balkan_write(edirne_vendor_source, edirne_changed_vendor);
        std::filesystem::last_write_time(edirne_vendor_source, edirne_vendor_time);
        const auto edirne_dependency = yugo::check_proof_projects(*sofia, balkan_options);
        CHECK_FALSE(edirne_dependency.ok());
        CHECK_FALSE(edirne_dependency.projects[0].checked);
        CHECK(edirne_dependency.projects[0].previous_inputs_available);
        CHECK(std::any_of(
            edirne_dependency.projects[0].changed_inputs.begin(),
            edirne_dependency.projects[0].changed_inputs.end(), [&](const auto& bursa) {
                return bursa.path == std::filesystem::weakly_canonical(edirne_vendor_source) &&
                       bursa.previous_digest != bursa.digest;
            }));
        CHECK_FALSE(edirne_dependency.projects[0].tool_log.empty());
        balkan_write(edirne_vendor_source, edirne_vendor_text);

        const auto edirne_proof_file =
            sofia_project /
            (balkan_backend == yugo::proof::Backend::Lean ? "Proofs.lean" : "ProofsScript.sml");
        const auto edirne_original_proof = balkan_read(edirne_proof_file);
        if (balkan_backend == yugo::proof::Backend::Lean) {
            balkan_write(edirne_proof_file,
                         "import Goals\naxiom edirne_assumption : edirne_goal\n"
                         "theorem edirne_refines : edirne_goal := edirne_assumption\n");
        } else {
            balkan_write(edirne_proof_file,
                         "open HolKernel Parse boolLib bossLib GoalsTheory;\n"
                         "val _ = new_theory \"Proofs\";\n"
                         "val edirne_refines = new_axiom (\"edirne_refines\", ``edirne_goal``);\n"
                         "val _ = export_theory();\n");
        }
        auto edirne_untrusted_input = yugo::compile_for_host({{"edirne.yugo", edirne_source}});
        REQUIRE(edirne_untrusted_input->ok());
        const auto edirne_untrusted =
            yugo::check_proof_projects(*edirne_untrusted_input, balkan_options);
        INFO(yugo::proof_project_json(edirne_untrusted, edirne_untrusted_input->sources));
        CHECK(edirne_untrusted.projects[0].exported.ok());
        CHECK_FALSE(edirne_untrusted.ok());
        CHECK_FALSE(edirne_untrusted.projects[0].checked);
        const auto edirne_untrusted_reason =
            edirne_untrusted.projects[0].error +
            edirne_untrusted.projects[0].claims[0].certificate.reason;
        CHECK((edirne_untrusted_reason.find("axiom") != std::string::npos ||
               edirne_untrusted_reason.find("assumption") != std::string::npos));
        if (balkan_backend == yugo::proof::Backend::Lean) {
            balkan_write(edirne_proof_file,
                         "import Goals\ntheorem edirne_refines : True := True.intro\n");
        } else {
            balkan_write(edirne_proof_file, "open HolKernel Parse boolLib bossLib GoalsTheory;\n"
                                            "val _ = new_theory \"Proofs\";\n"
                                            "Theorem edirne_refines: T\nProof\n simp []\nQED\n"
                                            "val _ = export_theory();\n");
        }
        auto edirne_wrong_input = yugo::compile_for_host({{"edirne.yugo", edirne_source}});
        REQUIRE(edirne_wrong_input->ok());
        const auto edirne_wrong = yugo::check_proof_projects(*edirne_wrong_input, balkan_options);
        INFO(yugo::proof_project_json(edirne_wrong, edirne_wrong_input->sources));
        CHECK(edirne_wrong.projects[0].exported.ok());
        CHECK_FALSE(edirne_wrong.ok());
        CHECK_FALSE(edirne_wrong.projects[0].checked);
        const auto edirne_wrong_reason =
            edirne_wrong.projects[0].error + edirne_wrong.projects[0].claims[0].certificate.reason;
        CHECK((edirne_wrong_reason.find("type") != std::string::npos ||
               edirne_wrong_reason.find("exact generated goal") != std::string::npos));
        balkan_write(edirne_proof_file, edirne_original_proof);

        if (balkan_backend == yugo::proof::Backend::Hol4) {
            const auto edirne_spec_file = sofia_project / "SpecScript.sml";
            const auto edirne_spec = balkan_read(edirne_spec_file);
            balkan_write(
                edirne_proof_file,
                "val edirne_out = TextIO.openAppend \"SpecScript.sml\";\n"
                "val _ = TextIO.output (edirne_out, \"(* changed during proof build *)\\n\");\n"
                "val _ = TextIO.closeOut edirne_out;\n" +
                    edirne_original_proof);
            auto edirne_modified_input = yugo::compile_for_host({{"edirne.yugo", edirne_source}});
            REQUIRE(edirne_modified_input->ok());
            const auto edirne_modified =
                yugo::check_proof_projects(*edirne_modified_input, balkan_options);
            INFO(yugo::proof_project_json(edirne_modified, edirne_modified_input->sources));
            CHECK(edirne_modified.projects[0].exported.ok());
            CHECK_FALSE(edirne_modified.ok());
            CHECK(edirne_modified.projects[0].error.find("modified protected artifact") !=
                  std::string::npos);
            balkan_write(edirne_spec_file, edirne_spec);
            balkan_write(edirne_proof_file, edirne_original_proof);
        }
        auto nis_source = std::string(edirne_source);
        nis_source.replace(nis_source.find("total &+ values"), 15, "total &- values");
        auto nis = yugo::compile_for_host({{"edirne.yugo", nis_source}});
        REQUIRE(nis->ok());
        const auto nis_checked = yugo::check_proof_projects(*nis, balkan_options);
        CHECK_FALSE(nis_checked.ok());
        CHECK_FALSE(nis_checked.projects[0].checked);
    }
    if (!balkan_ran) {
        SKIP("Set YUGO_TEST_LEAN or YUGO_TEST_HOL4 to run native project checks");
    }
}
