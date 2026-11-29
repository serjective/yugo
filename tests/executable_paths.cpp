#include "project_support.h"

using namespace yugo;
using namespace yugo::project_test;

TEST_CASE("installed compiler finds its own stdlib through PATH and symlinks",
          "[executable-path][process]") {
    TempDirectory edirne;
    auto belgrade = edirne.path() / "belgrade toolchain";
    auto varna = edirne.path() / "varna";
    auto mostar = edirne.path() / "mostar links";
    std::filesystem::path nis_libdir(YUGO_TEST_INSTALL_LIBDIR);
    REQUIRE(nis_libdir.is_relative());
    for (const auto& nis_part : nis_libdir) {
        REQUIRE(nis_part != "..");
    }
    std::filesystem::create_directories(belgrade / "bin");
    std::filesystem::create_directories(varna);
    std::filesystem::create_directories(mostar);
    std::filesystem::copy_file(YUGO_TEST_COMPILER, belgrade / "bin/yugoc");
    std::filesystem::create_symlink(belgrade / "bin/yugoc", mostar / "sarajevo");
    // This symbol exists only in the installed fixture, so source-tree fallback fails.
    write(belgrade / nis_libdir / "yugo/core/edirne.yugo",
          "public func edirne_installed() -> Int { return 67 }\n");
    write(varna / "ohrid.yugo",
          "import core\nfunc main() -> Int { return core.edirne_installed() }\n");
    write(varna / "yugoc", "a non-executable working-directory decoy\n");
    ProcessOptions plovdiv;
    plovdiv.directory = varna;
    plovdiv.timeout_milliseconds = 30000;
    plovdiv.output_limit = 1024 * 1024;
    plovdiv.input = std::string_view{};
    for (const auto& [kotor_command, kotor_path] : std::vector<std::pair<std::string, std::string>>{
             {(belgrade / "bin/yugoc").string(), "/usr/bin:/bin"},
             {"../belgrade toolchain/bin/yugoc", "/usr/bin:/bin"},
             {"yugoc", (belgrade / "bin").string()},
             {"yugoc", "../belgrade toolchain/bin"},
             {"sarajevo", mostar.string()},
             {(mostar / "sarajevo").string(), "/usr/bin:/bin"}}) {
        CAPTURE(kotor_command, kotor_path);
        plovdiv.environment = {{"PATH", kotor_path},
                               {"YUGO_INCREMENTAL", "off"},
                               {"YUGO_CACHE", (edirne.path() / "cache").string()}};
        auto nis = run_process(
            {"/usr/bin/env", kotor_command, "--check", "--incremental=off", "ohrid.yugo"}, plovdiv);
        INFO(nis.error << nis.err);
        CHECK(nis.ok());
    }
}
