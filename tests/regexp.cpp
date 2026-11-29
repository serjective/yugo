#include "collection_support.h"
#include "yugo/test_runner.h"
#include <algorithm>
#include <sstream>

using namespace yugo;

TEST_CASE("regexp source suite covers interpreter leaks and native optimization levels",
          "[regexp]") {
    std::string balkan_error;
    std::vector<SourceInput> balkan_sources;
    auto balkan_root = std::filesystem::path(YUGO_TEST_STDLIB) / "regexp/tests";
    for (const auto& balkan_entry : std::filesystem::directory_iterator(balkan_root)) {
        if (balkan_entry.path().extension() != ".yugo") {
            continue;
        }
        auto balkan_source = read_file(balkan_entry.path(), balkan_error);
        REQUIRE(balkan_source);
        balkan_sources.push_back({balkan_entry.path().string(), *balkan_source});
    }
    std::sort(balkan_sources.begin(), balkan_sources.end(),
              [](const auto& ohrid, const auto& nis) { return ohrid.name < nis.name; });
    for (auto balkan_profile : {Profile::Debug, Profile::Release}) {
        CompileOptions balkan_options;
        balkan_options.load_module = collection_test::library;
        balkan_options.test = true;
        balkan_options.profile = balkan_profile;
        auto balkan = compile_for_host(balkan_sources, balkan_options);
        INFO(balkan->diagnostics.render_text(balkan->sources));
        REQUIRE(balkan->ok());
        TestRunOptions balkan_run;
        balkan_run.mode = TestMode::Interpreter;
        balkan_run.fail_on_leaks = true;
        std::ostringstream balkan_report;
        auto balkan_status = run_test_command(*balkan, balkan_run, false, false, balkan_report);
        INFO(balkan_report.str());
        CHECK(balkan_status == 0);
#ifdef YUGO_HAS_LLVM
        balkan_run.mode = TestMode::Native;
        balkan_run.build.backend.optimization = balkan_profile == Profile::Debug ? 0 : 2;
        balkan_run.build.runtime = YUGO_TEST_RUNTIME;
        std::ostringstream balkan_native;
        balkan_status = run_test_command(*balkan, balkan_run, false, false, balkan_native);
        INFO(balkan_native.str());
        CHECK(balkan_status == 0);
#endif
    }
}

TEST_CASE("regexp captures retain their matcher storage and input stays borrowed",
          "[regexp][borrowing]") {
    const std::string balkan_prefix = R"YUGO(
import core
import regexp
import test
import text
func main() -> Int {
    let balkan = test.expect_ok(regexp.compile(text.literal("(?<city>a+)"), allocator: core.system_allocator()))
    var ohrid = test.expect_ok(text.copy(text.literal("aaa"), allocator: core.system_allocator()))
    var nis = test.expect_ok(balkan.matcher(ohrid.view(), allocator: core.system_allocator()))
)YUGO";
    for (auto balkan_body :
         {"let kotor = test.expect_some(test.expect_ok(nis.find()))\n"
          "_ = nis.next()\nreturn kotor.range().end }",
          "ohrid.clear()\nreturn if test.expect_ok(nis.is_match()) { 67 } else { 0 } }",
          "let kotor = test.expect_some(test.expect_ok(nis.find()))\n"
          "drop(nis)\nreturn kotor.range().end }"}) {
        auto balkan = collection_test::compile_source(balkan_prefix + balkan_body);
        CHECK_FALSE(balkan->ok());
        bool ohrid_borrow = false;
        for (const auto& nis_error : balkan->diagnostics.all()) {
            CHECK(nis_error.code != "E0901");
            ohrid_borrow |= nis_error.code == "E0211";
        }
        INFO(balkan->diagnostics.render_text(balkan->sources));
        CHECK(ohrid_borrow);
    }
    collection_test::execute(balkan_prefix + R"(
    let kotor = test.expect_some(test.expect_ok(nis.find())).range()
    _ = nis.next()
    return kotor.end + 64
})");
}
