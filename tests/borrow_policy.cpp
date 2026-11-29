#include "project_support.h"
#include "yugo/debug.h"
#include "yugo/frontend.h"

using namespace yugo;
namespace {
constexpr bool allow_borrow_check_off = YUGO_TEST_BORROW_CHECK_OFF;
constexpr std::string_view opt_in = "-DYUGO_ALLOW_BORROW_CHECK_OFF=ON";
constexpr std::string_view source = "func main() -> Int { return 67 }\n";

void check_cli_policy(const ProcessResult& result) {
    REQUIRE(result.error.empty());
    CHECK(result.exit_code == (allow_borrow_check_off ? 0 : 1));
    if (!allow_borrow_check_off) {
        CHECK(result.err.find("\"code\":\"E0004\"") != std::string::npos);
        CHECK(result.err.find(opt_in) != std::string::npos);
    }
}
} // namespace

TEST_CASE("only an opted-in compiler accepts disabling borrow checks", "[borrow-policy]") {
    const std::vector<SourceInput> inputs{{"ohrid.yugo", R"(
func main() -> Int {
    var izmir = 67
    let ohrid = borrow izmir
    izmir += 1
    return ohrid.pointee
}
)"}};
    auto checked = compile(inputs);
    INFO(checked->diagnostics.render_text(checked->sources));
    REQUIRE_FALSE(checked->ok());
    CHECK(checked->diagnostics.all().front().code == "E0211");

    CompileOptions options;
    options.borrow_check = false;
    auto trusted = compile(inputs, options);
    INFO(trusted->diagnostics.render_text(trusted->sources));
    if (allow_borrow_check_off) {
        REQUIRE(trusted->ok());
        CHECK_FALSE(trusted->module.borrow_checked);
    } else {
        REQUIRE_FALSE(trusted->ok());
        REQUIRE(trusted->diagnostics.all().size() == 1);
        CHECK(trusted->diagnostics.all().front().code == "E0004");
        CHECK(trusted->diagnostics.all().front().message.find(opt_in) != std::string::npos);
        CHECK(trusted->timings.empty());
    }
}

TEST_CASE("borrow checker build policy applies to CLI and manifest settings", "[borrow-policy]") {
    TempDirectory directory;
    const auto& root = directory.path();
    using project_test::write;
    using project_test::yugoc;
    write(root / "edirne.yugo", source);
    CHECK(yugoc(root, {"--check", "--incremental=off", "--borrow-check=on", "edirne.yugo"}).ok());
    check_cli_policy(yugoc(root, {"--check", "--incremental=off", "--diagnostics=json",
                                  "--borrow-check=off", "edirne.yugo"}));

    write(root / "src/main.yugo", source);
    write(root / "yugo.toml", project_test::manifest("edirne", "[build]\nborrow-check = false\n"));
    check_cli_policy(yugoc(root, {"check", "--incremental=off", "--diagnostics=json"}));
    CHECK(yugoc(root, {"check", "--incremental=off", "--borrow-check=on"}).ok());
}

TEST_CASE("debugger launch honors the compiler borrow checker policy", "[borrow-policy]") {
    debug::ProtocolServer server([](const json::Value&) {});
    auto launch = json::parse(R"({"id":67,"command":"launch","arguments":{"borrowCheck":false,
        "stopOnEntry":true,"wait":true,
        "sources":[{"name":"edirne.yugo","text":"func main() -> Int { return 67 }"}]}})");
    REQUIRE(launch.value);
    auto response = server.dispatch(*launch.value);
    INFO(response.dump());
    CHECK(response.bool_field("success") == allow_borrow_check_off);
    const auto* compilation = server.session().compilation();
    REQUIRE(compilation);
    if (allow_borrow_check_off) {
        REQUIRE(compilation->ok());
        CHECK_FALSE(compilation->module.borrow_checked);
    } else {
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.all().front().code == "E0004");
    }
}
