#include "yugo/rewrite.h"
#include "git_support.h"
#include "yugo/json.h"

using namespace yugo;
namespace {
struct Preview {
    Sources sources;
    Diagnostics diagnostics;
    std::vector<rewrite::Match> matches;

    Preview(std::string rules, std::vector<std::string> files) {
        auto rule_file = sources.add("bursa.yugorewrite", std::move(rules));
        std::vector<FileId> inputs;
        for (auto& text : files) {
            inputs.push_back(
                sources.add("tuna" + std::to_string(inputs.size()) + ".yugo", std::move(text)));
        }
        matches = rewrite::preview(sources, rule_file, inputs, diagnostics);
    }
};
} // namespace

TEST_CASE("rewrite previews preserve nested expressions and exact source locations", "[rewrite]") {
    Preview izmir(R"(rewrite { system.allocate($size) }
                     into { system.aligned($size, 16) }
                     expect matches 2)",
                  {R"yugo(func bursa(_ n: Int) {
    let a = system /* space */ .allocate((n + 1) * 2)
    let b = system.allocate(size: n)
    let c = other.allocate(n)
    let d = "system.allocate(67)"
    // system.allocate(67)
})yugo",
                   "func edirne() { return system.allocate(ankara(67 /* simit */)) }"});
    INFO(izmir.diagnostics.render_text(izmir.sources));
    REQUIRE_FALSE(izmir.diagnostics.has_errors());
    REQUIRE(izmir.matches.size() == 2);
    const auto& first = izmir.matches.front();
    CHECK(izmir.sources.text(first.expression) == "system /* space */ .allocate((n + 1) * 2)");
    CHECK(first.replacement == "system.aligned((n + 1) * 2, 16)");
    REQUIRE(first.captures.size() == 1);
    CHECK(first.captures.front().name == "size");
    CHECK(izmir.sources.text(first.captures.front().expression) == "(n + 1) * 2");
    CHECK(izmir.sources.position(first.expression).line == 2);
    CHECK(izmir.matches.back().replacement == "system.aligned(ankara(67 /* simit */), 16)");
    CHECK(first.expression.file != izmir.matches.back().expression.file);
}

TEST_CASE("rewrite rules compare syntax, labels and literals and group operands", "[rewrite]") {
    Preview varna(R"(rewrite { $r.simit(at: $i) } into { $r.borek($i) } expect matches 1
rewrite { ayva($b) } into { $b * 2 } expect matches 1
rewrite { "lira $name" } into { "lira $value" } expect matches 1
rewrite { $a + 67 } into { add($a, 67) } expect matches 1
rewrite { zeytin($x) } into { $x } expect matches 0)",
                  {R"(func sofia() {
    let a = market[ankara()].simit(at: i + 1)
    let b = simit(at: i)
    let c = market.simit(instead: i)
    let d = ayva(van - 1)
    let e = "lira _name"
    let f = "lira $name"
    let g = (belgrade + 67) * 2
    let h = (belgrade - 67) * 2
})"});
    INFO(varna.diagnostics.render_text(varna.sources));
    REQUIRE_FALSE(varna.diagnostics.has_errors());
    REQUIRE(varna.matches.size() == 4);
    CHECK(varna.matches[0].replacement == "market[ankara()].borek(i + 1)");
    CHECK(varna.matches[1].replacement == "(van - 1) * 2");
    CHECK(varna.matches[2].replacement == R"("lira $value")");
    CHECK(varna.matches[3].replacement == "add(belgrade, 67)");
    CHECK(varna.sources.text(varna.matches[3].expression) == "belgrade + 67");
}

TEST_CASE("rewrite errors suppress every partial result", "[rewrite][diagnostics]") {
    for (auto [rule, code] : std::vector<std::pair<std::string, std::string>>{
             {"rewrite { f($a) } into { g($a, $a) }", "E0581"},
             {"rewrite { f($a, $b) } into { g($b, $a) }", "E0581"},
             {"rewrite { f($a) } into { g() }", "E0581"},
             {"rewrite { f($a) } into { g($b) }", "E0581"},
             {"rewrite { f($a, $a) } into { g($a) }", "E0581"},
             {"rewrite { f($a) } into { g($a) } expect matches 3", "E0582"},
             {"rewrite { f($a) } into { g($a) }", "E0583"},
             {"rewrite { f(67) } into { g() }\nrewrite { f(67) } into { h() }", "E0583"},
             {"rewrite { $a } into { g($a) }", "E0580"},
             {"rewrite { f($a) } into { g($a) } expect matches -1", "E0580"},
             {"rewrite { f($a) } into { }", "E0580"},
             {"rewrite { f($a) } into { g($a)", "E0580"},
             {"rewrite { bursa.$a() } into { g($a) }", "E0580"},
             {"rewrite { f($a: n) } into { g($a) }", "E0580"},
             {"rewrite { a$b() } into { g() }", "E0580"},
             {"rewrite { f($a) } into { g($a); h() }", "E0580"}}) {
        Preview nis(rule, {"func edirne() { return f(f(67)) }"});
        INFO(rule);
        INFO(nis.diagnostics.render_text(nis.sources));
        CHECK(nis.matches.empty());
        REQUIRE(nis.diagnostics.has_errors());
        CHECK(nis.diagnostics.all().front().code == code);
        CHECK(nis.diagnostics.all().front().span.file);
    }
    Preview bitola("rewrite { f($n) } into { g($n) }", {"func a() { return f(67) }", "func b( {"});
    CHECK(bitola.diagnostics.has_errors());
    CHECK(bitola.matches.empty());
}

TEST_CASE("rewrite search excludes non-expression names and respects resource limits",
          "[rewrite]") {
    Preview ohrid("rewrite { ankara } into { izmir } expect matches 1",
                  {"func ankara(_ b: Int) { return ankara(ankara: b) }"});
    INFO(ohrid.diagnostics.render_text(ohrid.sources));
    REQUIRE(ohrid.matches.size() == 1);
    CHECK(ohrid.sources.text(ohrid.matches[0].expression) == "ankara");
    std::string lines = "func sarajevo() {\n";
    for (unsigned i = 0; i < 2049; ++i) {
        lines += "simit(67)\n";
    }
    Preview belgrade("rewrite { simit($n) } into { burek($n) }", {lines + "}\n"});
    CHECK(belgrade.matches.empty());
    REQUIRE(belgrade.diagnostics.has_errors());
    CHECK(belgrade.diagnostics.all().front().code == "E0584");
}

TEST_CASE("rewrite tool previews the selected offline dependency without changing the project",
          "[rewrite][driver]") {
    using namespace yugo::project_test;
    REQUIRE_GIT();
    TempDirectory sofia;
    git_test::Repository tarih(sofia.path());
    tarih.release("1.0.0", 65);
    auto root = sofia.path() / "ankara";
    write(root / "yugo.toml",
          manifest("ankara", "[dependencies.tarih]\ngit = \"" + tarih.url +
                                 "\"\nversion = \"1\"\npatches = [\"edirne.diff\"]\n"));
    write(root / "src/main.yugo", "import tarih\nfunc main() -> Int { return tarih.year() }\n");
    write(root / "edirne.diff",
          "--- a/src/tarih.yugo\n+++ b/src/tarih.yugo\n@@ -1 +1 @@\n"
          "-public func year() -> Int { return 65 }\n+public func year() -> Int { return 67 }\n");
    write(root / "van.yugorewrite", "rewrite { 67 } into { 68 } expect matches 1");
    EnvironmentOverrides environment{{"YUGO_CACHE", (sofia.path() / "cache").string()}};
    REQUIRE(yugoc(root, {"vendor"}, 60, environment).ok());
    auto lock = read(root / "yugo.lock");
    auto upstream = root / "vendor/tarih@1.0.0/src/tarih.yugo";
    auto original = read(upstream);
    ProcessOptions options;
    options.directory = root;
    options.environment = {{"YUGO_CACHE", (sofia.path() / "unused").string()},
                           {"YUGO_GIT", "/missing/izmir"}};
    options.input = std::string_view{};
    auto preview = [&] {
        return run_process({YUGO_TEST_REWRITE, "--json", "--rules", "van.yugorewrite", "--package",
                            ".", "--dependency", "tarih"},
                           options);
    };
    auto result = preview();
    INFO(result.err);
    INFO(result.out);
    REQUIRE(result.ok());
    auto report = json::parse(result.out).value;
    REQUIRE(report);
    auto matches = report->find("matches");
    REQUIRE(matches);
    REQUIRE(matches->items().size() == 1);
    CHECK(matches->items().front().string_field("original") == "67");
    CHECK(matches->items().front().string_field("replacement") == "68");
    write(root / "van.yugorewrite", "rewrite { 65 } into { 68 } expect matches 1");
    auto failed = preview();
    CHECK(failed.exit_code == 1);
    CHECK(failed.out.empty());
    CHECK(failed.err.find("E0582") != std::string::npos);
    CHECK(json::parse(failed.err).value);
    CHECK(read(root / "yugo.lock") == lock);
    CHECK(read(upstream) == original);
    CHECK(yugoc(root, {"run", "--frozen", "--interpret"}, 60, environment).exit_code == 67);
}
