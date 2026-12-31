#include "yugo/rewrite.h"
#include "git_support.h"
#include "yugo/frontend.h"
#include "yugo/json.h"
#include "yugo/sha256.h"

using namespace yugo;
namespace {
struct Preview {
    Sources sources;
    Diagnostics diagnostics;
    std::vector<rewrite::Match> matches;
    std::vector<FileId> inputs;

    Preview(std::string rules, std::vector<std::string> files) {
        auto rule_file = sources.add("bursa.yugorewrite", std::move(rules));
        for (auto& text : files) {
            inputs.push_back(
                sources.add("tuna" + std::to_string(inputs.size()) + ".yugo", std::move(text)));
        }
        matches = rewrite::preview(sources, rule_file, inputs, diagnostics);
    }

    std::optional<std::string> generate(std::string_view module = {}) {
        return rewrite::generate_patch(sources, module, inputs, matches, diagnostics);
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
          "--- a/src/tarih.yugo\n+++ b/src/tarih.yugo\n@@ -1 +1,3 @@\n"
          "-public func year() -> Int { return 65 }\n+public func year() -> Int { return 67 }\n"
          "+func yil() -> Int { return year() }\n"
          "+public func ankara() -> Int { return yil() }\n");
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
    // Both the callee and its caller exist only in the derived tree.
    write(root / "van.yugorewrite",
          "rewrite { yil() } into { year() } where callee tarih.yil expect matches 1");
    auto typed = preview();
    INFO(typed.err);
    REQUIRE(typed.ok());
    CHECK(typed.out.find("year()") != std::string::npos);
    write(root / "van.yugorewrite",
          "rewrite { tarih.year() } into { tarih.yil() } where callee tarih.year expect matches 1");
    auto local = run_process(
        {YUGO_TEST_REWRITE, "--json", "--rules", "van.yugorewrite", "--package", "."}, options);
    INFO(local.err);
    REQUIRE(local.ok());
    CHECK(local.out.find("tarih.yil()") != std::string::npos);
    CHECK(read(root / "yugo.lock") == lock);
    CHECK(read(upstream) == original);
    CHECK(yugoc(root, {"run", "--frozen", "--interpret"}, 60, environment).exit_code == 67);
}

TEST_CASE("constraints check the receiver, argument and direct callee across files",
          "[rewrite][collect]") {
    const std::vector<std::string> edirne{
        R"(struct Van { func al(_ n: Int) -> Int { return n } }
struct Bursa { func al(_ n: Int) -> Int { return n } })",
        R"(func izmir(_ a: Van, _ b: Bursa, _ n: Int) -> Int {
    return a.al((n + 67)) + b.al(n)
})"};
    for (auto where : {"$sehir: Van", "callee Van.al", "callee Main.Van.al",
                       "$sehir: Main.Van, $sayi: Int, callee Van.al"}) {
        Preview ankara(
            std::string("rewrite { $sehir.al($sayi) } into { $sehir.ver($sayi) } where ") + where +
                " expect matches 1",
            edirne);
        INFO(where);
        INFO(ankara.diagnostics.render_text(ankara.sources));
        REQUIRE_FALSE(ankara.diagnostics.has_errors());
        REQUIRE(ankara.matches.size() == 1);
        CHECK(ankara.sources.text(ankara.matches[0].expression) == "a.al((n + 67))");
        CHECK(ankara.matches[0].replacement == "a.ver((n + 67))");
    }
    Preview konya("rewrite { $sehir.al($n) } into { $sehir.ver($n) } "
                  "where $sehir: Bursa, callee Van.al expect matches 0",
                  edirne);
    CHECK_FALSE(konya.diagnostics.has_errors());
    CHECK(konya.matches.empty());
    Preview sofia("rewrite { $sehir.al($n) } into { $sehir.ver($n) } where callee al", edirne);
    REQUIRE(sofia.diagnostics.has_errors());
    CHECK(sofia.diagnostics.all().front().code == "E0587");
    const auto& ambiguous = sofia.diagnostics.all().front();
    CHECK(sofia.sources.text(ambiguous.span) == "al");
    REQUIRE(ambiguous.labels.size() == 2);
    CHECK(ambiguous.labels[0].span.file == FileId{2});
    CHECK(ambiguous.labels[0].message != ambiguous.labels[1].message);
}

TEST_CASE("constraints filter inactive code and indirect calls before checking counts",
          "[rewrite][collect]") {
    Preview izmir(R"(rewrite { simit($a) } into { burek($a) } where callee simit expect matches 1
rewrite { 66 } into { 65 } expect matches 1)",
                  {R"(func simit(_ n: Int) -> Int { return n }
const if false {
    func ankara() -> Int { return simit(66) }
}
func van(_ simit: (Int) -> Int) -> Int { return simit(65) }
func konya() -> Int { return simit(67) })"});
    INFO(izmir.diagnostics.render_text(izmir.sources));
    REQUIRE_FALSE(izmir.diagnostics.has_errors());
    REQUIRE(izmir.matches.size() == 2);
    CHECK(izmir.matches[0].replacement == "65");
    CHECK(izmir.matches[1].replacement == "burek(67)");
}

TEST_CASE("type checks are opt-in and a failed analysis suppresses the entire preview",
          "[rewrite][collect][diagnostics]") {
    Sources sources;
    auto syntax = sources.add("saray.rules", "rewrite { simit($n) } into { burek($n) }");
    auto typed =
        sources.add("izmir.rules", "rewrite { 67 } into { 68 }\n"
                                   "rewrite { simit($n) } into { burek($n) } where $n: Int");
    auto input = sources.add("ankara.yugo", "func bursa() -> Int { return simit(67) }");
    Diagnostics diagnostics;
    unsigned calls = 0;
    auto configure = [&](CompileOptions&, std::vector<SourceInput>&) {
        ++calls;
        return true;
    };
    auto files = std::span(&input, 1);
    CHECK(rewrite::preview(sources, syntax, files, diagnostics, configure).size() == 1);
    CHECK(calls == 0);
    CHECK(rewrite::preview(sources, typed, files, diagnostics, configure).empty());
    CHECK(calls == 1);
    REQUIRE(diagnostics.has_errors());
    const auto& error = diagnostics.all().front();
    CHECK(error.code == "E0588");
    CHECK(error.span.file == input);
    REQUIRE_FALSE(error.labels.empty());
    CHECK(sources.text(error.labels.front().span) == "Int");
}

TEST_CASE("typed previews require the checked files to match the original snapshot",
          "[rewrite][collect][diagnostics]") {
    for (bool missing : {true, false}) {
        Sources sources;
        Diagnostics diagnostics;
        auto rule = sources.add("van.rules", "rewrite { al($a) } into { ver($a) } where $a: Int");
        auto input = sources.add("bursa.yugo", "func bursa() -> Int { return al(67) }");
        auto context = [&](CompileOptions&, std::vector<SourceInput>& files) {
            files.front().text = "func ankara() -> Int { return 67 }";
            if (missing) {
                files.front().name = "ankara.yugo";
            }
            return true;
        };
        CHECK(rewrite::preview(sources, rule, std::span(&input, 1), diagnostics, context).empty());
        REQUIRE(diagnostics.has_errors());
        CHECK(diagnostics.all().front().code == "E0588");
        CHECK(diagnostics.all().front().span.file == input);
    }
}

TEST_CASE("invalid constraints fail at the rule, even for empty searches",
          "[rewrite][collect][diagnostics]") {
    for (auto [condition, code] :
         std::vector<std::pair<std::string, std::string>>{{"$b: Int", "E0586"},
                                                          {"$a: Int, $a: Int", "E0586"},
                                                          {"$a Int", "E0586"},
                                                          {"$a:", "E0586"},
                                                          {"callee", "E0586"},
                                                          {"callee\nexpect matches 1", "E0586"},
                                                          {"$a: Int callee van", "E0586"},
                                                          {"callee Main.", "E0586"},
                                                          {"callee van, callee van", "E0586"},
                                                          {"$a: Van", "E0587"},
                                                          {"callee Ankara.izmir", "E0587"}}) {
        Preview ankara("rewrite { van($a) } into { izmir($a) } where " + condition,
                       {"func bursa() -> Int { return 67 }"});
        INFO(condition);
        INFO(ankara.diagnostics.render_text(ankara.sources));
        CHECK(ankara.matches.empty());
        REQUIRE(ankara.diagnostics.has_errors());
        CHECK(ankara.diagnostics.all().front().code == code);
        CHECK(ankara.diagnostics.all().front().span.file == FileId{1});
    }
    Preview belgrade("rewrite { $a + 67 } into { $a } where callee van",
                     {"func van() -> Int { return 67 }"});
    REQUIRE(belgrade.diagnostics.has_errors());
    CHECK(belgrade.diagnostics.all().front().code == "E0586");
}

TEST_CASE("package constraints use the declared module across import aliases and private modules",
          "[rewrite][driver][collect]") {
    using namespace yugo::project_test;
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("ankara", ""));
    write(root / "src/izmir/kent.freebsd.yugo", "func unsupported( {");
    write(root / "src/van/kent.yugo", "public func al(_ n: Int) -> Int { return n }\n");
    write(root / "src/bursa/kent.yugo", "public func al(_ n: Int) -> Int { return n }\n");
    write(root / "src/main.yugo", "import van as kale\nimport bursa as cami\n"
                                  "func main() -> Int { return kale.al(67) + cami.al(65) }\n");
    write(root / "src/edirne/kent.yugo",
          "import van as sehir\nfunc simit() -> Int { return sehir.al(68) }\n");
    write(root / "van.yugorewrite", "rewrite { $yer.al($n) } into { $yer.ver($n) } "
                                    "where callee van.al, $n: Int expect matches 2");
    ProcessOptions options;
    options.directory = root;
    options.input = std::string_view{};
    auto preview = [&] {
        return run_process(
            {YUGO_TEST_REWRITE, "--json", "--rules", "van.yugorewrite", "--package", "."}, options);
    };
    auto result = preview();
    INFO(result.err);
    INFO(result.out);
    REQUIRE(result.ok());
    CHECK(result.out.find("kale.ver(67)") != std::string::npos);
    CHECK(result.out.find("sehir.ver(68)") != std::string::npos);
    CHECK(result.out.find("cami.ver") == std::string::npos);
    CHECK_FALSE(std::filesystem::exists(root / "yugo.lock"));
    write(root / "van.yugorewrite",
          "rewrite { $yer.al($n) } into { $yer.ver($n) } where callee al");
    auto failed = preview();
    CHECK(failed.exit_code == 1);
    CHECK(failed.out.empty());
    CHECK(failed.err.find("E0587") != std::string::npos);
    CHECK(json::parse(failed.err).value);
}

TEST_CASE("generation groups edits per original declaration across a module", "[rewrite][patch]") {
    Preview ankara("rewrite { simit($n) } into { borek($n, 67) } expect matches 4",
                   {"public func van(_ a: Int) -> Int {\r\n    // Bursa\r\n"
                    "    return simit(a) /* izmir */ + simit((a + 1))\r\n}\r\n"
                    "func usak() -> Int { return simit(1) }\nstruct Konya {}\n",
                    "extension Konya { public func al() -> Int { return simit(2) } }\n"});
    auto file_count = ankara.sources.size();
    auto patch = ankara.generate("bursa.kent");
    INFO(ankara.diagnostics.render_text(ankara.sources));
    REQUIRE(patch);
    INFO(*patch);
    CHECK(patch->starts_with("module bursa.kent\n\nexpecting \"sha256:"));
    CHECK(patch->find("replace body func van(_ a: Int) -> Int {\r\n    // Bursa\r\n"
                      "    return borek(a, 67) /* izmir */ + borek((a + 1), 67)\r\n}") !=
          std::string::npos);
    CHECK(patch->find("replace body func usak() -> Int { return borek(1, 67) }") !=
          std::string::npos);
    CHECK(patch->find("replace body func Konya.al() -> Int { return borek(2, 67) }") !=
          std::string::npos);
    auto guard = patch->find("expecting");
    for (int i = 0; i < 3; ++i) {
        REQUIRE(guard != std::string::npos);
        guard = patch->find("expecting", guard + 1);
    }
    CHECK(guard == std::string::npos);
    CHECK(ankara.generate("bursa.kent") == patch);
    CHECK(ankara.sources.size() == file_count);
    CHECK(ankara.sources.text(ankara.matches.front().expression) == "simit(a)");
}

TEST_CASE("generation rejects unsupported targets without a partial patch", "[rewrite][patch]") {
    const std::string rule = "rewrite { 66 } into { 67 }";
    for (auto [source, code] : std::vector<std::pair<std::string, std::string>>{
             {"func van() -> Int { return 65 }", "E0589"},
             {"func van() -> Int { return 66 }\nlet bursa: Int = 66", "E0589"},
             {"const if true { func van() -> Int { return 66 } }", "E0570"},
             {"func van() -> Int { return 66 }\nfunc van(_ a: Int) -> Int { return a }",
              "E0570"}}) {
        Preview sofia(rule, {source});
        INFO(source);
        REQUIRE_FALSE(sofia.diagnostics.has_errors());
        CHECK_FALSE(sofia.generate());
        REQUIRE(sofia.diagnostics.has_errors());
        CHECK(sofia.diagnostics.all().front().code == code);
    }
    Preview nis("rewrite { 67 } into { 67 }", {"func van() -> Int { return 67 }"});
    CHECK_FALSE(nis.generate());
    REQUIRE(nis.diagnostics.has_errors());
    CHECK(nis.diagnostics.all().front().code == "E0589");

    Preview izmir(rule, {"func usak() -> Int { return 66 }"});
    REQUIRE(izmir.matches.size() == 1);
    izmir.matches.front().replacement = "simit(";
    CHECK_FALSE(izmir.generate());
    CHECK(izmir.diagnostics.has_errors());

    Preview konya(rule, {"func van() -> Int { return 66 }"});
    REQUIRE(konya.matches.size() == 1);
    konya.matches.push_back(konya.matches.front());
    CHECK_FALSE(konya.generate());
    REQUIRE(konya.diagnostics.has_errors());
    CHECK(konya.diagnostics.all().front().code == "E0589");
}

TEST_CASE("patch output selects one module and never overwrites files",
          "[rewrite][driver][patch]") {
    using namespace yugo::project_test;
    TempDirectory bursa;
    auto root = bursa.path() / "van";
    write(root / "yugo.toml", manifest("van", ""));
    write(root / "src/simit.yugo", "func cay() -> Int { return 66 }\n");
    write(root / "src/tuna/kent.yugo", "func izmir() -> Int { return 66 }\n");
    write(root / "van.rules", "rewrite { 66 } into { 67 }");
    ProcessOptions options;
    options.directory = bursa.path();
    options.input = std::string_view{};
    auto emit = [&](std::string path, std::string module = ".") {
        std::vector<std::string> args{YUGO_TEST_REWRITE, "--json", "--rules",  "van/van.rules",
                                      "--package",       "van",    "--output", path};
        if (!module.empty()) {
            args.insert(args.end(), {"--module", module});
        }
        return run_process(args, options);
    };
    auto mixed = emit("karisik.yugopatch", "");
    CHECK(mixed.exit_code == 1);
    CHECK(mixed.err.find("E0589") != std::string::npos);
    CHECK(mixed.out.empty());
    CHECK_FALSE(std::filesystem::exists(root / "karisik.yugopatch"));
    CHECK(emit("simit.yugopatch", "missing").err.find("E0585") != std::string::npos);
    REQUIRE(emit("simit.yugopatch").ok());
    CHECK(read(root / "simit.yugopatch").starts_with("expecting "));
    write(root / "simit.yugopatch", "bursa");
    CHECK_FALSE(emit("simit.yugopatch").ok());
    CHECK(read(root / "simit.yugopatch") == "bursa");
    std::filesystem::create_directory_symlink(bursa.path(), root / "konya");
    for (auto path :
         {"../edirne.yugopatch", "konya/edirne.yugopatch", "edirne.diff", ".git/edirne.yugopatch",
          "vendor/edirne.yugopatch", "build/edirne.yugopatch"}) {
        auto failed = emit(path);
        INFO(path);
        CHECK(failed.exit_code == 1);
        CHECK(failed.err.find("E0566") != std::string::npos);
        CHECK_FALSE(std::filesystem::exists(root / path));
    }
    write(root / "van.rules", "rewrite { 66 } into { 67 } expect matches 1");
    auto internal = emit("patches/tuna.yugopatch", "tuna");
    INFO(internal.err);
    REQUIRE(internal.ok());
    CHECK(read(root / "patches/tuna.yugopatch").starts_with("module tuna\n\nexpecting "));
    CHECK(read(root / "src/tuna/kent.yugo") == "func izmir() -> Int { return 66 }\n");
    CHECK_FALSE(std::filesystem::exists(root / "yugo.lock"));
    auto report = json::parse(internal.out).value;
    REQUIRE(report);
    auto digest = report->string_field("previewDigest");
    REQUIRE(digest);
    write(root / "src/tuna/kent.yugo", "// changed\nfunc izmir() -> Int { return 66 }\n");
    auto stale =
        run_process({YUGO_TEST_REWRITE, "--rules", "van/van.rules", "--package", "van", "--module",
                     "tuna", "--output", "van.yugopatch", "--expect-preview", std::string(*digest)},
                    options);
    CHECK(stale.exit_code == 1);
    CHECK(stale.err.find("E0590") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(root / "van.yugopatch"));
}

TEST_CASE("reviewed typed rewrites generate guarded patches after earlier Git edits",
          "[rewrite][driver][patch]") {
    using namespace yugo::project_test;
    REQUIRE_GIT();
    TempDirectory van;
    git_test::Repository tarih(van.path());
    tarih.release("1.0.0", 65);
    auto root = van.path() / "ankara";
    auto manifest_text = [&](std::string patches) {
        return manifest("ankara", "[dependencies.tarih]\ngit = \"" + tarih.url +
                                      "\"\nversion = \"1\"\npatches = [" + patches + "]\n");
    };
    auto original = manifest_text("\"edirne.patch\"");
    write(root / "yugo.toml", original);
    write(root / "src/main.yugo", "import tarih\nfunc main() -> Int { return tarih.year() }\n");
    auto diff = [&](int value) {
        write(root / "edirne.patch", "--- a/src/tarih.yugo\n+++ b/src/tarih.yugo\n@@ -1 +1,2 @@\n"
                                     "-public func year() -> Int { return 65 }\n"
                                     "+func bursa(_ n: Int) -> Int { return n }\n"
                                     "+public func year() -> Int { return bursa(" +
                                         std::to_string(value) + ") }\n");
    };
    diff(66);
    EnvironmentOverrides environment{{"YUGO_CACHE", (van.path() / "cache").string()}};
    REQUIRE(yugoc(root, {"fetch"}, 60, environment).ok());
    auto lock = read(root / "yugo.lock");
    auto output = root / "patches/izmir.yugopatch";
    auto rules = "rewrite { bursa($n) } into { bursa($n + 1) } "
                 "where $n: Int, callee tarih.bursa expect matches 1\n";
    write(root / "van.rules", rules);
    ProcessOptions options;
    options.directory = root;
    options.environment = environment;
    options.input = std::string_view{};
    std::vector<std::string> args{YUGO_TEST_REWRITE, "--json", "--rules",      "van.rules",
                                  "--package",       ".",      "--dependency", "tarih"};
    auto preview = run_process(args, options);
    INFO(preview.err);
    REQUIRE(preview.ok());
    auto report = json::parse(preview.out).value;
    REQUIRE(report);
    auto digest = report->string_field("previewDigest");
    REQUIRE(digest);
    args.insert(args.end(),
                {"--output", "patches/izmir.yugopatch", "--expect-preview", std::string(*digest)});
    write(root / "van.rules", std::string(rules) + "// changed\n");
    auto stale = run_process(args, options);
    CHECK(stale.exit_code == 1);
    CHECK(stale.err.find("E0590") != std::string::npos);
    CHECK(stale.out.empty());
    CHECK_FALSE(std::filesystem::exists(output));
    write(root / "van.rules", rules);
    auto generated = run_process(args, options);
    INFO(generated.err);
    REQUIRE(generated.ok());
    CHECK(generated.out.find("patches/izmir.yugopatch") != std::string::npos);
    CHECK(read(root / "yugo.toml") == original);
    CHECK(read(root / "yugo.lock") == lock);
    auto patch = read(output);
    REQUIRE(patch.find("replace body func year() -> Int { return bursa(66 + 1) }") !=
            std::string::npos);
    REQUIRE(yugoc(root,
                  {"patch", "init", "tarih", "--function", "year", "--output",
                   "patches/sofia.yugopatch"},
                  60, environment)
                .ok());
    auto initial = read(root / "patches/sofia.yugopatch");
    REQUIRE(initial.find("bursa(66)") != std::string::npos);
    initial.replace(initial.find("bursa(66)"), 9, "bursa(66 + 1)");
    CHECK(initial == patch);
    write(root / "yugo.toml", manifest_text("\"edirne.patch\", \"patches/izmir.yugopatch\""));
    REQUIRE(yugoc(root, {"patch", "check"}, 60, environment).ok());
    REQUIRE(yugoc(root, {"run", "--interpret"}, 60, environment).exit_code == 67);
    auto applied = read(root / "yugo.lock");
    diff(68);
    auto failed = yugoc(root, {"check"}, 60, environment);
    CHECK_FALSE(failed.ok());
    CHECK(failed.err.find("E0571") != std::string::npos);
    CHECK(read(output) == patch);
    CHECK(read(root / "yugo.lock") == applied);
}

namespace {
struct BalkanProject {
    TempDirectory directory;
    std::filesystem::path root = directory.path() / "edirne";
    std::filesystem::path izmir = root / "src/izmir.yugo";
    std::filesystem::path van = root / "src/tuna/van.yugo";
    std::filesystem::path rules = root / "bursa.yugorewrite";
    std::string original = "func main() -> Int { /* 🧿 */ return 66 + 66 - 67 }\r\n";
    std::string other = "public func ankara() -> Int { return 66 }\n";

    BalkanProject() {
        using namespace project_test;
        write(root / "yugo.toml", manifest("edirne"));
        write(izmir, original);
        write(van, other);
        write(rules, "rewrite { 66 } into { 67 }");
    }

    ProcessResult run(std::vector<std::string> flags) const {
        ProcessOptions options;
        options.directory = root;
        options.input = std::string_view{};
        flags.insert(flags.begin(),
                     {YUGO_TEST_REWRITE, "--json", "--rules", rules.string(), "--package", "."});
        options.timeout_milliseconds = 30000;
        return run_process(flags, options);
    }

    std::string digest() const {
        auto result = run({});
        INFO(result.err);
        REQUIRE(result.ok());
        auto report = json::parse(result.out).value;
        REQUIRE(report);
        REQUIRE(report->string_field("previewDigest"));
        return std::string(*report->string_field("previewDigest"));
    }
};
} // namespace

TEST_CASE("rewrite filters use declared roots throughout recursive packages",
          "[rewrite][workspace][recursive-layout]") {
    using namespace project_test;
    BalkanProject edirne;
    write(edirne.root / "yugo.toml", manifest("edirne", "[sources]\nlayout = \"recursive\"\n"
                                                        "modules = [\"tuna\"]\n"));
    write(edirne.root / "src/han/oda/izmir.yugo", edirne.other);
    write(edirne.root / "src/tuna/delta/nehir.yugo", edirne.other);
    auto preview = edirne.run({"--workspace-edit", "--module", "tuna"});
    INFO(preview.err);
    REQUIRE(preview.ok());
    auto value = json::parse(preview.out).value;
    REQUIRE(value);
    REQUIRE(value->find("documents"));
    CHECK(value->find("documents")->items().size() == 2);
    CHECK(preview.out.find("nehir.yugo") != std::string::npos);
    CHECK(preview.out.find("izmir.yugo") == std::string::npos);
    auto digest = edirne.digest();
    write(edirne.root / "src/han/yeni/oda.yugo", edirne.other);
    auto stale = edirne.run({"--apply", "--expect-preview", digest});
    CHECK(stale.err.find("E0590") != std::string::npos);
    CHECK(read(edirne.izmir) == edirne.original);
}

TEST_CASE("workspace edits and reviewed application span modules and preserve other bytes",
          "[rewrite][workspace]") {
    using namespace project_test;
    BalkanProject edirne;
    write(edirne.root / "src/van.test.yugo", edirne.other);
    write(edirne.root / "tests/sofia.yugo", edirne.other);
    write(edirne.root / "vendor/simit/src/simit.yugo", edirne.other);
    auto digest = edirne.digest();
    auto preview = edirne.run({"--workspace-edit", "--expect-preview", digest});
    INFO(preview.err);
    REQUIRE(preview.ok());
    auto value = json::parse(preview.out).value;
    REQUIRE(value);
    CHECK(value->string_field("positionEncoding") == "utf-16");
    CHECK(value->string_field("previewDigest") == digest);
    REQUIRE(value->find("documents"));
    const auto& docs = value->find("documents")->items();
    REQUIRE(docs.size() == 2);
    CHECK(docs[0].string_field("file") == std::filesystem::canonical(edirne.izmir).string());
    CHECK(docs[0].string_field("sha256") == sha256_hex(edirne.original));
    REQUIRE(docs[0].find("edits"));
    const auto& edits = docs[0].find("edits")->items();
    REQUIRE(edits.size() == 2);
    CHECK(edits.front().string_field("original") == "66");
    CHECK(edits.front().string_field("newText") == "67");
    REQUIRE(edits.front().find("range"));
    auto start = edits.front().find("range")->find("start");
    REQUIRE(start);
    CHECK(start->integer_field("line") == 0);
    CHECK(start->integer_field("character") == int64_t(edirne.original.find("66") - 2));
    CHECK(read(edirne.izmir) == edirne.original);
    CHECK(read(edirne.van) == edirne.other);
    auto applied = edirne.run({"--apply", "--expect-preview", digest});
    INFO(applied.err);
    REQUIRE(applied.ok());
    CHECK(applied.out.find("\"applied\":true") != std::string::npos);
    CHECK(read(edirne.izmir) == "func main() -> Int { /* 🧿 */ return 67 + 67 - 67 }\r\n");
    CHECK(read(edirne.van) == "public func ankara() -> Int { return 67 }\n");
    for (auto name : {"src/van.test.yugo", "tests/sofia.yugo", "vendor/simit/src/simit.yugo"}) {
        CHECK(read(edirne.root / name) == edirne.other);
    }
    CHECK_FALSE(std::filesystem::exists(edirne.root / "yugo.lock"));
    CHECK(edirne.run({"--apply", "--expect-preview", digest}).err.find("E0590") !=
          std::string::npos);
    CHECK(edirne.run({"--apply", "--expect-preview", edirne.digest()}).err.find("E0592") !=
          std::string::npos);
}

TEST_CASE("local edits reject stale, incomplete or unsafe reviews before any writes",
          "[rewrite][workspace]") {
    using namespace project_test;
    namespace fs = std::filesystem;
    BalkanProject sofia;
    auto digest = sofia.digest();
    auto apply = [&] { return sofia.run({"--apply", "--expect-preview", digest}); };
    for (auto args : std::vector<std::vector<std::string>>{
             {"--apply"},
             {"--apply", "--expect-preview", digest, "--dependency", "tarih"},
             {"--workspace-edit", "--dependency", "tarih"},
             {"--workspace-edit", "--apply", "--expect-preview", digest},
             {"--workspace-edit", "--output", "tuna.yugopatch"}}) {
        auto failed = sofia.run(args);
        REQUIRE(failed.exit_code == 1);
        CHECK(failed.err.find("E0001") != std::string::npos);
    }
    SECTION("added unmatched file") {
        write(sofia.root / "src/bursa.yugo", "// cay\n");
        CHECK(apply().err.find("E0590") != std::string::npos);
        CHECK(sofia.run({"--workspace-edit", "--expect-preview", digest}).err.find("E0590") !=
              std::string::npos);
    }
    SECTION("changed rule") {
        write(sofia.rules, read(sofia.rules) + "\n");
        CHECK(apply().err.find("E0590") != std::string::npos);
    }
    SECTION("second file read-only") {
        fs::permissions(sofia.van, fs::perms::owner_read);
        CHECK(apply().err.find("E0593") != std::string::npos);
    }
    SECTION("failure publishing the second file rolls back the first") {
        auto module = sofia.van.parent_path();
        auto mode = fs::status(module).permissions();
        fs::permissions(module, fs::perms::owner_read | fs::perms::owner_exec);
        std::error_code ec;
        bool writable = fs::create_directory(module / "probe", ec);
        auto result = writable ? ProcessResult{} : apply();
        fs::permissions(module, mode);
        if (writable) {
            SKIP("this account can write to read-only directories");
        }
        CHECK(result.exit_code == 1);
        CHECK(result.err.find("E0593") != std::string::npos);
        CHECK(result.err.find("cannot replace") != std::string::npos);
    }
    SECTION("symlinked module") {
        auto other = sofia.directory.path() / "usak";
        fs::rename(sofia.van.parent_path(), other);
        fs::create_directory_symlink(other, sofia.van.parent_path());
        CHECK(apply().err.find("E0591") != std::string::npos);
        CHECK(sofia.run({"--workspace-edit"}).err.find("E0591") != std::string::npos);
    }
    SECTION("hardlinked file") {
        fs::create_hard_link(sofia.van, sofia.root / "van.yugo");
        CHECK(apply().err.find("E0591") != std::string::npos);
    }
    SECTION("imported project") {
        write(sofia.directory.path() / "yugo-vendor.toml", "");
        CHECK(apply().err.find("E0591") != std::string::npos);
    }
    SECTION("no-op") {
        write(sofia.rules, "rewrite { 66 } into { 66 }");
        digest = sofia.digest();
        CHECK(apply().err.find("E0592") != std::string::npos);
    }
    CHECK(read(sofia.izmir) == sofia.original);
    CHECK(read(sofia.van) == sofia.other);
    for (const auto& entry : fs::directory_iterator(sofia.root)) {
        CHECK_FALSE(entry.path().filename().string().starts_with(".yugo-rewrite-"));
    }
}

TEST_CASE("typed project edits recheck the result including unreferenced modules",
          "[rewrite][workspace]") {
    using namespace project_test;
    BalkanProject tuna;
    std::string old_van = "func simit(_ n: Int) -> Int { return n }\n"
                          "public func ankara() -> Int { return simit(66) }\n";
    write(tuna.van, old_van);
    auto rule = [&](std::string into) {
        write(tuna.rules, "rewrite { simit($n) } into { " + into +
                              " } where $n: Int, callee tuna.simit expect matches 1\n");
    };
    rule("burek($n)");
    auto digest = tuna.digest();
    for (auto flag : {"--apply", "--workspace-edit"}) {
        auto failed = tuna.run({flag, "--expect-preview", digest});
        INFO(failed.err);
        REQUIRE(failed.exit_code == 1);
        CHECK(failed.err.find("E0588") != std::string::npos);
        CHECK(failed.err.find("burek") != std::string::npos);
        CHECK(failed.err.find("proposed rewrite") != std::string::npos);
        CHECK(failed.out.empty());
        CHECK(read(tuna.van) == old_van);
    }
    rule("$n + 1");
    auto preview = tuna.run({"--workspace-edit", "--module", "tuna"});
    INFO(preview.err);
    REQUIRE(preview.ok());
    auto report = json::parse(preview.out).value;
    REQUIRE(report);
    REQUIRE(report->string_field("previewDigest"));
    auto applied = tuna.run({"--apply", "--module", "tuna", "--expect-preview",
                             std::string(*report->string_field("previewDigest"))});
    INFO(applied.err);
    REQUIRE(applied.ok());
    CHECK(read(tuna.van).find("66 + 1") != std::string::npos);
    CHECK(read(tuna.izmir) == tuna.original);
}

#if defined(YUGO_TEST_NVIM) || defined(YUGO_TEST_NODE)
TEST_CASE("editor commands review, cancel and apply without saving", "[rewrite][editors]") {
    using namespace project_test;
    BalkanProject sofia;
    ProcessOptions options;
    options.directory = sofia.root;
    options.input = std::string_view{};
    std::vector<std::string> args;
#ifdef YUGO_TEST_NVIM
    SECTION("headless Neovim") {
        for (auto key : {"XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_STATE_HOME", "XDG_CACHE_HOME"}) {
            options.environment.emplace_back(key, (sofia.directory.path() / key).string());
        }
        args = {YUGO_TEST_NVIM,
                "--headless",
                "--clean",
                "-u",
                YUGO_TEST_EDITORS "/nvim/tests/minimal_init.lua",
                "-l",
                YUGO_TEST_EDITORS "/nvim/tests/rewrite.lua",
                YUGO_TEST_REWRITE};
    }
#endif
#ifdef YUGO_TEST_NODE
    SECTION("VS Code API harness") {
        args = {YUGO_TEST_NODE, YUGO_TEST_EDITORS "/vscode/tests/rewrite.js", YUGO_TEST_REWRITE};
    }
#endif
    auto result = run_process(args, options);
    INFO(result.out + result.err + result.error);
    if (result.out.find("YUGO-EDITOR-SKIP") != std::string::npos) {
        SKIP("editor runtime is too old");
    }
    REQUIRE(result.ok());
    CHECK(result.out.find("YUGO-EDITOR-OK") != std::string::npos);
    CHECK(read(sofia.izmir) == sofia.original);
    CHECK(read(sofia.van) == sofia.other);
}
#endif

TEST_CASE("reviewed rewrites can author structural patches against a path dependency",
          "[rewrite][patch][path-patches]") {
    using namespace yugo::project_test;
    TempDirectory edirne;
    auto app = edirne.path() / "izmir";
    auto van = edirne.path() / "van";
    std::string original = "public func year() -> Int { return 66 }\n";
    auto source = van / "src/van.yugo";
    SECTION("default layout") {
        write(van / "yugo.toml", manifest("van"));
    }
    SECTION("recursive layout") {
        source = van / "src/gol/ada/van.yugo";
        write(van / "yugo.toml", manifest("van", "[sources]\nlayout = \"recursive\"\n"));
    }
    write(source, original);
    auto input = manifest("izmir", "[dependencies.van]\npath = \"../van\"\n");
    write(app / "yugo.toml", input);
    write(app / "src/main.yugo", "import van\nfunc main() -> Int { return van.year() }\n");
    write(app / "bursa.rules", "rewrite { 66 } into { 67 } expect matches 1");
    REQUIRE(yugoc(app, {"fetch", "--offline"}).ok());
    auto lock = read(app / "yugo.lock");
    ProcessOptions options;
    options.directory = app;
    options.input = std::string_view{};
    options.timeout_milliseconds = 30000;
    auto report = run_process({YUGO_TEST_REWRITE, "--package", ".", "--dependency", "van",
                               "--rules", "bursa.rules", "--output", "sofia.yugopatch"},
                              options);
    INFO(report.err);
    REQUIRE(report.ok());
    CHECK(read(app / "sofia.yugopatch").starts_with("expecting \"sha256:"));
    CHECK(read(app / "yugo.lock") == lock);
    write(app / "yugo.toml", input + "patches = [\"sofia.yugopatch\"]\n");
    CHECK(yugoc(app, {"run", "--interpret", "--offline"}).exit_code == 67);
    CHECK(read(source) == original);
    write(source, "public func year() -> Int { return 68 }\n");
    CHECK(yugoc(app, {"check", "--offline"}).err.find("E0571") != std::string::npos);
}
