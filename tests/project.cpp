#include "yugo/project.h"
#include <catch2/catch_test_macros.hpp>
#include <fstream>

using namespace yugo;
using namespace yugo::project;

namespace {
Version version(std::string_view text) {
    auto parsed = Version::parse(text);
    REQUIRE(parsed);
    return *parsed;
}
struct Checked {
    Sources sources;
    Diagnostics diagnostics{100};
    std::optional<Manifest> manifest;
    std::string text_of(SourceSpan span) const {
        return std::string(sources.text(span));
    }
};
std::unique_ptr<Checked> check(std::string text, ManifestRole role = ManifestRole::Root) {
    auto checked = std::make_unique<Checked>();
    auto file = checked->sources.add("/projects/ohrid/yugo.toml", std::move(text));
    checked->manifest = parse_manifest(checked->sources, file, "/projects/ohrid/yugo.toml", role,
                                       checked->diagnostics);
    checked->diagnostics.publish_warnings();
    return checked;
}
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes codes(const Checked& checked) {
    Codes result;
    for (const auto& diagnostic : checked.diagnostics.all()) {
        result.emplace_back(diagnostic.code, checked.text_of(diagnostic.span));
    }
    return result;
}
const std::string package = "[package]\nname = \"ohrid\"\nversion = \"0.1.0\"\n";
void write(const std::filesystem::path& path, std::string_view text) {
    std::filesystem::create_directories(path.parent_path());
    std::ofstream(path) << text;
}
}

TEST_CASE("semantic versions parse strictly and order by precedence", "[project]") {
    auto kotor = version("1.4.2-rc.1+build.67");
    CHECK(kotor.major == 1);
    CHECK(kotor.minor == 4);
    CHECK(kotor.patch == 2);
    CHECK(kotor.prerelease == std::vector<std::string>{"rc", "1"});
    CHECK(kotor.build == "build.67");
    CHECK(kotor.text() == "1.4.2-rc.1+build.67");
    for (auto bad : {"1", "1.4", "01.4.2", "1.04.2", "1.4.2-", "1.4.2-01", "1.4.2+", "1.4.2-rc..1",
                     "v1.4.2", "1.4.2 ", "1.4.2-ç", "", "18446744073709551616.0.0"}) {
        INFO(bad);
        CHECK_FALSE(Version::parse(bad));
    }
    std::vector<std::string> ordered{"1.0.0-alpha", "1.0.0-alpha.1", "1.0.0-alpha.beta",
                                     "1.0.0-beta",  "1.0.0-beta.2",  "1.0.0-beta.11",
                                     "1.0.0-rc.1",  "1.0.0",         "1.0.1",
                                     "1.1.0",       "2.0.0",         "10.0.0"};
    for (size_t i = 0; i + 1 < ordered.size(); ++i) {
        INFO(ordered[i] << " < " << ordered[i + 1]);
        CHECK(version(ordered[i]) < version(ordered[i + 1]));
    }
    CHECK(version("1.0.0+a") == version("1.0.0+b"));
    CHECK(Line::of(version("1.4.2")).text() == "1");
    CHECK(Line::of(version("0.3.7")).text() == "0.3");
    CHECK(Line::of(version("0.3.7")).key() == "0-3");
    CHECK(Line::of(version("0.3.7")) != Line::of(version("0.4.0")));
    CHECK(Line::of(version("2.0.0")) == Line::of(version("2.67.1")));
}

TEST_CASE("requirements are minimums on one line", "[project]") {
    std::string error;
    auto minimum = Requirement::parse("1.4", error);
    REQUIRE(minimum);
    CHECK(minimum->text() == "1.4");
    CHECK(minimum->accepts(version("1.4.0")));
    CHECK(minimum->accepts(version("1.67.3")));
    CHECK_FALSE(minimum->accepts(version("1.3.9")));
    CHECK_FALSE(minimum->accepts(version("2.0.0")));
    CHECK_FALSE(minimum->accepts(version("1.5.0-rc.1")));
    auto young = Requirement::parse("0.3", error);
    REQUIRE(young);
    CHECK(young->line().text() == "0.3");
    CHECK(young->accepts(version("0.3.9")));
    CHECK_FALSE(young->accepts(version("0.4.0")));
    auto preview = Requirement::parse("2.0.0-rc.1", error);
    REQUIRE(preview);
    CHECK(preview->accepts(version("2.0.0-rc.2")));
    CHECK(preview->accepts(version("2.0.0")));
    CHECK(Requirement::parse("1", error)->text() == "1");

    CHECK_FALSE(Requirement::parse("0", error));
    CHECK(error.find("needs its minor version") != std::string::npos);
    std::string suggestion;
    bool same = false;
    CHECK_FALSE(Requirement::parse("^1.4", error, &suggestion, &same));
    CHECK(suggestion == "1.4");
    CHECK(same);
    CHECK_FALSE(Requirement::parse(">= 1.4.2", error, &suggestion, &same));
    CHECK(suggestion == "1.4.2");
    CHECK(same);
    CHECK_FALSE(Requirement::parse("~1.4", error, &suggestion, &same));
    CHECK(suggestion == "1.4");
    CHECK_FALSE(same);
    CHECK_FALSE(Requirement::parse("1.4.*", error, &suggestion, &same));
    CHECK(suggestion == "1.4");
    for (auto bad : {"", "1.4.2.0", "1.x", "1.4-rc.1", "1.4.2+build", "latest"}) {
        INFO(bad);
        CHECK_FALSE(Requirement::parse(bad, error));
    }
}

TEST_CASE("a complete manifest is read into the project model", "[project]") {
    auto checked = check(R"(# The Ohrid package
[package]
name = "ohrid"
version = "1.4.2"
kind = "library"
yugo = "0.1"
description = "Lake tools"
license = "MIT"
source = "https://git.example/ana/ohrid"

[dependencies]
tarih = { git = "https://git.example/ana/tarih", version = "1.4" }
pinned = { git = "git@host.example:mehmet/pinned.git", rev = "3f2a67c" }
lokal = { path = "../lokal" }
baklava = { url = "https://cdn.example/baklava-0.3.1.tar.gz", sha256 = "ABCDEF0123456789abcdef0123456789abcdef0123456789abcdef0123456789" }

[dev-dependencies.bench]
path = "../bench"

[constraints]
"https://git.example/x/y" = "1.7"

[build]
profile = "release"
target = "arm64-linux"
link-libc = true
borrow-check = false
default-safety = "unsafe"
warnings-as-errors = true
disabled-warnings = ["unused-variable", "never-mutated"]
enabled-warnings = ["copy-at-last-use"]
link-objects = ["native/simit.o"]
linker-script = "kernel.ld"
strict-align = true

[run]
runner = ["qemu-system-aarch64", "-kernel", "{image}"]

[profile.release]
optimization = 3
debug-info = "lines"
overflow-checks = true

[test]
mode = "interpret"
timeout = 67
steps = 1000000
jobs = 4
leaks = "fail"
entitlements = "native/hvf.entitlements"

[replace]
"https://git.example/ana/tarih" = { path = "../tarih-fork" }
)");
    INFO(checked->diagnostics.render_text(checked->sources));
    REQUIRE(checked->manifest);
    const auto& m = *checked->manifest;
    CHECK(m.name == "ohrid");
    CHECK(checked->text_of(m.name_span) == "\"ohrid\"");
    CHECK(m.version.text() == "1.4.2");
    CHECK(m.kind == PackageKind::Library);
    CHECK(m.yugo->text() == "0.1");
    CHECK(m.description == "Lake tools");
    CHECK(m.root == "/projects/ohrid");
    REQUIRE(m.dependencies.size() == 5);
    CHECK(m.dependencies[0].alias == "tarih");
    CHECK(m.dependencies[0].kind == SourceKind::Git);
    CHECK(m.dependencies[0].version->text() == "1.4");
    CHECK(checked->text_of(m.dependencies[0].version_span) == "\"1.4\"");
    CHECK(m.dependencies[1].rev == "3f2a67c");
    CHECK(m.dependencies[2].kind == SourceKind::Path);
    CHECK(m.dependencies[2].path == "../lokal");
    CHECK(m.dependencies[3].kind == SourceKind::Archive);
    CHECK(m.dependencies[3].sha256 ==
          "abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789");
    CHECK(m.dependencies[4].alias == "bench");
    CHECK(m.dependencies[4].dev);
    REQUIRE(m.constraints.size() == 1);
    CHECK(m.constraints[0].minimum.text() == "1.7");
    CHECK(m.build.profile == "release");
    CHECK(m.build.target == "arm64-linux");
    CHECK(m.build.borrow_check == false);
    CHECK(m.build.disabled_warnings == std::vector<std::string>{"W0002", "W0005"});
    CHECK(m.build.enabled_warnings == std::vector<std::string>{"W0007"});
    CHECK(m.build.link_objects == std::vector<std::string>{"native/simit.o"});
    CHECK(m.build.linker_script == "kernel.ld");
    CHECK(m.build.strict_align == true);
    CHECK(m.run.runner == std::vector<std::string>{"qemu-system-aarch64", "-kernel", "{image}"});
    CHECK(m.release.optimization == 3u);
    CHECK(m.release.debug_info == "lines");
    CHECK_FALSE(m.debug.optimization);
    CHECK(m.test.mode == "interpret");
    CHECK(m.test.timeout == 67u);
    CHECK(m.test.steps == 1000000u);
    CHECK(m.test.entitlements == "native/hvf.entitlements");
    REQUIRE(m.replacements.size() == 1);
    CHECK(m.replacements[0].path == "../tarih-fork");
}

TEST_CASE("manifest mistakes are reported at the key or value", "[project][diagnostics]") {
    auto unknown = check(package + "lisence = \"MIT\"\n[biuld]\n");
    CHECK(codes(*unknown) == Codes{{"E0510", "biuld"}, {"E0510", "lisence"}});
    const auto& typo = unknown->diagnostics.all()[1];
    CHECK(typo.notes == std::vector<std::string>{"did you mean 'license'?"});
    REQUIRE(typo.fixes.size() == 1);
    CHECK(typo.fixes[0].replacement == "license");
    CHECK(typo.fixes[0].machine_applicable);
    CHECK(unknown->diagnostics.all()[0].fixes[0].replacement == "build");
    auto duplicate = check(package + "nme = \"x\"\n");
    CHECK(duplicate->diagnostics.all()[0].fixes.empty());

    CHECK(codes(*check("[package]\nname = 67\nversion = \"0.1.0\"\n")) == Codes{{"E0511", "67"}});
    CHECK(codes(*check("[package]\nname = \"ohrid\"\n")) == Codes{{"E0512", "[package]"}});
    CHECK(codes(*check("name = \"ohrid\"\n")) == Codes{{"E0510", "name"}, {"E0512", ""}});
    CHECK(codes(*check("[package]\nname = \"sarajevo-json\"\nversion = \"0.1.0\"\n")) ==
          Codes{{"E0516", "\"sarajevo-json\""}});
    CHECK(codes(*check("[package]\nname = \"core\"\nversion = \"0.1.0\"\n")) ==
          Codes{{"E0516", "\"core\""}});
    CHECK(codes(*check("[package]\nname = \"ohrid\"\nversion = \"1.4\"\n")) ==
          Codes{{"E0515", "\"1.4\""}});
    CHECK(codes(*check(package + "kind = \"lib\"\n")) == Codes{{"E0511", "\"lib\""}});
    auto newer = check(package + "yugo = \"67.0\"\n");
    CHECK(codes(*newer) == Codes{{"E0518", "\"67.0\""}});
    CHECK(newer->diagnostics.all()[0].message ==
          "this package needs yugoc 67.0 or later; this is 0.1.0");

    auto operators = check(package + "[dependencies]\ntarih = { git = \"https://x.example/tarih\", "
                                     "version = \"^1.4\" }\n");
    REQUIRE(codes(*operators) == Codes{{"E0515", "\"^1.4\""}});
    const auto& requirement = operators->diagnostics.all()[0];
    REQUIRE(requirement.fixes.size() == 1);
    CHECK(requirement.fixes[0].replacement == "\"1.4\"");
    CHECK(requirement.fixes[0].machine_applicable);
    auto tilde = check(package + "[dependencies]\ntarih = { git = \"https://x.example/tarih\", "
                                 "version = \"~1.4\" }\n");
    CHECK_FALSE(tilde->diagnostics.all()[0].fixes[0].machine_applicable);
}

TEST_CASE("dependency entries need exactly one valid source", "[project][diagnostics]") {
    auto dependency = [](std::string entry) {
        return codes(*check(package + "[dependencies]\n" + entry + "\n"));
    };
    CHECK(dependency("tarih = \"1.4\"") == Codes{{"E0513", "\"1.4\""}});
    CHECK(dependency("tarih = {}") == Codes{{"E0513", "{}"}});
    CHECK(dependency("tarih = { git = \"https://x.example/t\", path = \"../t\", version = \"1\" }")
              .front()
              .first == "E0513");
    CHECK(dependency("tarih = { git = \"https://x.example/t\" }").front().first == "E0513");
    CHECK(
        dependency("tarih = { git = \"https://x.example/t\", version = \"1\", rev = \"abcdef0\" }")
            .front()
            .first == "E0513");
    CHECK(dependency("tarih = { path = \"../t\", version = \"1\" }") ==
          Codes{{"E0513", "version"}});
    CHECK(dependency("tarih = { url = \"https://x.example/t.tar.gz\" }").front().first == "E0513");
    CHECK(dependency("tarih = { url = \"https://x.example/t.tar.gz\", sha256 = \"abc\" }") ==
          Codes{{"E0514", "\"abc\""}});
    CHECK(dependency("tarih = { url = \"http://x.example/t.tar.gz\", sha256 = \"" +
                     std::string(64, 'a') + "\" }") ==
          Codes{{"E0514", "\"http://x.example/t.tar.gz\""}});
    CHECK(dependency("tarih = { git = \"https://x.example/t\", rev = \"xyz\" }") ==
          Codes{{"E0514", "\"xyz\""}});
    CHECK(dependency("tarih = { path = \"\" }") == Codes{{"E0514", "\"\""}});
    CHECK(dependency("tarih = { path = \"../t\", branch = \"main\" }") ==
          Codes{{"E0510", "branch"}});
    CHECK(dependency("ohrid = { path = \"../t\" }") == Codes{{"E0516", "ohrid"}});
    CHECK(dependency("tests = { path = \"../t\" }") == Codes{{"E0516", "tests"}});
    CHECK(dependency("\"tarih-x\" = { path = \"../t\" }") == Codes{{"E0516", "\"tarih-x\""}});
    auto both = check(package + "[dependencies]\ntarih = { path = \"../t\" }\n"
                                "[dev-dependencies]\ntarih = { path = \"../u\" }\n");
    CHECK(codes(*both) == Codes{{"E0516", "tarih"}});
    REQUIRE(both->diagnostics.all()[0].labels.size() == 1);

    auto url = [&](std::string source) {
        auto result = dependency("tarih = { git = \"" + source + "\", version = \"1\" }");
        return result.empty() ? std::string() : result.front().first;
    };
    CHECK(url("https://git.example/ana/tarih").empty());
    CHECK(url("ssh://git@git.example/ana/tarih.git").empty());
    CHECK(url("ssh://git.example:2222/ana/tarih.git").empty());
    CHECK(url("git@git.example:ana/tarih.git").empty());
    CHECK(url("file:///srv/git/tarih").empty());
    CHECK(url("https://token@git.example/ana/tarih") == "E0514");
    CHECK(url("https://user:secret@git.example/ana/tarih") == "E0514");
    CHECK(url("ssh://user:secret@git.example/ana/tarih") == "E0514");
    CHECK(url("http://git.example/ana/tarih") == "E0514");
    CHECK(url("git://git.example/ana/tarih") == "E0514");
    CHECK(url("ftp://git.example/ana/tarih") == "E0514");
    CHECK(url("file://relative/tarih") == "E0514");
    CHECK(url("https://git.example") == "E0514");
    CHECK(url("../tarih") == "E0514");
    CHECK(url("https://git.example/a b") == "E0514");
    CHECK(url("-oProxyCommand=evil:x") == "E0514");
    CHECK(url("git@-oProxyCommand=evil:x") == "E0514");
    CHECK(url("ssh://-oProxyCommand=evil/x") == "E0514");
    CHECK(url("ho$t:path") == "E0514");
}

TEST_CASE("settings are validated and dependency manifests are lenient", "[project][diagnostics]") {
    CHECK(codes(*check(package + "[build]\nprofile = \"fast\"\n")) == Codes{{"E0511", "\"fast\""}});
    CHECK(codes(*check(package + "[build]\ndisabled-warnings = [\"unused-tea\"]\n")) ==
          Codes{{"E0511", "[\"unused-tea\"]"}});
    CHECK(codes(*check(package + "[build]\nenabled-warnings = [\"copy-at-first-use\"]\n")) ==
          Codes{{"E0511", "[\"copy-at-first-use\"]"}});
    CHECK(codes(*check(package + "[profile.release]\noptimization = 4\n")) ==
          Codes{{"E0511", "4"}});
    CHECK(codes(*check(package + "[profile.fast]\noptimization = 2\n")) ==
          Codes{{"E0510", "fast"}});
    CHECK(codes(*check(package + "[test]\njobs = 0\nmode = \"vm\"\n")) ==
          Codes{{"E0511", "\"vm\""}, {"E0511", "0"}});
    CHECK(codes(*check(package + "[constraints]\n\"x\" = \"1\"\n")) == Codes{{"E0514", "\"x\""}});
    auto runner = check(package + "[run]\nrunner = [\"skopjemu\"]\n");
    CHECK(codes(*runner) == Codes{{"E0511", "[\"skopjemu\"]"}});
    CHECK(runner->diagnostics.all()[0].notes[0].find("skopjemu") != std::string::npos);
    CHECK(codes(*check(package + "[run]\nrunner = []\n")) == Codes{{"E0511", "[]"}});
    CHECK(codes(*check(package + "[build]\nstrict-align = \"yes\"\n")) ==
          Codes{{"E0511", "\"yes\""}});
    CHECK(codes(*check(package + "[replace]\n\"https://x.example/y\" = {}\n")) ==
          Codes{{"E0513", "{}"}});

    auto lenient = check(package + "future-key = 1\nyugo = \"67.0\"\n[build]\nprofile = "
                                   "\"release\"\n[run]\nrunner = [\"qemu\"]\n[dependencies]\n"
                                   "tarih = { path = \"../t\", features = [\"x\"] }\n",
                         ManifestRole::Dependency);
    REQUIRE(lenient->manifest);
    CHECK(codes(*lenient) == Codes{{"W0501", "\"67.0\""}, {"W0502", "build"}, {"W0502", "run"}});
    CHECK_FALSE(lenient->manifest->build.profile);
    CHECK_FALSE(
        check("[package]\nname = \"ohrid\"\nversion = 1\n", ManifestRole::Dependency)->manifest);
    CHECK(codes(*check(package + "x = 1.5\n")) == Codes{{"E0501", "1.5"}});
}

TEST_CASE("the manifest is found upward and the source layout is listed", "[project]") {
    TempDirectory edirne;
    auto root = std::filesystem::canonical(edirne.path());
    write(root / "yugo.toml", package);
    write(root / "src" / "main.yugo", "func main() {}\n");
    write(root / "src" / "lake.yugo", "\n");
    write(root / "src" / "lake.test.yugo", "\n");
    write(root / "src" / "lake.macos.test.yugo", "\n");
    write(root / "src" / "notes.txt", "\n");
    write(root / "src" / "kopru" / "b.yugo", "\n");
    write(root / "src" / "kopru" / "a.yugo", "\n");
    write(root / "src" / "kopru" / "a.test.yugo", "\n");
    write(root / "src" / "empty" / "README", "\n");
    write(root / "src" / ".hidden" / "x.yugo", "\n");
    write(root / "tests" / "lake.yugo", "\n");
    write(root / "tests" / "data" / "ignored.yugo", "\n");

    CHECK(find_manifest(root / "src" / "kopru") == root / "yugo.toml");
    CHECK(find_manifest(root) == root / "yugo.toml");
    CHECK_FALSE(find_manifest(root / "src" / "kopru", root / "src"));
    CHECK(find_manifest(root / "src", root) == root / "yugo.toml");

    std::string error;
    auto sources = list_sources(root, error);
    INFO(error);
    REQUIRE(sources);
    REQUIRE(sources->modules.size() == 2);
    const auto& top = sources->modules[0];
    CHECK(top.name.empty());
    CHECK(top.files == std::vector<std::filesystem::path>{root / "src" / "lake.yugo",
                                                          root / "src" / "main.yugo"});
    CHECK(top.test_files ==
          std::vector<std::filesystem::path>{root / "src" / "lake.macos.test.yugo",
                                             root / "src" / "lake.test.yugo"});
    CHECK(sources->modules[1].name == "kopru");
    CHECK(sources->modules[1].files ==
          std::vector<std::filesystem::path>{root / "src" / "kopru" / "a.yugo",
                                             root / "src" / "kopru" / "b.yugo"});
    CHECK(sources->modules[1].test_files.size() == 1);
    CHECK(sources->integration_tests ==
          std::vector<std::filesystem::path>{root / "tests" / "lake.yugo"});
    CHECK(test_source("src/x.test.yugo"));
    CHECK(test_source("x.linux.arm64.test.yugo"));
    CHECK_FALSE(test_source("test.yugo"));
    CHECK_FALSE(test_source(".test.yugo"));
    CHECK_FALSE(test_source("x.test.yugo.bak"));

    write(root / "src" / "bad-name" / "x.yugo", "\n");
    CHECK_FALSE(list_sources(root, error));
    CHECK(error.find("src/bad-name/ is not a valid module name") != std::string::npos);
    std::filesystem::remove_all(root / "src" / "bad-name");
    write(root / "src" / "text" / "x.yugo", "\n");
    CHECK_FALSE(list_sources(root, error));
    CHECK(error.find("reserved") != std::string::npos);
    std::filesystem::remove_all(root / "src");
    CHECK_FALSE(list_sources(root, error));
    CHECK(error.find("no src/ directory") != std::string::npos);
    write(root / "src" / "only.test.yugo", "\n");
    CHECK_FALSE(list_sources(root, error));
    CHECK(error.find("no .yugo files") != std::string::npos);
}

TEST_CASE("handwritten proof manifests retain exact claims and diagnose malformed pins",
          "[project][proof-export]") {
    const auto edirne_pin = std::string(64, 'a');
    const auto edirne_settings =
        "[proof]\nroots = [\"ohrid.edirne\"]\n[proof.lean]\n"
        "project = \"proofs/edirne\"\nclaims = [{theorem = \"Proofs:edirne\", "
        "goal = \"Goals:edirne_goal\", digest = \"" +
        edirne_pin + "\"}]\n[proof.hol4]\n";
    auto edirne = check(package + edirne_settings);
    REQUIRE(edirne->manifest);
    REQUIRE(edirne->diagnostics.all().empty());
    const auto& sofia = edirne->manifest->proof;
    CHECK(sofia.roots == std::vector<std::string>{"ohrid.edirne"});
    REQUIRE(sofia.projects.size() == 2);
    CHECK(sofia.projects[0].backend == proof::Backend::Lean);
    CHECK(sofia.projects[0].directory == "proofs/edirne");
    REQUIRE(sofia.projects[0].claims.size() == 1);
    CHECK(sofia.projects[0].claims[0].theorem == "Proofs:edirne");
    CHECK(sofia.projects[0].claims[0].goal == "Goals:edirne_goal");
    CHECK(sofia.projects[0].claims[0].expected_digest == edirne_pin);
    CHECK(sofia.projects[1].directory == "proofs/hol4");

    auto bursa = check(package + edirne_settings, ManifestRole::Dependency);
    REQUIRE(bursa->manifest);
    CHECK(bursa->manifest->proof.projects.empty());
    CHECK(bursa->manifest->proof.roots.empty());
    CHECK(codes(*bursa) == Codes{{"W0502", "proof"}});

    CHECK(codes(*check(package + "[proof]\nroots = 67\n")) == Codes{{"E0511", "67"}});
    CHECK(codes(*check(package + "[proof.lean]\nclaims = [67]\n")) == Codes{{"E0511", "67"}});
    auto plovdiv = check(package + "[proof.lean]\nclaims = [{theorem = \"Proofs:edirne\", "
                                   "goal = \"Goals:edirne_goal\", digest = \"67\"}]\n");
    CHECK(codes(*plovdiv) == Codes{{"E0511", "\"67\""}});
    auto mostar = check(package + "[proof.lean]\nclaims = [{theorem = \"Proofs:edirne\"}]\n");
    REQUIRE(mostar->diagnostics.all().size() == 1);
    CHECK(mostar->diagnostics.all()[0].code == "E0513");
    auto nis = check(package + "[proof.lean]\nclaims = ["
                               "{theorem = \"Proofs:edirne\", goal = \"Goals:edirne_goal\"},"
                               "{theorem = \"Proofs:edirne\", goal = \"Goals:sofia_goal\"}]\n");
    REQUIRE(nis->diagnostics.all().size() == 1);
    CHECK(nis->diagnostics.all()[0].code == "E0513");
    auto prizren = check(package + "[proof.rocq]\n");
    REQUIRE(prizren->diagnostics.all().size() == 1);
    CHECK(prizren->diagnostics.all()[0].code == "E0510");
    auto izmir = check(package + "[verify]\nproof-backend = \"rocq\"\n");
    REQUIRE(izmir->diagnostics.all().size() == 1);
    CHECK(izmir->diagnostics.all()[0].code == "E0511");
    auto vardar = check(package + "[verify]\nencoding = \"bits\"\n");
    REQUIRE(vardar->diagnostics.all().size() == 1);
    CHECK(vardar->diagnostics.all()[0].code == "E0511");
    for (std::string drina : {"auto", "integer", "cross"}) {
        auto checked = check(package + "[verify]\nencoding = \"" + drina + "\"\n");
        CHECK(checked->diagnostics.all().empty());
        REQUIRE(checked->manifest);
        CHECK(checked->manifest->verify.encoding == drina);
    }
    auto kotor = check(package + "[verify]\ntheorems = [\"proofs/BalkanScript.sml\"]\n");
    CHECK(kotor->diagnostics.all().empty());
    REQUIRE(kotor->manifest);
    CHECK(kotor->manifest->verify.lean_theorems ==
          std::vector<std::string>{"proofs/BalkanScript.sml"});
    auto skopje = check(package + "[verify]\ntheorems = [\"a\"]\nlean-theorems = [\"b\"]\n");
    REQUIRE(skopje->diagnostics.all().size() == 1);
    CHECK(skopje->diagnostics.all()[0].code == "E0511");
}
TEST_CASE("build workers read the root manifest without failing on keys they do not know",
          "[project]") {
    auto text = package +
                "[build]\nscript = \"build.yugo\"\nlink-libc = true\nfuture-key = \"skopje\"\n"
                "[future-section]\nvardar = 67\n";
    auto strict = check(text);
    CHECK_FALSE(strict->manifest);
    auto reported = codes(*strict);
    std::sort(reported.begin(), reported.end());
    CHECK(reported == Codes{{"E0510", "future-key"}, {"E0510", "future-section"}});
    auto worker = check(text, ManifestRole::BuildWorker);
    INFO(worker->diagnostics.render_text(worker->sources));
    REQUIRE(worker->manifest);
    CHECK(worker->diagnostics.all().empty());
    CHECK(worker->manifest->build.link_libc == true);
    auto wrong = check(package + "[build]\nlink-libc = \"yes\"\n", ManifestRole::BuildWorker);
    CHECK(codes(*wrong) == Codes{{"E0511", "\"yes\""}});
}

TEST_CASE("recursive layouts validate module boundaries at the manifest entry",
          "[project][recursive-layout]") {
    const auto edirne = package + "[sources]\nlayout = \"recursive\"\n";
    for (auto role : {ManifestRole::Root, ManifestRole::Dependency}) {
        auto valid = check(edirne + "modules = [\"han\", \"han.avlu\"]\n", role);
        REQUIRE(valid->manifest);
        CHECK(valid->manifest->layout.recursive);
        CHECK(valid->manifest->layout.modules.size() == 2);
        CHECK(valid->text_of(valid->manifest->layout.modules.at("han.avlu")) == "\"han.avlu\"");
    }
    CHECK_FALSE(check(package)->manifest->layout.recursive);
    CHECK(codes(*check(package + "[sources]\nmodules = []\n")) == Codes{{"E0511", "[]"}});
    CHECK(codes(*check(package + "[sources]\nlayout = \"glob\"\n")) ==
          Codes{{"E0511", "\"glob\""}});
    CHECK(codes(*check(edirne + "modules = [67]\n")) == Codes{{"E0511", "67"}});
    CHECK(codes(*check(edirne + "glob = []\n")) == Codes{{"E0510", "glob"}});
    for (std::string invalid :
         {"ohrid.han", "core", "bad-name", "han/oda", "han..oda", "a.b.c.d.e.f.g.h.i"}) {
        auto value = "\"" + invalid + "\"";
        CHECK(codes(*check(edirne + "modules = [" + value + "]\n")) == Codes{{"E0516", value}});
    }
    auto duplicate = check(edirne + "modules = [\"han\", \"han\"]\n");
    REQUIRE(codes(*duplicate) == Codes{{"E0516", "\"han\""}});
    CHECK(duplicate->diagnostics.all().front().labels.size() == 1);
    auto conflict = check(edirne + "modules = [\"han.avlu\"]\n"
                                   "[dependencies]\nhan = { path = \"../han\" }\n");
    CHECK(codes(*conflict) == Codes{{"E0516", "\"han.avlu\""}});
}
