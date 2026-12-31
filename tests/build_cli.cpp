#include "git_support.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include <cstdlib>
#include <future>
#include <map>
using namespace yugo;
using namespace yugo::project_test;

namespace {
// Compilers started by this binary never write module objects to the user's cache.
const bool subprocess_default = [] {
    setenv("YUGO_INCREMENTAL", "off", 0);
    return true;
}();

ProcessResult terminal_build(const std::filesystem::path& root, std::string_view terminal,
                             bool cancel = false, bool ci = false) {
    constexpr std::string_view script = R"python(
import errno
import fcntl
import os
import signal
import struct
import subprocess
import sys
import termios

master, slave = os.openpty()
fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack('HHHH', 24, 80, 0, 0))
env = dict(os.environ, TERM=sys.argv[2], CI=sys.argv[4])
with subprocess.Popen([sys.argv[1], 'build', '--jobs', '2'], stderr=slave, env=env) as child:
    os.close(slave)
    cancel = sys.argv[3] == 'cancel'
    seen = b''
    while True:
        try:
            data = os.read(master, 4096)
        except OSError as error:
            if error.errno != errno.EIO:
                raise
            break
        if not data:
            break
        os.write(2, data)
        if cancel:
            seen = (seen + data)[-4096:]
            if b'Building ' in seen:
                child.send_signal(signal.SIGINT)
                cancel = False
    os.close(master)
    sys.exit(child.wait())
)python";
    ProcessOptions options;
    options.directory = root;
    options.timeout_milliseconds = 45000;
    return run_process({"python3", "-c", std::string(script), YUGO_TEST_COMPILER,
                        std::string(terminal), cancel ? "cancel" : "build", ci ? "true" : ""},
                       options);
}
} // namespace

TEST_CASE("scripted progress counts the selected actions including reuse",
          "[build-cli][progress]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    const auto root = edirne.path();
    write(root / "yugo.toml", manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let bursa = b.add(build.command("bursa", "/bin/sh").arg("-c")
        .arg("echo bursa output; : > \"$1\"").arg("bursa").output_arg("bursa.txt"))
    let _ = b.add(build.command("ohrid", "/bin/sh").arg("-c")
        .arg("echo ohrid output; : > \"$1\"").arg("ohrid").output_arg("ohrid.txt")
        .depends_on(bursa))
    let _ = b.add(build.command("plovdiv", "/usr/bin/false"))
}
)yugo");
    auto cold = yugoc(root, {"build", "ohrid"});
    REQUIRE(cold.ok());
    CHECK(cold.out == "bursa output\nohrid output\nBuild complete: 2 executed, 0 reused\n");
    CHECK(cold.err.starts_with("[0/2] Building\n[1/2] Built bursa\n[2/2] Built ohrid\n"));
    CHECK(cold.err.find("[2/2] Finished in ") != std::string::npos);
    CHECK(cold.err.find('\x1b') == std::string::npos);

    auto warm = yugoc(root, {"build", "ohrid", "--progress=plain", "--explain"});
    REQUIRE(warm.ok());
    CHECK(warm.out == "bursa output\nohrid output\nBuild complete: 0 executed, 2 reused\n");
    CHECK(warm.err.find("bursa: inputs and outputs match\n") != std::string::npos);
    CHECK(warm.err.find(" Built ") == std::string::npos);
    CHECK(warm.err.find("[2/2] Finished in ") != std::string::npos);
    auto quiet = yugoc(root, {"build", "ohrid", "--progress=off"});
    REQUIRE(quiet.ok());
    CHECK(quiet.out == warm.out);
    CHECK(quiet.err.empty());

    auto plan = yugoc(root, {"build", "--plan", "--progress=plain"});
    REQUIRE(plan.ok());
    CHECK(json::parse(plan.out).value);
    CHECK(plan.err.empty());
    auto listed = yugoc(root, {"build", "--list", "--progress=plain"});
    REQUIRE(listed.ok());
    CHECK(listed.out.find("ohrid\n") != std::string::npos);
    CHECK(listed.err.empty());

    auto failed = yugoc(root, {"build", "plovdiv"});
    CHECK(failed.exit_code == 1);
    CHECK(failed.err.starts_with("[0/1] Building\n"));
    CHECK(failed.err.find("error[E0562]") != std::string::npos);
    CHECK(failed.err.find("Finished in") == std::string::npos);
    auto json_failure = yugoc(root, {"build", "plovdiv", "--progress=plain", "--diagnostics=json"});
    auto json_quiet = yugoc(root, {"build", "plovdiv", "--progress=off", "--diagnostics=json"});
    CHECK(json_failure.exit_code == 1);
    CHECK(json_failure.err == json_quiet.err);
    CHECK(json_failure.err.find("\"code\":\"E0562\"") != std::string::npos);

    write(root / "build.yugo", "import build\nfunc plan(_ b: inout build.Builder) {}\n");
    auto empty = yugoc(root, {"build"});
    REQUIRE(empty.ok());
    CHECK(empty.out == "Build complete: 0 executed, 0 reused\n");
    CHECK(empty.err.starts_with("[0/0] Finished in "));
}

TEST_CASE("progress keeps streamed output together", "[build-cli][progress]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    const auto root = edirne.path();
    write(root / "yugo.toml", manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.command("ohrid", "/bin/sh").arg("-c")
        .arg("printf ohrid >&2; /bin/sleep 0.3; printf '_stream\\n' >&2").console().uncached())
    let _ = b.add(build.command("vardar", "/usr/bin/true").uncached())
}
)yugo");
    auto streamed = yugoc(root, {"build", "--jobs", "2", "--progress=plain"});
    REQUIRE(streamed.ok());
    auto stream = streamed.err.find("ohrid_stream\n");
    REQUIRE(stream != std::string::npos);
    auto vardar = streamed.err.find(" Built vardar\n");
    REQUIRE(vardar != std::string::npos);
    CHECK(vardar > stream);
    CHECK(streamed.err.find("[2/2] Finished in ") != std::string::npos);
}

TEST_CASE("terminal progress shows parallel actions and clears on cancellation",
          "[build-cli][progress]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    const auto root = edirne.path();
    write(root / "yugo.toml", manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.command("ohrid", "/bin/sleep").arg("0.3").uncached())
    let _ = b.add(build.command("struga", "/bin/sleep").arg("0.3").uncached())
}
)yugo");
    auto terminal = terminal_build(root, "xterm");
    INFO(terminal.err);
    REQUIRE(terminal.ok());
    CHECK(terminal.err.find("[0/2]  Building ") != std::string::npos);
    CHECK(terminal.err.find("(+1 running)") != std::string::npos);
    CHECK(terminal.err.find("\r\x1b[2K[2/2] Finished in ") != std::string::npos);
    CHECK(terminal.out == "Build complete: 2 executed, 0 reused\n");

    auto basic = terminal_build(root, "dumb");
    REQUIRE(basic.ok());
    CHECK(basic.err.starts_with("[0/2] Building"));
    CHECK(basic.err.find('\x1b') == std::string::npos);
    auto ci = terminal_build(root, "xterm", false, true);
    REQUIRE(ci.ok());
    CHECK(ci.err.starts_with("[0/2] Building"));
    CHECK(ci.err.find('\x1b') == std::string::npos);
    auto cancelled = terminal_build(root, "xterm", true);
    CHECK_FALSE(cancelled.timed_out);
    CHECK(cancelled.exit_code == 1);
    CHECK(cancelled.err.find("\r\x1b[2K") < cancelled.err.find("error[E0562]"));
    CHECK(cancelled.err.find("error[E0562]") != std::string::npos);
    CHECK(cancelled.err.find("Finished in ") == std::string::npos);
}

TEST_CASE("build plans read bounded project data and see edits immediately", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    const auto root = edirne.path();
    write(root / "yugo.toml", manifest("varna", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    guard case .err(let escape) = b.read_file("../varna", max_bytes: 10),
          escape.kind == .invalid_path else { b.error("accepted an escaping path"); return }
    guard case .err(let missing) = b.read_file("missing.txt", max_bytes: 10),
          missing.kind == .os else { b.error("accepted a missing file"); return }
    guard case .err(let large) = b.read_file("bitola.txt", max_bytes: 1),
          large.kind == .limit else { b.error("ignored the read limit"); return }
    guard case .ok(let label) = b.read_text("bitola.txt", max_bytes: 10) else {
        b.error("could not read bitola.txt")
        return
    }
    b.add_test(build.test(label, "/usr/bin/true"))
}
)yugo");
    for (const std::string label : {"struga", "ohrid"}) {
        write(root / "bitola.txt", label);
        const auto listed = yugoc(root, {"test", "--list"});
        INFO(listed.err);
        REQUIRE(listed.ok());
        CHECK(listed.out == label + "\n");
    }
}

TEST_CASE("scripted builds resolve invoking and host compilers through PATH", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    write(edirne.path() / "yugo.toml", manifest("varna", "[build]\nscript = \"build.yugo\"\n"));
    write(edirne.path() / "build.yugo", "import build\nfunc plan(_ b: inout build.Builder) {}\n");
    auto compiler = std::filesystem::path(YUGO_TEST_COMPILER);
    ProcessOptions options;
    options.directory = edirne.path();
    options.timeout_milliseconds = 240000;
    options.environment = {{"PATH", compiler.parent_path().string() + ":" +
                                        process_environment("PATH").value_or("/usr/bin:/bin")}};
    auto plan = run_process({"/usr/bin/env", compiler.filename().string(), "build", "--plan",
                             "--build-host-compiler", compiler.filename().string()},
                            options);
    INFO(plan.err);
    REQUIRE(plan.ok());
    REQUIRE(json::parse(plan.out).value);
}

TEST_CASE("scripted build CLI compiles roots tests installs and packages", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need an explicitly selected native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path() / "fixture";
    std::filesystem::copy(std::filesystem::path(YUGO_BUILD_FIXTURE), root,
                          std::filesystem::copy_options::recursive);
    auto plan = yugoc(root, {"build", "--plan"});
    INFO(plan.err);
    REQUIRE(plan.ok());
    auto parsed = json::parse(plan.out);
    REQUIRE(parsed.value);
    CHECK(parsed.value->integer_field("version") == 1);
    CHECK(parsed.value->find("actions")->size() == 10);
    auto first = yugoc(root, {"build", "--explain"});
    INFO(first.err);
    REQUIRE(first.ok());
    CHECK(first.err.find("[0/10] Building\n") != std::string::npos);
    auto second = yugoc(root, {"build", "--explain"});
    INFO(second.err);
    REQUIRE(second.ok());
    CHECK(second.out.find("0 executed, 10 reused") != std::string::npos);
    CHECK(second.err.find("[10/10] Finished in ") != std::string::npos);
    CHECK(yugoc(root, {"run", "--build-target", "belgrade_o0"}).exit_code == 67);
    auto tests = yugoc(root, {"test"});
    INFO(tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("native_o0: passed") != std::string::npos);
    CHECK(tests.out.find("native_o2: passed") != std::string::npos);
    CHECK(tests.out.find("optional_gpu: skipped") != std::string::npos);
    CHECK(tests.out.find("3 passed, 0 failed, 1 skipped") != std::string::npos);
    auto listed = yugoc(root, {"test", "--list", "--suite", "native_*", "--exclude", "native_o2"});
    INFO(listed.err);
    REQUIRE(listed.ok());
    CHECK(listed.out == "native_o0\n");
    auto narrowed = yugoc(root, {"test", "--suite", "native_*", "--exclude", "native_o2"});
    INFO(narrowed.err);
    REQUIRE(narrowed.ok());
    CHECK(narrowed.out.find("native_o0: passed (") != std::string::npos);
    CHECK(narrowed.out.find("native_o2") == std::string::npos);
    CHECK(narrowed.out.find("1 passed, 0 failed, 0 skipped") != std::string::npos);
    auto unknown = yugoc(root, {"test", "--suite", "tirana"});
    CHECK(unknown.exit_code == 1);
    CHECK(unknown.err.find("E0563") != std::string::npos);
    CHECK(unknown.err.find("unknown suite or label 'tirana' in --suite") != std::string::npos);
    auto unmatched = yugoc(root, {"test", "--list", "--suite", "tirana_*", "--suite", "c_abi"});
    INFO(unmatched.err);
    REQUIRE(unmatched.ok());
    CHECK(unmatched.out == "c_abi\n");
    CHECK(unmatched.err.find("W0505") != std::string::npos);
    auto prefix = edirne.path() / "installed";
    auto installed = yugoc(root, {"install", "--prefix", prefix.string()});
    INFO(installed.err);
    REQUIRE(installed.ok());
    auto relocated = edirne.path() / "relocated";
    std::filesystem::rename(prefix, relocated);
    write(edirne.path() / "consumer.c",
          "#include <ankara.h>\nint main(void) {return ankara_value() == 67 ? 0 : 1;}\n");
    ProcessOptions process;
    process.directory = edirne.path();
    process.timeout_milliseconds = 30000;
    auto compiled = run_process({"cc", "consumer.c", "-I", (relocated / "include").string(),
                                 (relocated / "lib/libbalkan.a").string(), "-o", "consumer"},
                                process);
    INFO(compiled.err);
    REQUIRE(compiled.ok());
    CHECK(run_process({(edirne.path() / "consumer").string()}, process).ok());
    auto archive = edirne.path() / "package.tar";
    auto packaged = yugoc(root, {"package", "--output", archive.string()});
    INFO(packaged.err);
    REQUIRE(packaged.ok());
    CHECK(std::filesystem::file_size(archive) > 0);
    auto time = std::filesystem::last_write_time(root / "native/ankara.h");
    write(root / "native/ankara.h", read(root / "native/ankara.h") + "\n// varna changed\n");
    std::filesystem::last_write_time(root / "native/ankara.h", time);
    auto header = yugoc(root, {"build", "--explain"});
    INFO(header.err);
    REQUIRE(header.ok());
    CHECK(header.err.find("ankara: ") != std::string::npos);
    CHECK(header.err.find("native/ankara.h changed") != std::string::npos);
    CHECK_FALSE(yugoc(root, {"build", "--option", "unknown=true"}).ok());
}
TEST_CASE("scripted clean keeps build entries yugoc did not write", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("kotor", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", "import build\nfunc plan(_ b: inout build.Builder) { "
                               "let _ = b.add(build.group(\"all\")) }\n");
    REQUIRE(yugoc(root, {"build"}).ok());
    REQUIRE(std::filesystem::exists(root / "build/.yugo"));
    write(root / "build/toolchain/bin/yugoc", "pinned");
    write(root / "build/debug/CMakeCache.txt", "cmake");
    auto cleaned = yugoc(root, {"clean"});
    INFO(cleaned.err);
    REQUIRE(cleaned.ok());
    CHECK(cleaned.out == "kept in build/, not written by yugoc: debug toolchain\n");
    CHECK_FALSE(std::filesystem::exists(root / "build/.yugo"));
    CHECK(std::filesystem::exists(root / "build/toolchain/bin/yugoc"));
    CHECK(std::filesystem::exists(root / "build/debug/CMakeCache.txt"));
}
TEST_CASE("build scripts compute target names and paths", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let lake = b.string_option("lake", default_value: "ohrid")
    let widths = [32, 64]
    for i in 0..<2 {
        let bits = widths[i]
        let program = b.add(build.program("\(lake)_\(bits)", "main.yugo").output("bin/\(lake)-\(bits)")
            .optimization(i * 2))
        b.add_test(build.test("\(lake)_\(bits)_run", program).expect_exit(67).label("width_\(bits)").label(lake))
        b.install(program, to: "bin/\(lake)-\(bits)")
    }
})yugo");
    auto listed = yugoc(root, {"test", "--list"});
    INFO(listed.err);
    REQUIRE(listed.ok());
    CHECK(listed.out == "ohrid_32_run\nohrid_64_run\n");
    auto plan = yugoc(root, {"build", "--plan"});
    REQUIRE(plan.ok());
    CHECK(plan.out.find(R"("bin/ohrid-64")") != std::string::npos);
    auto by_label = yugoc(root, {"test", "--suite", "width_64"});
    INFO(by_label.out + by_label.err);
    REQUIRE(by_label.ok());
    CHECK(by_label.out.find("ohrid_64_run: passed (") != std::string::npos);
    CHECK(by_label.out.find("1 passed, 0 failed, 0 skipped") != std::string::npos);
    auto renamed = yugoc(root, {"test", "--list", "--option", "lake=prespa", "--suite", "prespa"});
    INFO(renamed.err);
    REQUIRE(renamed.ok());
    CHECK(renamed.out == "prespa_32_run\nprespa_64_run\n");
    auto prefix = root / "installed";
    auto installed = yugoc(root, {"install", "--prefix", prefix.string()});
    INFO(installed.err);
    REQUIRE(installed.ok());
    for (const auto* name : {"ohrid-32", "ohrid-64"}) {
        CAPTURE(name);
        CHECK(run_process({(prefix / "bin" / name).string()}, 30).exit_code == 67);
    }
}
TEST_CASE("scripted packages keep entry files outside src", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("prilep", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "src/lake/ohrid/ohrid.yugo", "public func depth() -> Int { return 67 }\n");
    write(root / "apps/prilep.yugo",
          "import lake.ohrid\nfunc main() -> Int { return ohrid.depth() }\n");
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let app = b.add(build.program("prilep", "apps/prilep.yugo"))
    b.add_test(build.test("prilep_run", app).expect_exit(67))
})");
    auto metadata = yugoc(root, {"metadata", "--format=json"});
    INFO(metadata.err);
    REQUIRE(metadata.ok());
    CHECK(metadata.out.find("\"lake.ohrid\"") != std::string::npos);
    auto tests = yugoc(root, {"test"});
    INFO(tests.out + tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("prilep_run: passed") != std::string::npos);
    std::filesystem::remove(root / "build.yugo");
    write(root / "yugo.toml", manifest("prilep"));
    auto conventional = yugoc(root, {"check"});
    CHECK(conventional.exit_code == 1);
    CHECK(conventional.err.find("E0521") != std::string::npos);
}
TEST_CASE("published products keep stable paths", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let lake = b.string_option("published", default_value: "bin/ohrid")
    let app = b.add(build.program("ohrid", "main.yugo").publish_as(lake))
    // Suites can run where the products are, as CMake tests run in the build directory.
    b.add_test(build.test("ohrid_run", "./bin/ohrid").working_directory("{publish}").expect_exit(67)
        .depends_on(app))
})");
    REQUIRE(yugoc(root, {"build"}).ok());
    auto product = root / "build/debug/bin/ohrid";
    CHECK(std::filesystem::is_symlink(product));
    CHECK(run_process({product.string()}, 30).exit_code == 67);
    write(root / "main.yugo", "func main() -> Int { return 60 + 6 }\n");
    REQUIRE(yugoc(root, {"build"}).ok());
    CHECK(run_process({product.string()}, 30).exit_code == 66);
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    auto tests = yugoc(root, {"test"});
    INFO(tests.out + tests.err);
    CHECK(tests.ok());
    write(root / "build/debug/cmake-tree/ohrid", "built by CMake");
    auto refused = yugoc(root, {"build", "--option", "published=cmake-tree/ohrid"});
    CHECK(refused.exit_code == 1);
    CHECK(refused.err.find("E0564") != std::string::npos);
    CHECK(refused.err.find("Finished in ") == std::string::npos);
    CHECK(read(root / "build/debug/cmake-tree/ohrid") == "built by CMake");
    REQUIRE(yugoc(root, {"clean"}).ok());
    CHECK_FALSE(std::filesystem::exists(std::filesystem::symlink_status(product)));
    CHECK_FALSE(std::filesystem::exists(root / "build/debug/bin"));
    CHECK(read(root / "build/debug/cmake-tree/ohrid") == "built by CMake");
}
TEST_CASE("pinned compilers that support dependency records write them", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("struga", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    std::filesystem::create_directories(root / "tools/new");
    std::filesystem::create_symlink(YUGO_TEST_COMPILER, root / "tools/new/yugoc");
    write(root / "tools/old/yugoc", "#!/bin/sh\necho 'usage: yugoc [-MD] FILE'\n");
    std::filesystem::permissions(root / "tools/old/yugoc", std::filesystem::perms::owner_all);
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.program("current", "main.yugo").compiler("{root}/tools/new/yugoc"))
    let _ = b.add(build.program("older", "main.yugo").compiler("{root}/tools/old/yugoc"))
})");
    auto plan = yugoc(root, {"build", "--plan"});
    INFO(plan.err);
    REQUIRE(plan.ok());
    auto parsed = json::parse(plan.out);
    REQUIRE(parsed.value);
    std::map<std::string, std::string> arguments;
    for (const auto& action : parsed.value->find("actions")->items()) {
        arguments[std::string(action.string_field("name").value_or(""))] =
            action.find("arguments")->dump();
    }
    CHECK(arguments["current"].find("--dependency-record=") != std::string::npos);
    CHECK(arguments["older"].find("--dependency-record=") == std::string::npos);
    CHECK(arguments["older"].find("\"-MD\"") != std::string::npos);
    CHECK(arguments["current"].find("__build-compile") != std::string::npos);
    CHECK(arguments["older"].find("__build-compile") == std::string::npos);
    CHECK(arguments["older"].find("--build-authority") == std::string::npos);
    write(root / "yugo.toml", manifest("struga", "[build]\nscript = \"build.yugo\"\n"
                                                 "[sources]\nlayout = \"recursive\"\n"));
    auto unsupported = yugoc(root, {"build", "--plan"});
    CHECK_FALSE(unsupported.ok());
    CHECK(unsupported.err.find("E0565") != std::string::npos);
    CHECK(unsupported.err.find("recursive source layouts") != std::string::npos);
}
TEST_CASE("suite selection needs a build script", "[build-cli]") {
    TempDirectory edirne;
    write(edirne.path() / "yugo.toml", manifest("ohrid"));
    write(edirne.path() / "src/main.yugo", "func main() -> Int { return 67 }\n");
    for (const auto* option : {"--suite", "--exclude"}) {
        auto run = yugoc(edirne.path(), {"test", option, "struga"});
        CHECK(run.exit_code == 1);
        CHECK(run.err.find("E0560") != std::string::npos);
    }
}
TEST_CASE("dependency scripts require explicit approval and never execute during metadata",
          "[build-cli]") {
    TempDirectory edirne;
    auto root = edirne.path() / "root";
    auto dependency = edirne.path() / "tools";
    write(root / "yugo.toml",
          manifest("belgrade", "[build]\nscript = \"build.yugo\"\n[build-dependencies]\nvarna = "
                               "{path = \"../tools\"}\n"));
    write(root / "build.yugo", "import build\nimport system\nfunc plan(_ b: inout "
                               "build.Builder) {}\n");
    write(dependency / "yugo.toml", manifest("varna", "[build]\nscript = \"build.yugo\"\n"));
    write(dependency / "build.yugo", "invalid script that must not be compiled by metadata\n");
    auto metadata = yugoc(root, {"metadata", "--format", "json"});
    INFO(metadata.err);
    REQUIRE(metadata.ok());
    CHECK(metadata.err.find("W0502") == std::string::npos);
    CHECK_FALSE(std::filesystem::exists(root / "build/.yugo/planners"));
    CHECK(yugoc(root, {"fetch", "--offline"}).ok());
    if (native_builds) {
        auto built = yugoc(root, {"build"});
        INFO(built.err);
        CHECK(built.ok());
        auto text = read(root / "yugo.toml");
        text.insert(text.find("[build-dependencies]"), "approved-scripts = [\"varna\"]\n");
        write(root / "yugo.toml", text);
        auto approved = yugoc(root, {"build"});
        CHECK_FALSE(approved.ok());
        CHECK((approved.err.find("build script") != std::string::npos ||
               approved.err.find("build target") != std::string::npos));
        write(dependency / "yugo.toml",
              manifest("varna", "[build]\nscript = \"build.yugo\"\n"
                                "script-modules = [\"symbols=recipe/symbols\"]\n"));
        write(dependency / "recipe/symbols/symbols.yugo",
              "public func text() -> StaticString { return \"67\" }\n");
        write(dependency / "build.yugo", R"(import build
import symbols
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.write("symbol", "symbol.txt", symbols.text()))
})");
        write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.copy("consumer").file("{artifact:varna/symbol}", to: "result.txt"))
})");
        auto trusted = yugoc(root, {"build"});
        INFO(trusted.err);
        REQUIRE(trusted.ok());
        CHECK(yugoc(root, {"build", "--frozen"}).ok());
        write(dependency / "helper.yugo", "func ankara_helper() -> Int {return 67}\n");
        auto changed = yugoc(root, {"build", "--locked"});
        CHECK_FALSE(changed.ok());
        CHECK(changed.err.find("E0531") != std::string::npos);
    }
}

TEST_CASE("Yugo objects form native archives consumable from C", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("varna", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "varna.test.yugo", "@test func ankara_assertion() {assert(67 == 67)}\n");
    write(root / "varna.yugo", "@export(\"C\") public func varna_value() -> i32 { return 67 }\n");
    write(root / "consumer.c",
          "extern int varna_value(void);\nint main(void) {return varna_value() == 67 ? 0 : 1;}\n");
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let object = b.add(build.yugo_object("varna_object", "varna.yugo").output("varna.o"))
    let library = b.add(build.archive("varna_archive").source(object).output("libvarna.a").runtime("{runtime}"))
    let main = b.add(build.native_object("main", "consumer.c").output("main.o"))
    let program = b.add(build.native_program("consumer").language("c++").link_file(main).link(library))
    b.add_test(build.test("native_abi", program))
    b.add_test(build.unit_tests("native_tests", "varna.test.yugo"))
    b.add_test(build.unit_tests("interpreter_tests", "varna.test.yugo").interpret())
})");
    auto built = yugoc(root, {"test", "--link-libc=on"});
    INFO(built.err);
    REQUIRE(built.ok());
    CHECK(built.out.find("native_abi: passed") != std::string::npos);
}
#if defined(__APPLE__) && defined(__aarch64__)
TEST_CASE("Darwin shared libraries and clients stay separate across targets",
          "[build-cli][macos]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("varna", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "varna.yugo", "@export(\"C\") func varna_value() -> i32 {return 60}\n");
    write(root / "bursa.mm", R"(extern "C" int varna_value();
extern "C" int bursa_value() { return varna_value() + 7; }
)");
    write(root / "skopje.c", "int bursa_value(void);\nint main(void) {return bursa_value();}\n");
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let varna = b.add(build.yugo_object("varna", "varna.yugo").output("varna.o"))
    let bursa = b.add(build.shared_library("bursa").source("bursa.mm").link_file(varna)
        .link_file("{runtime}").install_name("@rpath/libbursa.dylib")
        .output("libbursa.dylib").publish_as("libbursa.dylib"))
    let skopje = b.add(build.native_program("skopje").source("skopje.c")
        .link_file(bursa).rpaths([bursa.directory()]).publish())
    b.add_test(build.test("ohrid", skopje).expect_exit(67))
})");
    auto build = [&](bool intel, bool warm) {
        auto target = intel ? "--target=x86_64-macos" : "--target=arm64-macos";
        auto result = yugoc(root, {"build", target, "--explain"});
        INFO(result.error << result.err);
        REQUIRE(result.ok());
        if (warm) {
            CHECK(result.err.find("skopje: inputs and outputs match") != std::string::npos);
        }
        auto dir = root / "build" / (intel ? "x86_64-apple-macosx/debug" : "debug");
        for (auto name : {"libbursa.dylib", "skopje"}) {
            auto arch = run_process({"/usr/bin/lipo", "-archs", (dir / name).string()}, 30);
            INFO(arch.err);
            REQUIRE(arch.ok());
            CHECK(arch.out == (intel ? "x86_64\n" : "arm64\n"));
        }
    };
    build(true, false);
    build(false, false);
    build(true, true);
    if (run_process({"/usr/bin/arch", "-x86_64", "/usr/bin/true"}, 10).ok()) {
        auto result = yugoc(root, {"test", "--target=x86_64-macos", "ohrid"});
        INFO(result.error << result.err);
        REQUIRE(result.ok());
        CHECK(result.out.find("ohrid: passed") != std::string::npos);
    }
}
#endif

TEST_CASE("binding graph artifacts supply private generated modules and native helpers",
          "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    auto generator = std::filesystem::path(YUGO_TEST_COMPILER).parent_path() / "yugo-bindgen";
    if (!std::filesystem::exists(generator)) {
        SKIP("binding generator not configured");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("bursa", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "ankara.h", "int ankara_value(void);\n");
    write(root / "ankara.c", "int ankara_value(void) {return 67;}\n");
    write(root / "main.yugo",
          "import ankara\nfunc main() -> Int {unsafe {return Int(ankara.ankara_value())}}\n");
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    // Bindings for module ankara (ankara.yugo, its helpers and metadata).
    let generated = b.add(build.bindings("ankara", header: "ankara.h").allow(["ankara_*"]))
    let native = b.add(build.native_object("ankara_native", "ankara.c").output("ankara.o"))
    let program = b.add(build.program("bursa", "main.yugo").bindings(generated).link_file(native))
    b.add_test(build.test("bindings", program).expect_exit(67))
})");
    auto first = yugoc(root, {"test"});
    INFO(first.err);
    REQUIRE(first.ok());
    auto second = yugoc(root, {"build", "--explain"});
    INFO(second.err);
    REQUIRE(second.ok());
    CHECK(second.err.find("bursa: inputs and outputs match") != std::string::npos);
}

TEST_CASE("pkg-config libraries reach Yugo programs and their bindings", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    auto generator = std::filesystem::path(YUGO_TEST_COMPILER).parent_path() / "yugo-bindgen";
    if (!std::filesystem::exists(generator) || !run_process({"pkg-config", "--version"}, 10).ok()) {
        SKIP("binding generator or pkg-config not available");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("sarajevo", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "mostar.h", "#include <stdint.h>\n#ifndef MOSTAR_BASE\n#error MOSTAR_BASE "
                             "comes from pkg-config\n#endif\nint32_t mostar_value(void);\n");
    write(root / "mostar.c", "int mostar_value(void) {return 67;}\n");
    write(root / "mostar_api.txt", "# the bridge's value\n\n  mostar_value  \n");
    write(root / "main.yugo",
          "import mostar\nfunc main() -> Int {unsafe {return Int(mostar.mostar_value())}}\n");
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let object = b.add(build.native_object("mostar_object", "mostar.c").output("mostar.o"))
    let archive = b.add(build.archive("mostar_archive").source(object).output("libmostar.a"))
    let metadata = b.add(build.write("mostar_metadata", "mostar.pc",
        "libdir=\(archive.directory())\nName: mostar\nDescription: Balkan fixture\nVersion: 0.1.0\nLibs: -L${libdir} -lmostar\nCflags: -DMOSTAR_BASE=7\n"))
    let found = b.add(build.pkg_config("mostar_system", package: "mostar").minimum("0.1")
        .env("PKG_CONFIG_PATH", metadata.directory()))
    let generated = b.add(build.bindings("mostar", header: "mostar.h").standard("gnu11")
        .allow_file("mostar_api.txt").link(found))
    let o0 = b.add(build.program("sarajevo_o0", "main.yugo").output("sarajevo-o0").optimization(0)
        .bindings(generated).link(found))
    let o2 = b.add(build.program("sarajevo_o2", "main.yugo").output("sarajevo-o2").optimization(2)
        .bindings(generated).link(found))
    b.add_test(build.test("sarajevo_o0", o0).expect_exit(67))
    b.add_test(build.test("sarajevo_o2", o2).expect_exit(67))
})");
    auto plan = yugoc(root, {"build", "--plan"});
    INFO(plan.err);
    REQUIRE(plan.ok());
    CHECK(plan.out.find("\"--std\",\"gnu11\"") != std::string::npos);
    CHECK(plan.out.find("\"--allow-file\",\"mostar_api.txt\"") != std::string::npos);
#ifdef __APPLE__
    CHECK(plan.out.find("\"-isysroot\"") != std::string::npos);
    CHECK(plan.out.find("SDKSettings.json") != std::string::npos);
#endif
    auto tests = yugoc(root, {"test"});
    INFO(tests.out);
    INFO(tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("2 passed, 0 failed, 0 skipped") != std::string::npos);
    auto again = yugoc(root, {"build", "--explain"});
    INFO(again.err);
    REQUIRE(again.ok());
    CHECK(again.err.find("mostar_system: inputs and outputs match") != std::string::npos);
    CHECK(again.err.find("mostar: inputs and outputs match") != std::string::npos);
    write(root / "mostar.h", "#include <stdint.h>\n#ifndef MOSTAR_BASE\n#error MOSTAR_BASE "
                             "comes from pkg-config\n#endif\nint32_t mostar_value(void);\n"
                             "int32_t mostar_depth(void);\n");
    auto edited = yugoc(root, {"build", "--explain"});
    INFO(edited.err);
    REQUIRE(edited.ok());
    CHECK(edited.err.find("mostar: " + std::filesystem::canonical(root / "mostar.h").string() +
                          " changed") != std::string::npos);
    CHECK(again.err.find("sarajevo_o0: inputs and outputs match") != std::string::npos);
    CHECK(again.err.find("sarajevo_o2: inputs and outputs match") != std::string::npos);
}
#ifdef __APPLE__
TEST_CASE("Yugo suites sign native test binaries with entitlements", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    if (run_process({"/usr/sbin/sysctl", "-n", "kern.hv_support"}, 10).out != "1\n") {
        SKIP("Hypervisor.framework is not available on this host");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("izmir", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "izmir.entitlements",
          "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<plist version=\"1.0\"><dict>"
          "<key>com.apple.security.hypervisor</key><true/></dict></plist>\n");
    // hv_vm_create returns HV_DENIED (not 0) to a process without the entitlement.
    write(root / "tests.yugo",
          "@extern(\"C\") unsafe func hv_vm_create(_ config: UInt) -> i32\n"
          "@extern(\"C\") unsafe func hv_vm_destroy() -> i32\n"
          "@test func smyrna() {\n"
          "    unsafe { assert(hv_vm_create(0) == 0); assert(hv_vm_destroy() == 0) }\n"
          "}\n");
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    b.add_test(build.unit_tests("signed", "tests.yugo").sign(entitlements: "izmir.entitlements")
        .frameworks(["Hypervisor"]))
    b.add_test(build.unit_tests("unsigned", "tests.yugo").frameworks(["Hypervisor"]).expect_exit(101))
})");
    auto plan = yugoc(root, {"build", "--plan"});
    INFO(plan.err);
    REQUIRE(plan.ok());
    CHECK(plan.out.find(R"("--test-entitlements","izmir.entitlements")") != std::string::npos);
    auto tests = yugoc(root, {"test"});
    INFO(tests.out);
    INFO(tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("2 passed, 0 failed, 0 skipped") != std::string::npos);
}
#endif
TEST_CASE("raw source archives are fetched explicitly and verified when vendored", "[build-cli]") {
    TempDirectory edirne;
    auto root = edirne.path() / "root";
    auto upstream = edirne.path() / "native";
    write(upstream / "ankara.c", "int ankara(void) {return 67;}\n");
    auto archive = edirne.path() / "native.tar";
    REQUIRE(run_process({"tar", "-cf", archive.string(), "-C", edirne.path().string(), "native"},
                        30, 16 << 20, {{"COPYFILE_DISABLE", "1"}})
                .ok());
    auto curl = edirne.path() / "curl";
    write(curl, "#!/usr/bin/env python3\nimport sys,shutil\nif '--version' in sys.argv: "
                "print('curl 8.0.0'); sys.exit(0)\nshutil.copyfile(" +
                    json::Value(archive.string()).dump() +
                    ",sys.argv[sys.argv.index('--output')+1])\n");
    std::filesystem::permissions(curl, std::filesystem::perms::owner_exec,
                                 std::filesystem::perm_options::add);
    write(root / "yugo.toml",
          manifest("bursa", "[source-dependencies.ankara]\nurl = "
                            "\"https://example.invalid/native.tar\"\nsha256 = \"" +
                                sha256_hex(read(archive)) + "\"\n"));
    write(root / "src/main.yugo", "func main() -> Int {return 0}\n");
    EnvironmentOverrides environment{{"YUGO_CURL", curl.string()},
                                     {"YUGO_CACHE", (edirne.path() / "cache").string()}};
    CHECK_FALSE(yugoc(root, {"metadata", "--offline"}, 240, environment).ok());
    auto fetched = yugoc(root, {"fetch"}, 240, environment);
    INFO(fetched.err);
    REQUIRE(fetched.ok());
    CHECK(yugoc(root, {"metadata", "--frozen"}, 240, environment).ok());
    auto vendored = yugoc(root, {"vendor", "--offline"}, 240, environment);
    INFO(vendored.err);
    REQUIRE(vendored.ok());
    auto file = root / "vendor/sources/ankara/ankara.c";
    SECTION("native patches leave the vendored archive pristine") {
        write(root / "edirne.patch",
              "--- a/ankara.c\n+++ b/ankara.c\n@@ -1 +1 @@\n"
              "-int ankara(void) {return 67;}\n+int ankara(void) {return 68;}\n");
        write(root / "yugo.toml", read(root / "yugo.toml") + "patches = [\"edirne.patch\"]\n");
        auto patched = yugoc(root, {"vendor", "--offline"}, 240, environment);
        INFO(patched.err);
        REQUIRE(patched.ok());
        CHECK(read(file) == read(upstream / "ankara.c"));
        CHECK(yugoc(root, {"vendor", "--verify", "--offline"}, 240, environment).ok());
        auto paths = yugoc(root, {"metadata", "--format=json", "--frozen"}, 240, environment);
        INFO(paths.err);
        REQUIRE(paths.ok());
        CHECK(paths.out.find("/patched/") != std::string::npos);
    }
    REQUIRE(std::filesystem::is_regular_file(file));
    CHECK(yugoc(root, {"vendor", "--verify", "--offline"}, 240, environment).ok());
    std::filesystem::permissions(file, std::filesystem::perms::owner_write,
                                 std::filesystem::perm_options::add);
    write(file, "int ankara(void) {return 68;}\n");
    auto tampered = yugoc(root, {"vendor", "--verify", "--offline"}, 240, environment);
    CHECK_FALSE(tampered.ok());
    CHECK(tampered.err.find("E0557") != std::string::npos);
}
TEST_CASE("scripted Yugo builds follow the compiler's dependency record", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory bitola;
    auto root = bitola.path();
    write(root / "yugo.toml", manifest("bitola", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.program("bitola", "src/main.yugo").flags(["-I", "early", "-I", "modules"])
        .install(to: "bin/bitola"))
}
)");
    write(root / "src/main.yugo", R"(import lake
import prespa
func main() -> Int { return lake.ohrid() + prespa.value() }
)");
    write(root / "src/lake/ohrid.yugo", "public func ohrid() -> Int { return 67 }\n");
    write(root / "modules/prespa.yugo", "public func value() -> Int { return 0 }\n");
    write(root / "early/README", "Modules here take precedence over modules/.\n");
    auto first = yugoc(root, {"build", "--explain"});
    INFO(first.err);
    REQUIRE(first.ok());
    CHECK(first.err.find("bitola: no previous result") != std::string::npos);
    CHECK(yugoc(root, {"run", "--build-target", "bitola"}).exit_code == 67);
    write(root / "modules/.prespa.yugo.swp", "swap");
    write(root / "src/lake/.ohrid.yugo.swp", "swap");
    auto swapped = yugoc(root, {"build", "--explain"});
    INFO(swapped.err);
    REQUIRE(swapped.ok());
    CHECK(swapped.err.find("bitola: inputs and outputs match") != std::string::npos);
    write(root / "early/prespa.yugo", "public func value() -> Int { return 1 }\n");
    auto shadowed = yugoc(root, {"build", "--explain"});
    INFO(shadowed.err);
    REQUIRE(shadowed.ok());
    CHECK(shadowed.err.find("early/prespa.yugo appeared") != std::string::npos);
    CHECK(yugoc(root, {"run", "--build-target", "bitola"}).exit_code == 68);
}
TEST_CASE("machine settings layer build options and move published products", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml",
          manifest("ohrid", "[build]\nscript = \"build.yugo\"\npublish = \"build/yugo/{profile}\"\n"
                            "[preset.lima.options]\nrunner = [\"limactl\", \"shell\"]\n"
                            "lake = \"prespa\"\n"));
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let runner = b.list_option("runner")
    let lake = b.string_option("lake", default_value: "ohrid")
    let app = b.add(build.program("app", "main.yugo").output("bin/app").publish_as("bin/\(lake)"))
    b.publish(app.directory(), at: "products")
    var show = build.test("show_\(lake)_\(runner.count())", "true")
    for i in 0..<runner.count() { show = show.label(runner[i]) }
    b.add_test(show)
})yugo");
    auto listed = [&](std::vector<std::string> arguments) {
        arguments.insert(arguments.begin(), {"test", "--list"});
        auto result = yugoc(root, arguments);
        INFO(result.err);
        CHECK(result.ok());
        return result.out;
    };
    CHECK(listed({}) == "show_ohrid_0\n");
    CHECK(listed({"--preset", "lima"}) == "show_prespa_2\n");
    CHECK(listed({"--preset", "lima", "--suite", "shell"}) == "show_prespa_2\n");
    write(root / "yugo.local.toml", "[options]\nlake = \"dojran\"\nrunner = [\"ssh\"]\n");
    CHECK(listed({"--preset", "lima"}) == "show_dojran_1\n");
    CHECK(listed({"--preset", "lima", "--option", "runner=a", "--option", "runner=b", "--option",
                  "lake=struga"}) == "show_struga_2\n");
    write(root / "yugo.local.toml", "[options]\nlake = [\"a\", \"b\"]\n");
    auto array = yugoc(root, {"build", "--plan"});
    CHECK(array.exit_code == 1);
    CHECK(array.err.find("yugo.local.toml:2:1: error[E0560]: build option 'lake' takes one "
                         "value") != std::string::npos);
    write(root / "yugo.local.toml", "[options]\nlakes = \"a\"\n");
    auto unknown = yugoc(root, {"build", "--plan"});
    CHECK(unknown.exit_code == 1);
    CHECK(unknown.err.find("yugo.local.toml:2:1: error[E0560]: unknown build option 'lakes'") !=
          std::string::npos);
    write(root / "yugo.local.toml", "[optons]\n");
    CHECK(yugoc(root, {"build", "--plan"}).err.find("E0510") != std::string::npos);
    std::filesystem::remove(root / "yugo.local.toml");
    write(root / "build/debug/ohrid", "built by CMake");
    REQUIRE(yugoc(root, {"build"}).ok());
    CHECK(run_process({(root / "build/yugo/debug/bin/ohrid").string()}, 30).exit_code == 67);
    CHECK(run_process({(root / "build/yugo/debug/products/app").string()}, 30).exit_code == 67);
    CHECK(read(root / "build/debug/ohrid") == "built by CMake");
    write(root / "yugo.local.toml", "[build]\npublish = \"build/{target}-{profile}\"\n");
    REQUIRE(yugoc(root, {"build"}).ok());
    bool found = false;
    for (const auto& entry : std::filesystem::directory_iterator(root / "build")) {
        auto name = entry.path().filename().string();
        if (name.ends_with("-debug")) {
            found = std::filesystem::is_symlink(entry.path() / "bin/ohrid");
        }
    }
    CHECK(found);
    write(root / "yugo.local.toml", "[build]\npublish = \"../outside\"\n");
    auto escaping = yugoc(root, {"build"});
    CHECK(escaping.exit_code == 1);
    CHECK(escaping.err.find("E0511") != std::string::npos);
    REQUIRE(yugoc(root, {"clean"}).ok());
    CHECK(std::filesystem::exists(root / "yugo.local.toml"));
}
TEST_CASE("optional toolchains are inputs only of the actions that name them", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("kente_user", "[build]\nscript = \"build.yugo\"\n"
                                                     "[toolchain.kente]\noptional = true\n"));
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let force = b.bool_option("force", default_value: false)
    let kente = b.toolchain("kente")
    let _ = b.add(build.write("plain", "plain.txt", "67"))
    if kente.available || force {
        let _ = b.add(build.command("probe", "/bin/cp").arg("\(kente)/bin/tool").output_arg("tool"))
        b.add_test(build.test("kente_check", "/bin/test").args(["-f"]).arg("\(kente)/bin/tool"))
    }
    if kente.available {
        // The snapshot's digest, and files below it, for identities a product embeds.
        let tools = b.glob_in(b.parameter("toolchain:kente"), "bin/*")
        b.add_test(build.test("kente_identity_\(tools.count())", "/bin/test").arg(kente.digest()).arg("=")
            .arg(b.parameter("toolchain-digest:kente")).args(["-a", "-f"]).arg(tools[0]))
    }
})yugo");
    auto absent = yugoc(root, {"test", "--list"});
    INFO(absent.err);
    REQUIRE(absent.ok());
    CHECK(absent.out.empty());
    auto forced = yugoc(root, {"build", "--option", "force=true"});
    CHECK(forced.exit_code == 1);
    CHECK(forced.err.find("error[E0565]: action 'probe' uses toolchain 'kente', which is optional "
                          "and not configured on this machine") != std::string::npos);
    auto snapshot = root / "elsewhere/kente-snapshot";
    auto pin = [&](std::string_view tool) {
        write(snapshot / "bin/tool", tool);
        write(snapshot / "snapshot.json",
              "{\"sha256\":{\"bin/tool\":\"" + sha256_hex(tool) + "\"}}");
    };
    pin("kente 1");
    write(root / "yugo.local.toml", "[toolchain.kente]\npath = \"elsewhere/kente-snapshot\"\n");
    auto listed = yugoc(root, {"test", "--list"});
    CHECK(listed.out == "kente_check\nkente_identity_1\n");
    auto first = yugoc(root, {"build"});
    INFO(first.err);
    REQUIRE(first.ok());
    CHECK(first.out.find("2 executed") != std::string::npos);
    pin("kente 2");
    auto second = yugoc(root, {"build", "--explain"});
    INFO(second.out + second.err);
    REQUIRE(second.ok());
    CHECK(second.out.find("1 executed, 1 reused") != std::string::npos);
    REQUIRE(yugoc(root, {"test"}).ok());
    write(snapshot / "bin/tool", "tampered");
    auto changed = yugoc(root, {"build"});
    CHECK(changed.exit_code == 1);
    CHECK(changed.err.find("changed pinned input: bin/tool") != std::string::npos);
    pin("kente 3");
    write(root / "yugo.local.toml", "[toolchain.kente]\npath = \"elsewhere/kente-snapshot\"\n"
                                    "snapshot-sha256 = \"" +
                                        std::string(64, '0') + "\"\n");
    auto mismatch = yugoc(root, {"build"});
    CHECK(mismatch.exit_code == 1);
    CHECK(mismatch.err.find("toolchain snapshot identity mismatch") != std::string::npos);
    write(root / "yugo.local.toml", "[toolchain.ohrid]\npath = \"x\"\n");
    auto undeclared = yugoc(root, {"build"});
    CHECK(undeclared.err.find("yugo.local.toml:1:12: error[E0565]: yugo.local.toml sets "
                              "toolchain 'ohrid', which yugo.toml does not declare") !=
          std::string::npos);
}
TEST_CASE("live plans ignore unused optional snapshots and verify every requested one",
          "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    const std::string script = "[build]\nscript = \"build.yugo\"\n";
    const std::string pin = "{\"files\":{\"bin/tool\":\"" + sha256_hex("67") + "\"}}";
    write(root / "varna/snapshot.json", pin);
    write(root / "varna/bin/tool", "67");
    write(root / "yugo.toml", manifest("edirne", script + "[toolchain.varna]\noptional = true\n"));
    write(root / "yugo.local.toml",
          "[options]\ntoolchain-mode = \"snapshot\"\n[toolchain.varna]\npath = \"varna\"\n"
          "snapshot-sha256 = \"" +
              sha256_hex(pin) + "\"\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let mode = b.string_option("toolchain-mode", default_value: "live")
    if mode.equals(build.text_of("snapshot")) {
        if !b.toolchain("varna").available { b.error("missing varna") }
    } else if mode.equals(build.text_of("path")) {
        _ = b.parameter("toolchain:varna")
    } else if mode.equals(build.text_of("digest")) {
        _ = b.parameter("toolchain-digest:varna")
    } else if mode.equals(build.text_of("token")) {
        b.add_test(build.test("plovdiv", "/bin/test").args(["-f", "{toolchain:varna}/bin/tool"]))
    } else if mode.equals(build.text_of("identity")) {
        _ = b.add(build.command("sofia", "/bin/test").args(["-n", "{toolchain-digest:varna}"]))
    }
    _ = b.add(build.write("edirne", "result.txt", "67"))
}
)yugo");
    REQUIRE(yugoc(root, {"build", "--list"}).ok());
    write(root / "varna/bin/tool", "changed");
    const auto live = "toolchain-mode=live";
    REQUIRE(yugoc(root, {"build", "--option", live}).ok());
    REQUIRE(yugoc(root, {"build", "--list", "--option", live}).ok());
    REQUIRE(yugoc(root, {"test", "--list", "--option", live}).ok());
    for (const auto* mode : {"snapshot", "path", "digest", "token", "identity"}) {
        CAPTURE(mode);
        auto result =
            yugoc(root, {"build", "--plan", "--option", std::string("toolchain-mode=") + mode});
        CHECK(result.exit_code == 1);
        CHECK(result.err.find("error[E0565]: changed pinned input: bin/tool") != std::string::npos);
    }
    write(root / "varna/snapshot.json", "broken");
    REQUIRE(yugoc(root, {"build", "--plan", "--option", live}).ok());
    CHECK(yugoc(root, {"build"}).err.find("snapshot identity mismatch") != std::string::npos);

    // A required toolchain is verified even when the script never looks it up.
    write(root / "yugo.toml", manifest("edirne", script +
                                                     "[toolchain.varna]\npath = \"varna\"\n"
                                                     "snapshot-sha256 = \"" +
                                                     sha256_hex(pin) + "\"\n"));
    auto required = yugoc(root, {"build", "--list", "--option", live});
    CHECK(required.exit_code == 1);
    CHECK(required.err.find("error[E0565]: toolchain snapshot identity mismatch") !=
          std::string::npos);
}
TEST_CASE("planners glob files, find programs and check paths", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("vardar", "[build]\nscript = \"build.yugo\"\n"));
    for (const auto* name :
         {"shaders/b.shader_test", "shaders/a.shader_test", "shaders/deep/skopje/c.shader_test",
          "shaders/deep/notes.txt", "shaders/.hidden/d.shader_test", "shaders/.e.shader_test"}) {
        write(root / name, "67");
    }
    write(root / "build.yugo", R"yugo(import build
import text
func length(_ path: Optional<text.String>) -> Int {
    return switch path { case .some(let p): p.byte_count(); case .none: 0 }
}
func plan(_ b: inout build.Builder) {
    let found = b.glob("shaders/**/*.shader_test")
    for i in 0..<found.count() {
        b.add_test(build.test("shader_\(i)", "/bin/test").args(["-f"]).arg(found[i]).label(found[i]))
    }
    let top = b.glob("shaders/?.shader_test")
    let sh = length(b.find_program("sh"))
    let missing = length(b.find_program("no-such-tool-67"))
    let hinted = length(b.find_program_in("sh", hints: ["/no/such/dir", "/bin"]))
    b.add_test(build.test("facts_\(top.count())_\(sh > 0)_\(missing)_\(hinted)_\(b.exists("shaders/a.shader_test"))_\(b.exists("nope"))",
        "/usr/bin/true"))
})yugo");
    auto listed = yugoc(root, {"test", "--list"});
    INFO(listed.err);
    REQUIRE(listed.ok());
    CHECK(listed.out == "shader_0\nshader_1\nshader_2\nfacts_2_true_0_7_true_false\n");
    auto deep = yugoc(root, {"test", "--suite", "shaders/deep/skopje/c.shader_test"});
    INFO(deep.out + deep.err);
    CHECK(deep.ok());
    CHECK(deep.out.find("shader_2: passed") != std::string::npos);
    write(root / "shaders/deep/ohrid.shader_test", "67");
    CHECK(yugoc(root, {"test", "--list"}).out.find("shader_3\n") != std::string::npos);
}
TEST_CASE("pkg-config discovery is cached on the files it resolved and feeds templates",
          "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    if (!run_process({"pkg-config", "--version"}, 10).ok()) {
        SKIP("pkg-config not available");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("struga", "[build]\nscript = \"build.yugo\"\n"));
    auto pc = [&](std::string_view directory, std::string_view version) {
        write(root / directory / "struga.pc",
              "prefix=" + root.string() +
                  "\nlibdir=${prefix}/lib\nName: struga\n"
                  "Description: Balkan fixture\nVersion: " +
                  std::string(version) + "\nLibs: -L${libdir} -lstruga\nCflags: -DSTRUGA=67\n");
    };
    pc("pc", "0.67");
    write(root / "lib/libstruga.a", "archive 1");
    write(root / "codec.yugo.in", "public let library = \"@libdir@/libstruga.a\"\n"
                                  "public let version = \"@VERSION@\"\n"
                                  "public let archive = \"@ARCHIVE@\"\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let found = b.add(build.pkg_config("struga_system", package: "struga").minimum("0.5")
        .search_paths(["pc-override", "pc"]).variables(["libdir"]))
    let _ = b.add(build.template("codec", from: "codec.yugo.in", to: "codec.yugo").values_from(found.output(3))
        .define("VERSION", "\(67)").define("ARCHIVE", "@libdir@/libstruga.a"))
})yugo");
    auto first = yugoc(root, {"build"});
    INFO(first.out + first.err);
    REQUIRE(first.ok());
    auto generated = [&] {
        for (const auto& entry : std::filesystem::recursive_directory_iterator(root / "build")) {
            if (entry.path().filename() == "codec.yugo") {
                return read(entry.path());
            }
        }
        return std::string();
    };
    CHECK(generated() == "public let library = \"" + root.string() +
                             "/lib/libstruga.a\"\npublic let version = \"67\"\n"
                             "public let archive = \"" +
                             root.string() + "/lib/libstruga.a\"\n");
    auto cached = yugoc(root, {"build", "--explain"});
    INFO(cached.out + cached.err);
    REQUIRE(cached.ok());
    CHECK(cached.err.find("struga_system: inputs and outputs match") != std::string::npos);
    write(root / "lib/libstruga.a", "archive 2");
    auto relinked = yugoc(root, {"build", "--explain"});
    INFO(relinked.out + relinked.err);
    CHECK(relinked.err.find("struga_system: " + (root / "lib/libstruga.a").string() + " changed") !=
          std::string::npos);
    pc("pc", "0.68");
    auto edited = yugoc(root, {"build", "--explain"});
    INFO(edited.out + edited.err);
    // pkg-config names the directory canonically (macOS's /var is /private/var).
    CHECK(edited.err.find(
              "struga_system: " + std::filesystem::canonical(root / "pc/struga.pc").string() +
              " changed") != std::string::npos);
    pc("pc-override", "0.69");
    auto shadowed = yugoc(root, {"build", "--explain"});
    INFO(shadowed.out + shadowed.err);
    CHECK(shadowed.err.find((root / "pc-override/struga.pc").string() + " appeared") !=
          std::string::npos);
    write(root / "codec.yugo.in", "public let library = \"@libdir@\"\n@MISSING@\n");
    auto missing = yugoc(root, {"build"});
    CHECK(missing.exit_code == 1);
    CHECK(missing.err.find("codec.yugo.in:2: @MISSING@ has no value") != std::string::npos);
}
TEST_CASE("suites take builder defaults, opt in, expect failure and come from listers",
          "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("vardar", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "listed.json",
          R"([{"name":"skopje","arguments":["/bin/sh","-c","test $VARDAR = 67"],"labels":["one"]},
              {"name":"veles","arguments":["/bin/sh","-c","exit 3"],"expect-failure":true},
              {"name":"demir","arguments":["/bin/sh","-c","exit 0"],"expect-failure":true,
               "labels":["inverted"]}])");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    b.defaults(build.test_defaults().timeout(seconds: 1500).env("VARDAR", "67"))
    let lister = b.add(build.copy("lister").file("listed.json", to: "suites.json"))
    b.discover_tests(lister, output: 0, prefix: "vkd3d/", defaults: build.test_defaults().label("vkd3d"))
    b.add_test(build.test("os_boot", "/usr/bin/true").manual().label("os"))
    b.add_test(build.test("ohrid", "/bin/sh").args(["-c", "test $VARDAR = 67"]).timeout(seconds: 5))
})yugo");
    auto listed = yugoc(root, {"test", "--list"});
    INFO(listed.err);
    REQUIRE(listed.ok());
    CHECK(listed.out == "ohrid\nvkd3d/skopje\nvkd3d/veles\nvkd3d/demir\n");
    CHECK(yugoc(root, {"test", "--list", "--suite", "os"}).out == "os_boot\n");
    CHECK(yugoc(root, {"test", "--list", "--suite", "vkd3d"}).out ==
          "vkd3d/skopje\nvkd3d/veles\nvkd3d/demir\n");
    CHECK(yugoc(root, {"test", "--list", "--suite", "one"}).out == "vkd3d/skopje\n");
    auto run = yugoc(root, {"test", "--exclude", "inverted"});
    INFO(run.out + run.err);
    CHECK(run.ok());
    CHECK(run.out.find("3 passed, 0 failed, 0 skipped") != std::string::npos);
    auto inverted = yugoc(root, {"test", "--suite", "inverted"});
    CHECK(inverted.exit_code != 0);
    CHECK(inverted.out.find("vkd3d/demir: failed") != std::string::npos);
    auto opted = yugoc(root, {"test", "--suite", "os_boot"});
    CHECK(opted.ok());
    auto plan = json::parse(yugoc(root, {"build", "--plan"}).out);
    REQUIRE(plan.value);
    std::map<std::string, int64_t> timeouts;
    for (const auto& suite : plan.value->find("tests")->items()) {
        timeouts[std::string(suite.string_field("name").value_or(""))] =
            suite.integer_field("timeout-ms").value_or(0);
    }
    CHECK(timeouts["os_boot"] == 1500000);
    CHECK(timeouts["ohrid"] == 5000);
    write(root / "listed.json", "{\"name\": \"not-an-array\"}");
    auto malformed = yugoc(root, {"test", "--list"});
    CHECK(malformed.exit_code == 1);
    CHECK(malformed.err.find("error[E0563]: 'lister' did not write a JSON array of suites") !=
          std::string::npos);
    write(root / "listed.json", R"([{"name":"x","arguments":["/usr/bin/true"]},
                                     {"name":"x","arguments":["/usr/bin/true"]}])");
    auto duplicate = yugoc(root, {"test", "--list"});
    CHECK(duplicate.exit_code == 1);
    CHECK(duplicate.err.find("duplicate or empty test suite 'vkd3d/x'") != std::string::npos);
}
TEST_CASE("native links split their sources, link directly and keep cross actions apart",
          "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("bitola", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "main.c", "int bitola_value(void);\nint main(void) { return bitola_value(); }\n");
    write(root / "value.c", "int bitola_value(void) { return 67; }\n");
    write(root / "start.c", "void _start(void) { for (;;) {} }\n");
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    auto clang = std::string("/opt/homebrew/opt/llvm@22/bin/clang");
    bool cross = std::filesystem::exists(clang) && run_process({"ld.lld", "--version"}, 10).ok();
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let clang = b.string_option("clang", default_value: "")
    let levels = [0, 2]
    for i in 0..<2 {
        let program = b.add(build.native_program("bitola_o\(levels[i])").sources(["main.c", "value.c"])
            .output("bitola").optimization(levels[i]))
        b.add_test(build.test("bitola_o\(levels[i])", program).expect_exit(67))
    }
    if clang.byte_count() > 0 {
        let _ = b.add(build.native_program("freestanding").source("start.c").target("arm64-linux")
            .deployment_target("14.0").compiler(clang).flags(["-ffreestanding", "-fno-stack-protector"])
            .linker("ld.lld").entry("_start").link_flags(["-static", "--no-dynamic-linker"]).publish())
    }
    let _ = b.add(build.program("ohrid", "main.yugo").deployment_target("15.0"))
})yugo");
    std::vector<std::string> arguments{"build"};
    if (cross) {
        arguments.insert(arguments.end(), {"--option", "clang=" + clang});
    }
    auto plan = yugoc(root, {"build", "--plan"});
    REQUIRE(plan.ok());
    CHECK(plan.out.find("\"name\":\"bitola_o0/1\"") != std::string::npos);
    CHECK(plan.out.find("\"-O0\",\"-g\"") != std::string::npos);
    auto tests = yugoc(root, {"test"});
    INFO(tests.out + tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("2 passed, 0 failed, 0 skipped") != std::string::npos);
    auto built = yugoc(root, arguments);
    INFO(built.out + built.err);
    REQUIRE(built.ok());
#ifdef __APPLE__
    std::string error;
    for (const auto& entry : std::filesystem::recursive_directory_iterator(root / "build/.yugo")) {
        if (entry.path().filename() == "ohrid" && entry.is_regular_file()) {
            auto inspected = run_process({"otool", "-l", entry.path().string()}, 30);
            CHECK(inspected.out.find("minos 15.0") != std::string::npos);
        }
    }
#endif
    if (!cross) {
        return;
    }
    auto cross_plan = yugoc(root, {"build", "--plan", "--option", "clang=" + clang});
    auto parsed = json::parse(cross_plan.out);
    REQUIRE(parsed.value);
    for (const auto& action : parsed.value->find("actions")->items()) {
        auto name = std::string(action.string_field("name").value_or(""));
        if (name.starts_with("freestanding")) {
            CHECK(action.find("arguments")->dump().find("-isysroot") == std::string::npos);
            CHECK(action.find("arguments")->dump().find("-mmacosx-version-min") ==
                  std::string::npos);
        }
        if (name == "freestanding") {
            CHECK(action.find("arguments")->items().front().string() == "ld.lld");
        }
    }
    auto published = root / "build/aarch64-unknown-linux-gnu/debug/freestanding";
    REQUIRE(std::filesystem::exists(published));
    CHECK(read(published).substr(0, 4) == "\x7f"
                                          "ELF");
}
TEST_CASE("an unknown native link driver is refused", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("prilep", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.native_program("prilep").source("main.c").setting("link-driver", "gold"))
})yugo");
    auto refused = yugoc(root, {"build", "--plan"});
    CHECK(refused.exit_code == 1);
    CHECK(refused.err.find("error[E0561]: link-driver must be") != std::string::npos);
}
TEST_CASE("scripted Yugo targets name module directories with aliases", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("kente_probe", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "frontends/vulkan/typed/typed.yugo", "public func depth() -> Int { return 60 }\n");
    write(root / "frontends/vulkan/typed/icd/icd.yugo",
          "public func extra() -> Int { return 7 }\n");
    write(root / "src/kente/kente.yugo", "public func base() -> Int { return 0 }\n");
    write(root / "apps/main.yugo", "import kente_vulkan\nimport kente_vulkan.icd\n"
                                   "func main() -> Int { return kente_vulkan.depth() + "
                                   "icd.extra() }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let app = b.add(build.program("probe", "apps/main.yugo").module_roots(["kente_vulkan=frontends/vulkan/typed"]))
    b.add_test(build.test("probe", app).expect_exit(67))
})yugo");
    auto tests = yugoc(root, {"test"});
    INFO(tests.out + tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("1 passed") != std::string::npos);
    write(root / "frontends/vulkan/typed/icd/icd.yugo",
          "public func extra() -> Int { return 8 }\n");
    auto edited = yugoc(root, {"build", "--explain"});
    INFO(edited.out + edited.err);
    CHECK(edited.err.find("frontends/vulkan/typed/icd/icd.yugo changed") != std::string::npos);
    write(root / "src/kente_vulkan/own.yugo", "public func own() -> Int { return 67 }\n");
    auto taken = yugoc(root, {"build"});
    CHECK(taken.exit_code == 1);
    CHECK(taken.err.find("names a module package 'kente_probe' already has") != std::string::npos);
}
TEST_CASE("upstream builds hold job slots, keep CMake trees and run autotools", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    if (!run_process({"make", "--version"}, 10).ok()) {
        SKIP("make not available");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("vkd3d_probe", "[build]\nscript = \"build.yugo\"\n"));
    auto lock = (root / "one-at-a-time").string();
    write(root / "tools/cmake",
          "#!/bin/sh\ncase \"$1\" in\n--build) exit 0;;\n"
          "--install) mkdir -p \"$4/lib/cmake\" \"$4/share/registry\" && echo built > "
          "\"$4/lib/libspirv.a\" && echo targets > \"$4/lib/cmake/SpirvTargets.cmake\" && "
          "chmod 555 \"$4/share/registry\"; echo installing spirv; exit 0;;\n"
          "*) echo configuring spirv; mkdir '" +
              lock + "' || exit 3; sleep 1; rmdir '" + lock + "';;\nesac\n");
    std::filesystem::permissions(root / "tools/cmake", std::filesystem::perms::owner_all);
    write(root / "upstream/spirv/CMakeLists.txt", "project(spirv C)\n");
    write(root / "upstream/bison/configure",
          "#!/bin/sh\nprefix=\nfor a in \"$@\"; do case \"$a\" in --prefix=*) "
          "prefix=\"${a#--prefix=}\";; esac; done\n"
          "touch conftest.file && if [ generated.h -nt conftest.file ]; then echo 'newly created "
          "file is older than distributed files'; exit 1; fi\n"
          "echo configured >> config.status.in\n"
          "printf 'all: tool\\ntool: generated.h\\n\\tcp generated.h tool\\n"
          "generated.h: generated.in\\n\\tfalse\\n"
          "install: all\\n\\tmkdir -p $(DESTDIR)%s/bin\\n\\tcp tool $(DESTDIR)%s/bin/bison\\n' "
          "\"$prefix\" \"$prefix\" > Makefile\n");
    std::filesystem::permissions(root / "upstream/bison/configure",
                                 std::filesystem::perms::owner_all);
    write(root / "upstream/bison/generated.in", "input\n");
    write(root / "upstream/bison/config.status.in", "distributed\n");
    std::filesystem::permissions(root / "upstream/bison/config.status.in",
                                 std::filesystem::perms::owner_read);
    write(root / "upstream/bison/generated.h", "#define BISON 67\n");
    auto now = std::filesystem::file_time_type::clock::now();
    std::filesystem::last_write_time(root / "upstream/bison/generated.h",
                                     now - std::chrono::hours(2));
    std::filesystem::last_write_time(root / "upstream/bison/generated.in",
                                     now - std::chrono::hours(1));
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let touch = b.bool_option("touch", default_value: true)
    let level = b.string_option("level", default_value: "1")
    let _ = b.add(build.cmake("spirv", "upstream/spirv").output("lib/libspirv.a").tool("{root}/tools/cmake")
        .jobs(2).configure_arg("-DLEVEL=\(level)"))
    let _ = b.add(build.command("other", "/bin/sh").arg("-c")
        .arg("mkdir '{root}/one-at-a-time' || exit 4; sleep 1; rmdir '{root}/one-at-a-time'; touch {out}/done")
        .output("done").uncached())
    var bison = build.autotools("bison", "upstream/bison").output("bin/bison").jobs(2)
    if touch { bison = bison.touch(["generated.in", "generated.h"]) }
    let _ = b.add(bison)
})yugo");
    auto first = yugoc(root, {"build", "--jobs", "2"});
    INFO(first.out + first.err);
    REQUIRE(first.ok());
    std::filesystem::path work;
    for (const auto& entry : std::filesystem::recursive_directory_iterator(root / "build/.yugo")) {
        if (entry.path().filename() == "cmake" && entry.path().parent_path().filename() == "work") {
            work = entry.path();
        }
        if (entry.path().filename() == "bison" && entry.is_regular_file()) {
            CHECK(read(entry.path()) == "#define BISON 67\n");
        }
    }
    REQUIRE_FALSE(work.empty());
    CHECK(std::filesystem::exists(work.parent_path().parent_path() /
                                  "out/lib/cmake/SpirvTargets.cmake"));
    CHECK(read(work.parent_path() / "cmake.log").find("configuring spirv") != std::string::npos);
    CHECK(first.out.find("configuring spirv") == std::string::npos);
    write(work / "kept", "67");
    auto second = yugoc(root, {"build", "--jobs", "2", "--option", "level=2"});
    INFO(second.out + second.err);
    REQUIRE(second.ok());
    CHECK(read(work / "kept") == "67");
    // The copied tree keeps upstream modification times: without the touch order, make
    // tries to regenerate generated.h.
    auto untouched = yugoc(root, {"build", "--option", "touch=false"});
    CHECK(untouched.exit_code == 1);
    CHECK(untouched.err.find("build target 'bison' failed") != std::string::npos);
    CHECK(untouched.err.find("(full log: ") != std::string::npos);
    auto cleaned = yugoc(root, {"clean"});
    INFO(cleaned.err);
    CHECK(cleaned.ok());
    CHECK_FALSE(std::filesystem::exists(root / "build/.yugo"));
}
TEST_CASE("install takes directories by pattern and programs with their mode", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("kente_package", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "src/kente/kente.yugo", "public func depth() -> Int { return 67 }\n");
    write(root / "src/kente/notes.md", "not installed\n");
    write(root / "src/kente/icd/icd.yugo", "public func icd() -> Int { return 67 }\n");
    write(root / "include/kente.h", "int kente(void);\n");
    write(root / "include/vulkan_dev.h", "int private_header(void);\n");
    write(root / "tools/kente-worker", "#!/bin/sh\nexit 67\n");
    std::filesystem::permissions(root / "tools/kente-worker",
                                 std::filesystem::perms::owner_read |
                                     std::filesystem::perms::owner_write);
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    b.install_files(build.files("src/kente").only(["*.yugo"]), to: "share/kente/src")
    b.install_files(build.files("include").only(["*.h"]).except(["vulkan_dev.h"]), to: "include")
    b.install_program("tools/kente-worker", to: "libexec/kente-worker")
    let _ = b.add(build.program("kente_demo", "main.yugo").output("kente-demo").install(to: "bin/kente-demo"))
})yugo");
    auto prefix = root / "installed";
    auto installed = yugoc(root, {"install", "--prefix", prefix.string()});
    INFO(installed.out + installed.err);
    REQUIRE(installed.ok());
    CHECK(std::filesystem::exists(prefix / "share/kente/src/kente.yugo"));
    CHECK(std::filesystem::exists(prefix / "share/kente/src/icd/icd.yugo"));
    CHECK_FALSE(std::filesystem::exists(prefix / "share/kente/src/notes.md"));
    CHECK(std::filesystem::exists(prefix / "include/kente.h"));
    CHECK_FALSE(std::filesystem::exists(prefix / "include/vulkan_dev.h"));
    auto mode = std::filesystem::status(prefix / "libexec/kente-worker").permissions();
    CHECK((mode & std::filesystem::perms::owner_exec) != std::filesystem::perms::none);
    CHECK((mode & std::filesystem::perms::others_exec) != std::filesystem::perms::none);
    CHECK(run_process({(prefix / "libexec/kente-worker").string()}, 30).exit_code == 67);
    CHECK(run_process({(prefix / "bin/kente-demo").string()}, 30).exit_code == 67);
    CHECK(yugoc(root, {"install", "--prefix", prefix.string()}).ok());
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    b.install_files(build.files("main.yugo").only(["*.yugo"]), to: "share")
})yugo");
    auto refused = yugoc(root, {"install", "--prefix", (root / "other").string()});
    CHECK(refused.exit_code == 1);
    CHECK(refused.err.find("install patterns need a directory") != std::string::npos);
}
TEST_CASE("programs beside a library's root module import the package by name", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml",
          manifest("ohrid", "kind = \"library\"\n[build]\nscript = \"build.yugo\"\n"));
    write(root / "src/lake.yugo",
          "import depth\npublic func lake() -> Int { return 60 + depth.extra() }\n");
    write(root / "src/depth/depth.yugo", "public func extra() -> Int { return 7 }\n");
    write(root / "app/main.yugo", "import ohrid\nfunc main() -> Int { return ohrid.lake() }\n");
    write(root / "app/main.c", "int main(void) { return 0; }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let app = b.add(build.program("struga", "app/main.yugo"))
    b.add_test(build.test("struga", app).expect_exit(67))
    let _ = b.add(build.native_object("flags_object", "app/main.c").output("main.o").flag("-O1")
        .flags(["-Wall", "-fno-rtti"]).manual())
})yugo");
    auto tests = yugoc(root, {"test"});
    INFO(tests.out + tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("1 passed") != std::string::npos);
    auto plan = yugoc(root, {"build", "--plan"});
    CHECK(plan.out.find(R"("-O1","-Wall","-fno-rtti")") != std::string::npos);
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.program("struga", "app/main.yugo").module_roots(["ohrid=src"]))
})yugo");
    auto taken = yugoc(root, {"build"});
    CHECK(taken.exit_code == 1);
    CHECK(taken.err.find("-I ohrid=src names a module package 'ohrid' already has") !=
          std::string::npos);
}
TEST_CASE("build scripts import the modules [build] script-modules names", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml",
          manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"
                            "script-modules = [\"harness=tests/build\", \"buildscripts\"]\n"));
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "tests/other_program.yugo", "func main() -> Int { return 1 }\n");
    write(root / "tests/build/harness.yugo", R"yugo(import build
public struct Products { public let app: build.Target }
public func register(_ b: inout build.Builder, _ products: borrowing Products) {
    b.add_test(build.test("harness_run", products.app).expect_exit(67))
}
)yugo");
    write(root / "buildscripts/naming/naming.yugo",
          "public func suite_prefix() -> StaticString { return \"struga\" }\n");
    write(root / "build.yugo", R"yugo(import build
import harness
import naming
func plan(_ b: inout build.Builder) {
    let app = b.add(build.program("ohrid", "main.yugo"))
    harness.register(&b, harness.Products(app: app))
    b.add_test(build.test("\(naming.suite_prefix())_direct", "/usr/bin/true"))
})yugo");
    std::filesystem::create_directories(root / "build/debug/objects");
    for (int i = 0; i < 16500; ++i) {
        std::ofstream(root / "build/debug/objects" / ("vardar_" + std::to_string(i) + ".o"));
    }
    auto tests = yugoc(root, {"test"});
    INFO(tests.out + tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("2 passed, 0 failed, 0 skipped") != std::string::npos);
    write(root / "tests/build/harness.yugo", R"yugo(import build
public struct Products { public let app: build.Target }
public func register(_ b: inout build.Builder, _ products: borrowing Products) {
    b.add_test(build.test("harness_renamed", products.app).expect_exit(67))
}
)yugo");
    auto listed = yugoc(root, {"test", "--list"});
    INFO(listed.err);
    CHECK(listed.out == "harness_renamed\nstruga_direct\n");
    write(root / "helpers.yugo", "public func helper() -> Int { return 67 }\n");
    write(root / "build.yugo", "import build\nimport helpers\nfunc plan(_ b: inout "
                               "build.Builder) {}\n");
    auto unlisted = yugoc(root, {"build", "--plan"});
    CHECK(unlisted.exit_code == 1);
    CHECK(unlisted.err.find("error[E0240]: cannot import 'helpers'") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"
                                                "script-modules = [\"harness=../tests\"]\n"));
    auto escaping = yugoc(root, {"build", "--plan"});
    CHECK(escaping.exit_code == 1);
    CHECK(escaping.err.find("error[E0511]: build.script-modules entries are package-relative") !=
          std::string::npos);
}
TEST_CASE("build scripts take defaults, describe targets and report their own mistakes",
          "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("skopje", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let mode = b.choice_option("mode", default_value: "fast", choices: ["fast", "safe"])
    b.defaults(build.program_defaults().flags(["-g"]).optimization(1))
    let skopje = b.add(build.program("skopje", "main.yugo")
        .description("the city's program")
        .publish_as("bin/skopje"))
    let _ = b.add(build.write("vardar_notes", "notes.txt", "67").manual())
    // A suite runs the published product, as a CMake test runs the installed tree.
    b.add_test(build.test("vardar_run", skopje.published())
        .expect_exit(67)
        .description("runs the \(mode) product where it is published"))
    if b.bool_option("strict", default_value: false) {
        b.error("strict builds need a release profile")
    }
})yugo");
    auto plan = yugoc(root, {"build", "--plan"});
    INFO(plan.err);
    REQUIRE(plan.ok());
    auto graph = json::parse(plan.out);
    REQUIRE(graph.value);
    const auto& program = graph.value->find("actions")->items()[0];
    CHECK(program.string_field("name") == "skopje");
    CHECK(program.string_field("optimization") == "1");
    CHECK(plan.out.find("\"flags\":[\"-g\"]") != std::string::npos);
    auto targets = yugoc(root, {"build", "--list"});
    CHECK(targets.out == "skopje  the city's program\nvardar_notes (manual)\n");
    auto suites = yugoc(root, {"test", "--list"});
    CHECK(suites.out == "vardar_run  runs the fast product where it is published\n");
    auto tests = yugoc(root, {"test"});
    INFO(tests.out + tests.err);
    REQUIRE(tests.ok());
    CHECK(tests.out.find("1 passed, 0 failed, 0 skipped") != std::string::npos);
    CHECK(std::filesystem::is_symlink(root / "build/debug/bin/skopje"));
    auto choice = yugoc(root, {"build", "--plan", "--option", "mode=slow"});
    CHECK(choice.exit_code == 1);
    CHECK(choice.err.find("error[E0560]: build option 'mode' is one of fast, safe, not 'slow'") !=
          std::string::npos);
    auto strict = yugoc(root, {"build", "--plan", "--option", "strict=true"});
    CHECK(strict.exit_code == 1);
    CHECK(strict.err.find("error[E0560]: strict builds need a release profile") !=
          std::string::npos);
    auto boolean = yugoc(root, {"build", "--plan", "--option", "strict=yes"});
    CHECK(boolean.exit_code == 1);
    CHECK(boolean.err.find("build option 'strict' must be true or false, not 'yes'") !=
          std::string::npos);
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.program("skopje", "main.yugo").setting("optimisation", "2"))
    let _ = b.add(build.command("ohrid", "/bin/cp").arg("{toolchian:kente}/tool").output_arg("tool"))
})yugo");
    auto typo = yugoc(root, {"build", "--plan"});
    CHECK(typo.exit_code == 1);
    CHECK(typo.err.find("error[E0561]: unknown property 'optimisation' for yugo-executable "
                        "'skopje'") != std::string::npos);
    CHECK(typo.err.find("did you mean 'optimization'?") != std::string::npos);
    CHECK(typo.err.find("warning[W0506]") != std::string::npos);
    write(root / "build.yugo", "import build\nfunc main() -> Int {\n    var b = build.builder()\n"
                               "    return b.finish()\n}\n");
    auto old = yugoc(root, {"build", "--plan"});
    CHECK(old.exit_code == 1);
    CHECK(old.err.find("error[E0560]: ") != std::string::npos);
    CHECK(old.err.find("defines main; a build script defines plan(_ b: inout build.Builder) "
                       "instead") != std::string::npos);
    CHECK(old.err.find("rename `func main() -> Int` to `func plan(_ b: inout build.Builder)`") !=
          std::string::npos);
    auto planned = [&](const std::string& script) {
        write(root / "build.yugo", "import build\n" + script);
        auto result = yugoc(root, {"build", "--plan"});
        CHECK(result.exit_code == 1);
        CHECK(result.err.find("planner-main") == std::string::npos);
        return result.err;
    };
    CHECK(planned("func plann(_ b: inout build.Builder) {}\n")
              .find("error[E0560]: build.yugo does not define plan") != std::string::npos);
    CHECK(planned("func plan(b: build.Builder) {}\n")
              .find("build.yugo:2: plan is declared as `func plan(b: build.Builder)`") !=
          std::string::npos);
    CHECK(planned("private func plan(_ b: inout build.Builder) {}\n")
              .find("build.yugo:2: plan is private") != std::string::npos);
    CHECK(planned("func plan(_ ohrid: inout build.Builder) -> Int {\n    return 67\n}\n")
              .find("plan is declared as `func plan(_ ohrid: inout build.Builder) -> ...`") !=
          std::string::npos);
}
TEST_CASE("the build library's own tests pass natively at O0 and O2", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    for (const char* level : {"-O0", "-O2"}) {
        auto run = yugoc(YUGO_BUILD_LIBRARY, {"--test", level, "--module-name", "build",
                                              "build/build.yugo", "library-tests/library.yugo"});
        INFO(level << "\n" << run.out << run.err);
        REQUIRE(run.ok());
        CHECK(run.out.find("test result: ok. 12 passed; 0 failed") != std::string::npos);
    }
}
TEST_CASE("scripted build, run and test take target and suite names as words", "[build-cli]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("ohrid", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "ohrid.yugo", "func main() -> Int { return 67 }\n");
    write(root / "prespa.yugo", "func main() -> Int { return 0 }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let ohrid = b.add(build.program("ohrid_app", "ohrid.yugo").publish())
    let prespa = b.add(build.program("prespa_app", "prespa.yugo").publish())
    b.add_test(build.test("ohrid_suite", ohrid).expect_exit(67).label("lake"))
    b.add_test(build.test("prespa_suite", prespa))
})yugo");
    auto some = yugoc(root, {"build", "ohrid_*"});
    INFO(some.err);
    REQUIRE(some.ok());
    CHECK(std::filesystem::is_symlink(root / "build/debug/ohrid_app"));
    CHECK_FALSE(std::filesystem::exists(root / "build/debug/prespa_app"));
    auto none = yugoc(root, {"build", "struga_*"});
    CHECK(none.exit_code == 1);
    CHECK(none.err.find("error[E0561]: no build target matches 'struga_*'") != std::string::npos);
    auto ambiguous = yugoc(root, {"run"});
    CHECK(ambiguous.exit_code == 1);
    CHECK(ambiguous.err.find("run needs exactly one executable (ohrid_app, prespa_app); name it: "
                             "yugoc run NAME -- ARGUMENTS") != std::string::npos);
    auto ran = yugoc(root, {"run", "ohrid_app", "--", "vardar"});
    CHECK(ran.exit_code == 67);
    auto two = yugoc(root, {"run", "ohrid_app", "prespa_app"});
    CHECK(two.exit_code == 1);
    CHECK(two.err.find("yugoc run takes one target, not 'prespa_app'") != std::string::npos);
    auto labelled = yugoc(root, {"test", "lake"});
    INFO(labelled.out);
    CHECK(labelled.ok());
    CHECK(labelled.out.find("ohrid_suite: passed") != std::string::npos);
    CHECK(labelled.out.find("1 passed, 0 failed, 0 skipped") != std::string::npos);
    auto pattern = yugoc(root, {"test", "--list", "prespa_*", "ohrid_suite"});
    CHECK(pattern.out == "ohrid_suite\nprespa_suite\n");
}
TEST_CASE("signed programs keep default outputs and sources name their language", "[build-cli]") {
    if (!native_builds) {
        SKIP("build scripts need a native host compiler");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("izmir", "[build]\nscript = \"build.yugo\"\n"));
    write(root / "main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "build.yugo", R"yugo(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.program("izmir", "main.yugo").sign(entitlements: "izmir.entitlements"))
    let _ = b.add(build.native_object("bursa", "bursa.m"))
    let _ = b.add(build.native_library("konya").sources(["konya.c", "konya.m"]))
})yugo");
    auto plan = yugoc(root, {"build", "--plan"});
    INFO(plan.err);
    REQUIRE(plan.ok());
    auto graph = json::parse(plan.out);
    REQUIRE(graph.value);
    std::map<std::string, std::string> actions;
    for (const auto& action : graph.value->find("actions")->items()) {
        actions[std::string(action.string_field("name").value_or(""))] = action.dump();
    }
    CHECK(actions["izmir/unsigned"].find("\"outputs\":[\"izmir\",\"izmir.authority.json\"]") !=
          std::string::npos);
    CHECK(actions["izmir"].find("\"kind\":\"sign\"") != std::string::npos);
    CHECK(actions["bursa"].find("\"objective-c\"") != std::string::npos);
    CHECK(actions["konya/0"].find("\"objective-c\"") == std::string::npos);
    CHECK(actions["konya/1"].find("\"objective-c\"") != std::string::npos);
}

TEST_CASE("script workers use the selected packages and native sources",
          "[build-cli][replacements]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory edirne;
    auto ohrid = edirne.path() / "ohrid";
    auto bursa = edirne.path() / "bursa";
    auto mostar = edirne.path() / "mostar";
    auto varna = edirne.path() / "varna";
    auto belgrade = edirne.path() / "belgrade";
    write(ohrid / "yugo.toml", manifest("ohrid", R"(
[build]
script = "build.yugo"
approved-scripts = ["sofia"]
[dependencies]
tarih = { git = "https://example.invalid/tarih", version = "1" }
[build-dependencies]
sofia = { git = "https://example.invalid/sofia", version = "1" }
[source-dependencies.ankara]
url = "https://example.invalid/ankara.tar"
sha256 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
)"));
    write(ohrid / "build.yugo", R"(import build
import sofia
func plan(_ b: inout build.Builder) {
    let izmir = b.add(build.program(sofia.name(), "src/main.yugo"))
    let ankara = b.add(build.native_program("ankara").source("{source:ankara}/ankara.c"))
    b.add_test(build.test("izmir_test", izmir).expect_exit(67))
    b.add_test(build.test("ankara_test", ankara).expect_exit(67))
    b.add_test(build.unit_tests("bursa_test", "bursa.test.yugo").interpret())
}
)");
    write(ohrid / "src/main.yugo", "import tarih\nfunc main() -> Int { return tarih.year() }\n");
    write(ohrid / "bursa.test.yugo",
          "import tarih\n@test func izmir_year() { assert(tarih.year() == 67) }\n");
    write(varna / "yugo.toml", manifest("varna", "[build]\nscript = \"build.yugo\"\n"));
    write(varna / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    b.add_test(build.unit_tests("varna_test", "varna.test.yugo").interpret())
}
)");
    write(varna / "varna.test.yugo", "@test func varna_year() { assert(67 == 67) }\n");
    write(varna / "src/varna.yugo", "public func name() -> StaticString { return \"izmir\" }\n");
    write(bursa / "yugo.toml", manifest("bursa"));
    write(bursa / "src/bursa.yugo", "public func year() -> Int { return 67 }\n");
    write(mostar / "yugo.toml", manifest("mostar"));
    write(mostar / "src/mostar.yugo", "public func year() -> Int { return 60 }\n");
    write(belgrade / "ankara.c", "int main(void) { return 67; }\n");
    write(ohrid / "yugo.local.toml", "[replace]\nsofia = \"../varna\"\ntarih = \"../mostar\"\n");
    EnvironmentOverrides morava{{"YUGO_CACHE", (edirne.path() / "cache").string()}};
    auto suites = yugoc(
        ohrid, {"test", "--offline", "--replace", "tarih=../bursa", "--replace=ankara=../belgrade"},
        120, morava);
    INFO(suites.out << suites.err);
    REQUIRE(suites.ok());
    CHECK(suites.out.find("sofia/varna_test: passed") != std::string::npos);
    CHECK(suites.out.find("bursa_test: passed") != std::string::npos);
    CHECK(suites.out.find("ankara_test: passed") != std::string::npos);
    for (auto profile : {"debug", "release"}) {
        auto run = yugoc(ohrid,
                         {"run", "izmir", "--offline", "--replace=ankara=../belgrade",
                          "--profile=" + std::string(profile)},
                         120, morava);
        INFO(run.out << run.err);
        CHECK(run.exit_code == 60);
    }
    auto again = yugoc(
        ohrid,
        {"run", "izmir", "--offline", "--replace=ankara=../belgrade", "--replace=tarih=../bursa"},
        120, morava);
    INFO(again.out << again.err);
    CHECK(again.exit_code == 67);
    CHECK_FALSE(std::filesystem::exists(ohrid / "yugo.lock"));
}

TEST_CASE("native path patches use the working files and preserve the original checkout",
          "[build-cli][patches][path-patches]") {
    REQUIRE_GIT();
    TempDirectory belgrade;
    auto root = belgrade.path() / "bursa";
    auto van = belgrade.path() / "van sources";
    std::string source = "int main(void) { return 66; }\n";
    write(van / "ankara.c", source);
    write(van / ".git", "gitdir: /private/metadata");
    write(root / "edirne.patch",
          "--- a/ankara.c\n+++ b/ankara.c\n@@ -1 +1 @@\n"
          "-int main(void) { return 66; }\n+int main(void) { return 67; }\n");
    SECTION("a local tree in the vendor directory is still a path") {
        auto ankara = root / "vendor/sources/ankara";
        write(ankara / "ankara.c", source);
        write(root / "src/main.yugo", "func main() -> Int { return 0 }\n");
        write(root / "yugo.toml",
              manifest("bursa",
                       "[source-dependencies.ankara]\n"
                       "path = \"vendor/sources/ankara\"\npatches = [\"edirne.patch\"]\n"));
        REQUIRE(yugoc(root, {"fetch", "--offline"}).ok());
        CHECK(yugoc(root, {"check", "--frozen"}).ok());
        CHECK(read(ankara / "ankara.c") == source);
    }
    SECTION("a sibling checkout can be patched and locked") {
        auto input = manifest("bursa", "[source-dependencies.ankara]\npath = \"../van sources\"\n");
        write(root / "src/main.yugo", "func main() -> Int {return 0}\n");
        write(root / "yugo.toml", input + "patches = [\"edirne.patch\"]\n");
        auto fetched = yugoc(root, {"fetch", "--offline"});
        INFO(fetched.err);
        REQUIRE(fetched.ok());
        auto lock = read(root / "yugo.lock");
        CHECK(lock.find("path:../van sources yt1-sha256:") != std::string::npos);
        CHECK(lock.find("source:ankara") != std::string::npos);
        auto metadata = yugoc(root, {"metadata", "--format=json", "--frozen"});
        INFO(metadata.err);
        REQUIRE(metadata.ok());
        CHECK(metadata.out.find("/patched/") != std::string::npos);
        auto diff = yugoc(root, {"patch", "diff"});
        INFO(diff.err);
        REQUIRE(diff.ok());
        CHECK(diff.out.find("+int main(void) { return 67; }") != std::string::npos);
        CHECK(diff.out.find("gitdir:") == std::string::npos);
        CHECK(yugoc(root, {"patch", "list"}).out.find("path+../van sources") != std::string::npos);
        write(van / ".git", "other metadata");
        REQUIRE(yugoc(root, {"check", "--frozen"}).ok());
        write(van / "simit.h", "// new input\n");
        CHECK(yugoc(root, {"check", "--locked"}).err.find("E0531") != std::string::npos);
        CHECK(read(root / "yugo.lock") == lock);
        write(root / "yugo.toml", input + "patches = [\"edirne.yugopatch\"]\n");
        CHECK(yugoc(root, {"check"}).err.find("E0566") != std::string::npos);
        if (native_builds) {
            write(root / "yugo.toml", input + "patches = [\"edirne.patch\"]\n"
                                              "[build]\nscript = \"build.yugo\"\n");
            write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.native_program("ankara").source("{source:ankara}/ankara.c"))
}
)");
            auto run = yugoc(root, {"run", "ankara", "--offline"});
            INFO(run.err);
            REQUIRE(run.exit_code == 67);
            CHECK(yugoc(root, {"run", "ankara", "--frozen"}).exit_code == 67);
        }
        CHECK(read(van / "ankara.c") == source);
    }
}

TEST_CASE("scripted programs invalidate recursive source inventories and preserve explicit inputs",
          "[build-cli][recursive-layout]") {
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    TempDirectory belgrade;
    auto root = belgrade.path();
    auto manifest_path = root / "yugo.toml";
    auto layout =
        manifest("bursa", "[build]\nscript = \"build.yugo\"\n[sources]\nlayout = \"recursive\"\n");
    write(manifest_path, layout);
    write(root / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.program("edirne", "tools/edirne.yugo"))
    let _ = b.add(build.program("van", "src/han/kapi.yugo").manual())
})");
    write(root / "tools/edirne.yugo", "import bursa\nfunc main() -> Int { return bursa.kapi() }\n");
    write(root / "src/han/kapi.yugo", "public func kapi() -> Int { return 67 }\n");
    std::filesystem::create_directories(root / "src/han/bos");
    auto build_edirne = [&](bool warm) {
        auto built = yugoc(root, {"build", "edirne", "--explain"});
        INFO(built.err << built.out);
        REQUIRE(built.ok());
        CHECK((built.err.find("edirne: inputs and outputs match") != std::string::npos) == warm);
    };
    build_edirne(false);
    build_edirne(true);
    auto first = root / "src/han/bos/avlu/izmir.yugo";
    write(first, "func izmir() -> Int { return 7 }\n");
    build_edirne(false);
    build_edirne(true);
    auto next = root / "src/han/bos/van.yugo";
    std::filesystem::rename(first, next);
    build_edirne(false);
    std::filesystem::remove(next);
    build_edirne(false);
    build_edirne(true);
    write(next, "func main() -> Int { return 7 }\n");
    write(manifest_path, layout + "modules = [\"han.bos\"]\n");
    build_edirne(false);
    build_edirne(true);
    write(root / "src/han/kapi.yugo", "func main() -> Int { return izmir() }\n");
    write(root / "src/han/izmir.yugo", "func izmir() -> Int { return 67 }\n");
    auto single = yugoc(root, {"build", "van"});
    CHECK_FALSE(single.ok());
    CHECK(single.err.find("izmir") != std::string::npos);
}
