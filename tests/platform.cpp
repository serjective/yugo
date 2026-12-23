#include "lsp_support.h"
#include "project_support.h"
#include <set>

using namespace yugo;
using namespace yugo::project_test;

namespace {
struct Platform {
    const char* triple;
    const char* module;
    const char* fixture;
    const char* call;
};
constexpr Platform platforms[] = {
    {"x86-windows", "win32", "uskudar.yugo", "GetCurrentProcessId"},
    {"x86-linux", "linux", "belgrade.yugo", "getpid"},
    {"x86-macos", "darwin", "skopje.yugo", "getpid"},
    {"x86_64-windows", "win32", "uskudar.yugo", "GetCurrentProcessId"},
    {"arm64-linux", "linux", "belgrade.yugo", "getpid"},
    {"x86_64-linux", "linux", "belgrade.yugo", "getpid"},
    {"arm64-macos", "darwin", "skopje.yugo", "getpid"},
    {"x86_64-macos", "darwin", "skopje.yugo", "getpid"},
};

void check_diagnostic(const std::filesystem::path& root, const std::string& triple,
                      const std::string& source, std::string_view code, int line, int column) {
    write(root / "edirne.yugo", source);
    auto result =
        yugoc(root, {"--check", "--diagnostics=json", "--target=" + triple, "edirne.yugo"});
    INFO(result.err);
    REQUIRE(result.exit_code != 0);
    auto report = json::parse(result.err);
    REQUIRE(report.value);
    auto diagnostics = report.value->find("diagnostics");
    REQUIRE(diagnostics);
    REQUIRE(diagnostics->size() == 1);
    const auto& diagnostic = diagnostics->items().front();
    CHECK(diagnostic.string_field("code") == code);
    auto range = diagnostic.find("range");
    REQUIRE(range);
    CHECK(range->integer_field("line") == line);
    CHECK(range->integer_field("column") == column);
    if (code == "E0240") {
        CHECK(result.err.find("requires") != std::string::npos);
        CHECK(result.err.find("current target") != std::string::npos);
    }
}
} // namespace

TEST_CASE("IA-32 resolves distinct process ABIs and CPU baselines", "[platform][ia32]") {
    for (auto name : {"x86-linux", "i686-linux", "i386-unknown-linux-gnu", "x86-windows",
                      "i686-pc-windows-msvc", "x86-macos", "i386-apple-macosx"}) {
        CAPTURE(name);
        TargetInfo info;
        info.triple = name;
        REQUIRE(resolve_target(info).empty());
        CHECK(info.architecture == Architecture::X86);
        CHECK_FALSE(target_is_host(info));
        CHECK(info.layout.data_pointer.bytes() == 4);
        CHECK(info.layout.function_pointer.bytes() == 4);
        CHECK(info.layout.integers.size_bits == 32);
        CHECK(info.layout.integers.default_bits == 32);
        CHECK(info.layout.span_count_offset() == 4);
        CHECK(info.layout.object_size_limit() == INT32_MAX);
        auto windows = info.os == OperatingSystem::Windows;
        auto darwin = info.os == OperatingSystem::MacOS;
        CHECK(target_c_abi(info) == (windows  ? CAbi::Win32
                                     : darwin ? CAbi::DarwinX86
                                              : CAbi::SysV32));
        CHECK(info.layout.integer_alignments[3] == (windows ? 8 : 4));
        CHECK(info.layout.float_alignments[3] == (windows ? 8 : 4));
        REQUIRE(resolve_cpu_features(info).empty());
        CHECK(info.cpu == "i686");
        CHECK(info.cpu_features.contains(CpuFeature::Sse2));
        info.cpu_feature_request = "-sse2";
        REQUIRE(resolve_cpu_features(info).empty());
        CHECK_FALSE(info.simd);
        CHECK(info.cpu_features.empty());
        info.cpu_feature_request = "-sse2,+avx";
        CHECK_FALSE(resolve_cpu_features(info).empty());
    }
    TempDirectory edirne;
    auto root = edirne.path();
    check_diagnostic(root, "x86-windows",
                     "@extern(\"stdcall\") unsafe func nis(_ varna: i32, ...) -> i32\n", "E0212", 1,
                     9);
    check_diagnostic(root, "x86-linux",
                     "@extern(\"stdcall\") unsafe func nis(_ varna: i32) -> i32\n", "E0212", 1, 9);
    check_diagnostic(root, "x86-windows",
                     "@extern(\"C\") unsafe func nis(_ skopje: i32) -> i32\n"
                     "func varna(_ skopje: unsafe stdcall (i32) -> i32) {}\n"
                     "func main() { varna(nis) }\n",
                     "E0203", 3, 21);
    if (native_builds) {
        write(root / "edirne.yugo", "func main() -> Int { return 67 }\n");
        auto link = yugoc(root, {"--target=x86-macos", "edirne.yugo", "-o", "edirne"});
        CHECK_FALSE(link.ok());
        CHECK(link.err.find("object emission only") != std::string::npos);
    }
}

TEST_CASE("IA-32 test harness and system libraries keep wide fields", "[platform][ia32]") {
    TempDirectory skopje;
    auto root = skopje.path();
    write(root / "varna.yugo", R"(import core
import io
import net
import raw
import sync
import system
import test

@test func mostar_clock_and_layout() {
    let ohrid = test.manual_clock(at: system.Time(seconds: 4294967296, nanoseconds: 67))
    let izmir = test.expect_ok(ohrid.monotonic())
    test.expect_equal(izmir.seconds, i64(4294967296))
    test.expect_equal(raw.size_of<system.Time>(), 16)
    test.expect_equal(raw.alignment_of<sync.Atomic<i64>>(), 8)
    let nis = test.expect_ok(net.parse_endpoint(core.string_bytes("[::1%4294967295]:67")))
    let ankara = test.expect_some(nis.format(allocator: core.allocator()))
    var edirne = test.expect_ok(io.memory_writer(capacity: 0, allocator: core.allocator()))
    test.expect_ok(io.write(&edirne, izmir.seconds))
    test.expect_equal(edirne.bytes().count, 10)
    test.expect_equal(ankara.count(), 19)
}

@test(traps: "negative buffer count") func ohrid_negative_count() {
    var nis = core.buffer_from([67])
    nis.truncate(count: -1)
}
)");
    for (std::string target : {"x86-linux", "x86-windows", "x86-macos"}) {
        CAPTURE(target);
        auto result = yugoc(root, {"--target=" + target, "--test", "--check", "varna.yugo"});
        INFO(result.err);
        REQUIRE(result.ok());
        check_diagnostic(root, target, "func main() -> Int { return 4294967296 }\n", "E0204", 1,
                         29);
    }
    auto run = yugoc(root, {"--target=x86-windows", "--test", "--interpret", "varna.yugo"});
    INFO(run.out << run.err);
    REQUIRE(run.ok());
}

TEST_CASE("Platform bindings follow the compiler target and require unsafe calls", "[platform]") {
    TempDirectory edirne;
    auto root = edirne.path();
    for (const auto& [triple, module, fixture, call] : platforms) {
        CAPTURE(triple);
        auto source = (std::filesystem::path(YUGO_TEST_PLATFORM_FIXTURE) / fixture).string();
        auto target = std::string("--target=") + triple;
        auto result = yugoc(root, {target, "--check", source});
        INFO(result.err);
        REQUIRE(result.ok());
        check_diagnostic(root, triple,
                         std::string("import ") + module + "\nfunc main() {\n    " + module + "." +
                             call + "()\n}\n",
                         "E0210", 3, 5);
        for (std::string name : {"win32", "darwin", "linux"}) {
            if (name != module) {
                check_diagnostic(root, triple, "import " + name + "\nfunc main() {}\n", "E0240", 1,
                                 8);
            }
        }
        if (!native_builds) {
            continue;
        }
        TargetInfo info;
        info.triple = triple;
        REQUIRE(resolve_target(info).empty());
        for (bool release : {false, true}) {
            CAPTURE(release);
            std::vector<std::string> args{target,
                                          release ? "--profile=release" : "--profile=debug",
                                          release ? "-O2" : "-O0",
                                          source,
                                          "-o",
                                          "varna"};
            if (!target_is_host(info)) {
                args.push_back("-c");
            }
            auto build = yugoc(root, args, 90, {{"YUGO_INCREMENTAL", "off"}});
            INFO(build.error << build.err);
            REQUIRE(build.ok());
            if (target_is_host(info)) {
                ProcessOptions options;
                options.directory = root;
                options.timeout_milliseconds = 30000;
                auto run = run_process({(root / "varna").string()}, options);
                INFO(run.error << run.out << run.err);
                REQUIRE(run.exit_code == 67);
            }
        }
    }
    for (auto triple : {"arm64-none", "arm64-linux-kernel", "riscv64-linux"}) {
        CAPTURE(triple);
        check_diagnostic(root, triple, "import linux\nfunc main() {}\n", "E0240", 1, 8);
    }
}

TEST_CASE("A portable project can isolate native imports in selected files", "[platform]") {
    TempDirectory varna;
    auto root = varna.path();
    write(root / "yugo.toml", manifest("varna"));
    write(root / "src/main.yugo", "func main() { assert(edirne() > 0) }\n");
    write(root / "src/edirne.windows.yugo", "import win32\nfunc edirne() -> Int { unsafe { return "
                                            "Int(win32.GetCurrentProcessId()) } }\n");
    write(root / "src/edirne.linux.yugo",
          "import linux\nfunc edirne() -> Int { unsafe { return Int(linux.getpid()) } }\n");
    write(root / "src/edirne.macos.yugo",
          "import darwin\nfunc edirne() -> Int { unsafe { return Int(darwin.getpid()) } }\n");
    for (const auto& platform : platforms) {
        CAPTURE(platform.triple);
        auto result = yugoc(root, {"check", std::string("--target=") + platform.triple});
        INFO(result.err);
        CHECK(result.ok());
    }
}

TEST_CASE("Editor import completions follow the project target", "[platform][lsp]") {
    using namespace lsp_test;
    for (const auto& platform : platforms) {
        CAPTURE(platform.triple);
        TempDirectory plovdiv;
        auto root = std::filesystem::canonical(plovdiv.path());
        write(root / "yugo.toml",
              manifest("edirne", std::string("[build]\ntarget = \"") + platform.triple + "\"\n"));
        auto file = root / "src/main.yugo";
        write(file, "import \nfunc main() {}\n");
        auto config = options();
        config.projects = lsp::project_locator(
            [](std::string_view name) { return discover_module(name, {}, ""); });
        Client client(std::move(config));
        client.initialize();
        client.open(uri(file), read(file));
        auto params = client.text_document(uri(file));
        params.set("position", object({{"line", 0}, {"character", 7}}));
        auto result = client.request("textDocument/completion", params);
        auto items = result.find("items");
        REQUIRE(items);
        std::set<std::string> names;
        for (const auto& item : items->items()) {
            names.emplace(item.string_field("label").value_or(""));
        }
        CHECK(names.contains("system"));
        for (std::string name : {"win32", "linux", "darwin"}) {
            CHECK(names.contains(name) == (name == platform.module));
        }
    }
}

TEST_CASE("Intel Darwin emits Mach-O using the macOS runtime and SysV ABI", "[platform][macos]") {
    if (!native_builds) {
        SKIP("native backend required");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "edirne.yugo", R"(import target
import x86_64
import system
@export("C") func varna(_ nis: Int) -> Int { return nis + 7 }
func main() -> Int {
    assert(target.is_macos && target.is_x86_64 && target.link_libc)
    assert(target.cpu_has_sse2 && !target.cpu_has_avx && !target.has_gpu)
    assert(x86_64.is_supported(.sse2) && !x86_64.is_supported(.dotprod))
    assert(system.page_size() == 4096)
    guard case .ok(let belgrade) = system.map_anonymous(size: 67, protection: .read_write)
        else { return 1 }
    assert(belgrade.count() == 4096)
    unsafe {
        let skopje = asm("call {function}", function: sym varna, value: in("rdi") 60,
                         result: lateout("rax") Int, clobber_abi: .c)
        return skopje
    }
}
)");
    const std::string target = "--target=x86_64-macos";
    auto compile_edirne = [&](std::vector<std::string> args) {
        args.insert(args.end(), {target, "edirne.yugo"});
        auto result = yugoc(root, args, 90, {{"MACOSX_DEPLOYMENT_TARGET", "15.0"}});
        INFO(result.error << result.err);
        REQUIRE(result.ok());
    };
    compile_edirne({"--emit-llvm", "-o", "edirne.ll"});
    auto ir = read(root / "edirne.ll");
    CHECK(ir.find("x86_64-apple-macosx15.0") != std::string::npos);
    CHECK(ir.find("_yugo_rt_abi_6_macos_x86_64_hosted") != std::string::npos);
    compile_edirne({"-S", "-o", "edirne.s"});
    CHECK(read(root / "edirne.s").find("_varna") != std::string::npos);
    auto check_macho = [&](std::string_view name) {
        auto bytes = read(root / name);
        // MH_MAGIC_64, CPU_TYPE_X86_64. An arm64 or ELF object cannot pass.
        CHECK(bytes.starts_with(std::string_view("\xcf\xfa\xed\xfe\x07\0\0\x01", 8)));
    };
    compile_edirne({"-c", "-o", "edirne.o"});
    check_macho("edirne.o");
#ifdef __APPLE__
    bool runnable = run_process({"/usr/bin/arch", "-x86_64", "/usr/bin/true"}, 10).ok();
    auto thin = run_process({"/usr/bin/lipo", YUGO_TEST_RUNTIME, "-thin", "arm64", "-output",
                             (root / "libankara.a").string()},
                            30);
    INFO(thin.err);
    REQUIRE(thin.ok());
    auto wrong = yugoc(root, {target, "--runtime", "libankara.a", "--diagnostics=json",
                              "edirne.yugo", "-o", "ohrid"});
    INFO(wrong.err);
    REQUIRE_FALSE(wrong.ok());
    CHECK(json::parse(wrong.err).value.has_value());
    CHECK(wrong.err.find("E0301") != std::string::npos);
    CHECK(wrong.err.find("macOS x86_64 slice") != std::string::npos);
    for (bool release : {false, true}) {
        CAPTURE(release);
        compile_edirne({release ? "--profile=release" : "--profile=debug", release ? "-O2" : "-O0",
                        release ? "--instrument=runtime" : "--instrument=functions", "-g", "-o",
                        "edirne"});
        check_macho("edirne");
        auto version = run_process({"/usr/bin/otool", "-l", (root / "edirne").string()}, 30);
        REQUIRE(version.ok());
        CHECK(version.out.find("minos 15.0") != std::string::npos);
        CHECK(std::filesystem::exists(root / "edirne.dSYM/Contents/Resources/DWARF/edirne"));
        if (runnable) {
            auto result = run_process({(root / "edirne").string()}, 30);
            INFO(result.error << result.err);
            REQUIRE(result.exit_code == 67);
        }
    }
    auto direct = yugoc(root, {target, "--run", "edirne.yugo"});
    INFO(direct.error << direct.err);
    if (!runnable) {
        CHECK(direct.err.find("E0302") != std::string::npos);
        CHECK(direct.err.find("Rosetta") != std::string::npos);
        return;
    }
    REQUIRE(direct.exit_code == 67);
    write(root / "ankara.test.yugo",
          "import target\n@test func ankara() { assert(target.is_macos && target.is_x86_64) }\n");
    auto tests = yugoc(root, {target, "--test", "ankara.test.yugo"});
    INFO(tests.out << tests.err);
    REQUIRE(tests.ok());
#else
    auto refused = yugoc(root, {target, "edirne.yugo", "-o", "edirne"});
    CHECK_FALSE(refused.ok());
    CHECK(refused.err.find("E0301") != std::string::npos);
#endif
}
