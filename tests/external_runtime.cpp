#include "object_audit.h"
#include "project_support.h"
#include "yugo/dependencies.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include <sstream>

using namespace yugo;
namespace {
using project_test::read;
using project_test::write;
const auto bosna = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
const auto vardar = bosna / "tests/fixtures/external_runtime";
const std::string kotor_profile = read(vardar / "clock.toml");
const std::string kotor_source = R"(import sync
@export("C") unsafe func kotor() -> i64 { return sync.monotonic_nanoseconds() }
)";
std::unique_ptr<Compilation> plovdiv(const std::string& source, const std::string& path,
                                     RuntimeMode mode = RuntimeMode::External,
                                     std::string target = "arm64-none") {
    CompileOptions options;
    options.load_module = [](std::string_view name) {
        return discover_module(name, {}, YUGO_TEST_COMPILER);
    };
    options.target.triple = std::move(target);
    options.runtime_profile_file = path;
    options.target.runtime_profile.mode = mode;
    return compile({{"plovdiv.yugo", source}}, options);
}
std::string mostar_error(const Compilation& c) {
    return c.diagnostics.render_text(c.sources);
}
int ankara_run(std::vector<std::string> args, std::string& report) {
    std::ostringstream out, err;
    int code = run_driver(args, out, err);
    report = err.str() + out.str();
    return code;
}
} // namespace

TEST_CASE("external profiles check all bare-metal targets without an archive",
          "[external-runtime]") {
    TempDirectory tuzla;
    auto path = tuzla.path() / "runtime.toml";
    for (std::string target : {"arm64-none", "x86_64-none", "riscv64-none"}) {
        auto descriptor = kotor_profile;
        descriptor.replace(descriptor.find("arm64-none"), 10, target);
        write(path, descriptor);
        auto c = plovdiv(kotor_source, path.string(), RuntimeMode::External, target);
        INFO(mostar_error(*c));
        REQUIRE(c->ok());
        CHECK_FALSE(c->module.target.has_runtime());
        CHECK(c->module.target.allows(RuntimeFeature::Clock));
        CHECK_FALSE(c->module.target.allows(RuntimeFeature::Console));
        CHECK(c->options.runtime_archive == (tuzla.path() / "libvardar.a").string());
        auto deps = collect_dependencies(*c, {}, true);
        CHECK(std::ranges::any_of(deps.files, [&](const auto& file) {
            return file.role == DependencyRole::Runtime && file.sha256 == c->runtime_profile_digest;
        }));
#ifdef YUGO_HAS_LLVM
        if (target != "arm64-none") {
            auto output = emit_llvm(c->module, c->sources, c->diagnostics);
            CHECK_FALSE(output.success);
            CHECK(mostar_error(*c).find("E0300") != std::string::npos);
        }
#endif
        c->module.target.runtime_profile.capabilities = {};
        Diagnostics invalid;
        CHECK_FALSE(mir::verify(c->module, invalid));
    }
}

TEST_CASE("runtime descriptor diagnostics and independent embedded profiles",
          "[external-runtime]") {
    TempDirectory edirne;
    auto path = edirne.path() / "runtime.toml";
    for (auto extra : {"threads = true", "owners = true", "collections = true", "console = 67",
                       "[extra]", "clock = false"}) {
        CAPTURE(extra);
        write(path, kotor_profile + extra);
        auto c = plovdiv(kotor_source, path.string());
        CHECK_FALSE(c->ok());
        CHECK(c->diagnostics.render_json(c->sources).find("runtime.toml") != std::string::npos);
    }
    write(path, kotor_profile);
    for (auto target : {"arm64-linux", "arm64-linux-kernel", "wasm32", "x86_64-none"}) {
        auto c = plovdiv(kotor_source, path.string(), RuntimeMode::External, target);
        CHECK(mostar_error(*c).find("E0856") != std::string::npos);
    }
    auto stale = kotor_profile;
    stale[stale.find('6')] = '5';
    write(path, stale);
    CHECK(mostar_error(*plovdiv(kotor_source, path.string())).find("E0856") != std::string::npos);

    CompileOptions options;
    options.target.triple = "arm64-none";
    auto& profile = options.target.runtime_profile;
    profile.mode = RuntimeMode::External;
    profile.capabilities.insert(RuntimeFeature::Console);
    const std::vector<SourceInput> source{
        {"izmir.yugo", R"(@export("C") func izmir() { print(67) })"}};
    auto izmir = compile(source, options);
    INFO(mostar_error(*izmir));
    REQUIRE(izmir->ok());
    profile.capabilities = {};
    auto nis = compile(source, options);
    CHECK(mostar_error(*nis).find("'console' runtime capability") != std::string::npos);
    CHECK(izmir->module.target.allows(RuntimeFeature::Console));
    profile.capabilities.insert(RuntimeFeature::Threads);
    CHECK_FALSE(compile(source, options)->ok());
}

TEST_CASE("partial runtimes inspect nested ownership and reachable operations",
          "[external-runtime]") {
    auto c = plovdiv(kotor_source, (vardar / "runtime.toml").string());
    REQUIRE(c->ok());
    auto& drina = c->module.types;
    auto nis = drina.owner(mir::OwnerKind::Mutex, mir::builtin(mir::Builtin::I64));
    auto ohrid = drina.owner(mir::OwnerKind::Shared, drina.array(nis, 2));
    auto skup = drina.tuple({drina.owner(mir::OwnerKind::Allocator), ohrid});
    auto required = mir::RuntimeFeatures(c->module).required(skup);
    CHECK(required.contains(RuntimeFeature::Threads));
    CHECK(required.contains(RuntimeFeature::Owners));
    CHECK(required.contains(RuntimeFeature::Allocation));
    auto constraints = plovdiv(R"(import core
@no_alloc @export("C") func bosna() {
    let belgrade = core.shared<Int>(67)
    drop(belgrade)
}
@no_trap @export("C") func nish(_ from: Int) -> Int { return from + 67 }
)",
                               (vardar / "runtime.toml").string());
    CHECK(mostar_error(*constraints).find("E0851") != std::string::npos);
    CHECK(mostar_error(*constraints).find("E0852") != std::string::npos);
    for (auto source : {"func main() {}", "@export(\"C\") func sarajevo() -> f64 { return 6.7 }",
                        "import sync\n@export(\"C\") func edirne() { sync.yield_thread() }"}) {
        auto result = plovdiv(source, (vardar / "runtime.toml").string());
        CAPTURE(source);
        INFO(mostar_error(*result));
        CHECK_FALSE(result->ok());
        CHECK((mostar_error(*result).find("E0840") != std::string::npos ||
               mostar_error(*result).find("E0841") != std::string::npos));
    }
}

TEST_CASE("provider exports require matching signatures and cannot consume services",
          "[external-runtime]") {
    auto profile = (vardar / "runtime.toml").string();
    auto clock = read(vardar / "clock.yugo");
    auto c = plovdiv(clock, profile, RuntimeMode::Provider);
    INFO(mostar_error(*c));
    REQUIRE(c->ok());
    CHECK_FALSE(c->module.target.allows(RuntimeFeature::Clock));
    c->module.target.runtime_profile.mode = RuntimeMode::External;
    Diagnostics forbidden;
    CHECK_FALSE(mir::verify(c->module, forbidden));
    CHECK(mostar_error(*plovdiv(clock, profile)).find("E0212") != std::string::npos);
    for (
        auto source :
        {R"(@export("C", name: "_yugo_rt_monotonic_nanoseconds") func kotor() -> u64 { return 67 })",
         R"(@export("C", name: "_yugo_rt_abi_5_none_arm64_freestanding") func kotor() {})",
         R"(@export("C", name: "_yugo_rt_thread_yield") func kotor() {})",
         R"(@export("C", name: "_yugo_rt_context_installed") static var kotor: u64 = 0)",
         R"(@export("C", name: "_yugo_rt_system_allocator_record") static var kotor: u8 = 0)"}) {
        auto result = plovdiv(source, profile, RuntimeMode::Provider);
        CAPTURE(source);
        CHECK(mostar_error(*result).find("E0857") != std::string::npos);
    }
    auto recursive = plovdiv(kotor_source, profile, RuntimeMode::Provider);
    CHECK(mostar_error(*recursive).find("E0840") != std::string::npos);
    std::string report;
    CHECK(ankara_run({"--check", "--target=arm64-none", "--runtime-profile", profile, "--runtime",
                      "x", (vardar / "clock.yugo").string()},
                     report) != 0);
    CHECK(report.find("E0855") != std::string::npos);
}

TEST_CASE("root manifest selects the runtime and CLI takes precedence", "[external-runtime]") {
    TempDirectory edirne;
    const auto& root = edirne.path();
    write(
        root / "yugo.toml",
        project_test::manifest(
            "varna", "[build]\ntarget = \"arm64-none\"\nruntime-profile = \"sdk/runtime.toml\"\n"));
    write(root / "src/main.yugo", kotor_source);
    write(root / "sdk/runtime.toml", kotor_profile);
    write(root / "silistra.toml", kotor_profile.substr(0, kotor_profile.find("clock")));
    auto check = project_test::yugoc(root, {"check"}, 60);
    INFO(check.err);
    REQUIRE(check.ok());
    auto denied = project_test::yugoc(root, {"check", "--runtime-profile=silistra.toml"}, 60);
    CHECK_FALSE(denied.ok());
    CHECK(denied.err.find("E0840") != std::string::npos);
}

#ifdef YUGO_HAS_LLVM
namespace {
void rodopi_build(std::vector<std::string> args) {
    std::string report;
    int code = ankara_run(std::move(args), report);
    INFO(report);
    REQUIRE(code == 0);
}
void zadar_archive(const std::filesystem::path& path, const std::vector<std::string>& objects) {
    std::vector<std::string> args{YUGO_TEST_AR, "rcs", path.string()};
    args.insert(args.end(), objects.begin(), objects.end());
    auto ar = run_process(args, 60);
    INFO(ar.err);
    REQUIRE(ar.ok());
}
} // namespace

TEST_CASE("freestanding Yugo archive supplies only the declared services",
          "[external-runtime][native]") {
    TempDirectory tuzla;
    auto root = tuzla.path();
    auto runtime = root / "libvardar.a";
    auto profile = root / "runtime.toml";
    auto clock = (root / "kotor.o").string();
    auto script = (bosna / "tests/fixtures/baremetal/virt.ld").string();
    write(profile, kotor_profile);
    auto source = root / "skopje.yugo";
    write(source, read(vardar / "clock_app.yugo"));
    rodopi_build({"--target=arm64-none", "--runtime-provider", profile.string(), "-c",
                  (vardar / "clock.yugo").string(), "-o", clock});
    auto image = root / "skopje.elf";
    auto depfile = root / "skopje.d";
    std::vector<std::string> args{"--target=arm64-none",
                                  "--runtime-profile",
                                  profile.string(),
                                  "--strict-align",
                                  "--linker-script",
                                  script,
                                  "-MD",
                                  "-MF",
                                  depfile.string(),
                                  source.string(),
                                  "-o",
                                  image.string()};
    zadar_archive(runtime, {clock});
    rodopi_build(args);
    auto previous = read(image);
    REQUIRE_FALSE(previous.empty());
    for (auto input : {"runtime.toml", "libvardar.a", "virt.ld"}) {
        CHECK(read(depfile).find(input) != std::string::npos);
    }
#ifdef YUGO_TEST_QEMU
    auto clock_boot =
        run_process({YUGO_TEST_QEMU, "-machine", "virt-8.1,gic-version=3", "-cpu", "cortex-a72",
                     "-nographic", "-semihosting", "-monitor", "none", "-kernel", image.string()},
                    30);
    INFO(clock_boot.err);
    REQUIRE(clock_boot.exit_code == 67);
#endif
    write(profile, kotor_profile + "entropy = true\n");
    std::string report;
    CHECK(ankara_run(args, report) != 0);
    CHECK(report.find("_yugo_rt_collection_random_word") != std::string::npos);
    CHECK(read(image) == previous);
    write(profile, kotor_profile);
    auto object = read(clock);
    REQUIRE(object.size() > 20);
    auto invalid = [&](std::string input, std::string_view problem) {
        write(root / "edirne.o", input);
        zadar_archive(root / "edirne.a", {(root / "edirne.o").string()});
        TargetInfo target;
        target.triple = "arm64-none";
        REQUIRE(resolve_target(target).empty());
        target.runtime_profile.mode = RuntimeMode::External;
        target.runtime_profile.capabilities.insert(RuntimeFeature::Clock);
        Diagnostics diagnostics;
        CHECK_FALSE(validate_runtime_archive(target, (root / "edirne.a").string(), diagnostics));
        CHECK(diagnostics.render_text(Sources{}).find(problem) != std::string::npos);
    };
    auto absent = object;
    auto marker = object.find("_yugo_rt_abi_6");
    REQUIRE(marker != std::string::npos);
    absent[marker] = 'X';
    invalid(absent, "missing ABI marker");
    auto stale = object;
    stale[marker + 13] = '5';
    invalid(stale, "incompatible runtime marker");
    object[18] = 62;
    invalid(object, "ELF64");
    write(root / "src/main.yugo", read(source));
    write(root / "virt.ld", read(script));
    write(root / "yugo.toml",
          project_test::manifest("skopje", "[build]\ntarget = \"arm64-none\"\nlinker-script = "
                                           "\"virt.ld\"\nruntime-profile = \"runtime.toml\"\n"));
    auto built = project_test::yugoc(root, {"build"}, 60);
    INFO(built.err);
    REQUIRE(built.ok());
    REQUIRE(project_test::yugoc(root, {"build"}, 60).ok());
    // Archive contents alone must invalidate a package build, even when stat data matches.
    auto timestamp = std::filesystem::last_write_time(runtime);
    auto bytes = read(runtime);
    auto at = bytes.find("_yugo_rt_abi_6");
    REQUIRE(at != std::string::npos);
    while (at != std::string::npos) {
        bytes[at + 13] = '5';
        at = bytes.find("_yugo_rt_abi_6", at + 14);
    }
    write(runtime, bytes);
    std::filesystem::last_write_time(runtime, timestamp);
    auto rebuilt = project_test::yugoc(root, {"build"}, 60);
    CHECK_FALSE(rebuilt.ok());
    CHECK(rebuilt.err.find("E0858") != std::string::npos);
    write(runtime, "not an archive");
    CHECK(ankara_run(args, report) != 0);
    CHECK(report.find("E0858") != std::string::npos);
    CHECK(read(image) == previous);
}

TEST_CASE("ARM64 external runtime executes core operations", "[external-runtime][native]") {
    TempDirectory sarajevo;
    auto root = sarajevo.path();
    auto profile = root / "runtime.toml";
    write(profile, read(vardar / "runtime.toml"));
    for (std::string level : {"-O0", "-O2"}) {
        CAPTURE(level);
        auto services = (root / "services.o").string();
        rodopi_build({"--target=arm64-none", "--strict-align", level, "--runtime-provider",
                      profile.string(), "-c", (vardar / "clock.yugo").string(),
                      (vardar / "services.yugo").string(), "-o", services});
        std::vector<std::string> objects{services};
        for (auto source : {bosna / "runtime/memory.cpp", vardar / "platform.cpp"}) {
            auto object = (root / (source.stem().string() + ".o")).string();
            auto compiled = run_process({YUGO_TEST_CLANG,
                                         "--target=aarch64-none-elf",
                                         "-std=c++20",
                                         "-mgeneral-regs-only",
                                         "-mstrict-align",
                                         "-ffixed-x18",
                                         "-mno-outline-atomics",
                                         "-ffreestanding",
                                         "-nostdinc++",
                                         "-fno-exceptions",
                                         "-fno-rtti",
                                         "-ffunction-sections",
                                         "-fdata-sections",
                                         "-DYUGO_FREESTANDING=1",
                                         "-I" + (bosna / "include").string(),
                                         "-I" + (bosna / "runtime").string(),
                                         level,
                                         "-c",
                                         source.string(),
                                         "-o",
                                         object},
                                        60);
            INFO(compiled.err);
            REQUIRE(compiled.ok());
            objects.push_back(object);
        }
        zadar_archive(root / "libvardar.a", objects);
        auto image = root / "sarajevo.elf";
        rodopi_build({"--target=arm64-none", "--runtime-profile", profile.string(),
                      "--strict-align", level, "--linker-script",
                      (bosna / "tests/fixtures/baremetal/virt.ld").string(),
                      (vardar / "app.yugo").string(), "-o", image.string()});
        CHECK(object_audit::undefined_symbols(read(image)).empty());
#ifdef YUGO_TEST_QEMU
        auto boot = run_process({YUGO_TEST_QEMU, "-machine", "virt-8.1,gic-version=3", "-cpu",
                                 "cortex-a72", "-nographic", "-semihosting", "-monitor", "none",
                                 "-kernel", image.string()},
                                30);
        INFO(boot.err);
        CHECK_FALSE(boot.timed_out);
        CHECK(boot.exit_code == 67);
#endif
    }
}
#endif
