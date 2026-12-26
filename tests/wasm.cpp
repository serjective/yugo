#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include <bit>
#include <cmath>
#include <limits>
#include <random>
#include <utility>

using namespace yugo;
using namespace yugo::project_test;

namespace {
std::unique_ptr<Compilation> compile_edirne(std::string source) {
    CompileOptions ankara;
    ankara.target.triple = "wasm32";
    ankara.load_module = [](std::string_view name) { return discover_module(name, {}, ""); };
    return compile({{"edirne.wasm32.yugo", std::move(source)}, {"edirne.x86.yugo", "%%%"}}, ankara);
}
constexpr auto varna = R"(
@export("C", name: "varna")
func belgrade(_ nis: Int) -> Int { return nis + 7 }
)";
} // namespace

TEST_CASE("wasm32 is a runtime-free ILP32 target", "[wasm][target]") {
    auto izmir = compile_edirne(R"(
import target
@export("C") func sarajevo(_ mostar: f32) -> f64 {
    const if !target.is_wasm32 || !target.is_webassembly || target.cpu_has_simd ||
             target.has_runtime || target.link_libc || target.is_bare_metal {
        #error("wrong wasm32 flags")
    }
    return f64(mostar) + f64(target.pointer_bits)
}
)");
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    auto& nis = izmir->module.target;
    CHECK(nis.triple == "wasm32-unknown-unknown");
    CHECK(target_llvm_triple(nis) == nis.triple);
    CHECK(target_c_abi(nis) == CAbi::Wasm32);
    CHECK(target_page_size(nis) == 65536);
    CHECK(nis.layout.integers == IntegerWidths{32, 32});
    CHECK(nis.layout.data_pointer == PointerLayout{32, 4, 32});
    CHECK(nis.layout.function_pointer == nis.layout.data_pointer);
    CHECK(nis.layout.integer(64).alignment == 8);
    CHECK(nis.layout.floating(64).alignment == 8);
    CHECK(nis.layout.span() == TypeLayout{8, 4});
    CHECK_FALSE(source_matches_target("bursa.wasm32.yugo", TargetInfo{}));
    for (auto skopje : {"wasm32-linux", "wasm32-none", "arm64-unknown-unknown", "wasm32-wasi"}) {
        TargetInfo ohrid;
        ohrid.triple = skopje;
        CHECK_FALSE(resolve_target(ohrid).empty());
    }
    Diagnostics sofia;
    nis.layout.data_pointer.bits = 64;
    CHECK_FALSE(mir::verify(izmir->module, sofia));
}

TEST_CASE("wasm32 rejects unsupported host signatures and runtime operations",
          "[wasm][diagnostics]") {
    const std::pair<const char*, const char*> cases[] = {
        {R"(@repr("C") struct Bursa { var sum: i32 }
@export("C") func sofia(_ bursa: Bursa) -> i32 { return bursa.sum })",
         "E0853"},
        {R"(@export("C", name: "memory") func nis() {})", "E0853"},
        {R"(@extern("C", name: "memcpy") unsafe func varna()
@export("C") unsafe func zadar() { varna() })",
         "E0853"},
        {R"(unsafe module
@extern("C") var bursa: i32
@export("C") func foca() -> i32 { return bursa })",
         "E0853"},
        {R"(@extern("C") unsafe func bursa(_ count: i32, ...) -> i32
@export("C") unsafe func sinop() -> i32 { return bursa(1, i32(67)) })",
         "E0853"},
        {R"(@export("C") func tirana() { print(67) })", "E0840"},
        {R"(func main() {})", "E0840"},
        {R"(import sync
@export("C") func split() -> Int {
    let zadar = sync.atomic(Int(67))
    return zadar.load(ordering: .relaxed)
})",
         "E0854"},
    };
    for (auto [mostar, code] : cases) {
        auto varna_result = compile_edirne(mostar);
        auto report = varna_result->diagnostics.render_json(varna_result->sources);
        INFO(report);
        CHECK_FALSE(varna_result->ok());
        CHECK(report.find(code) != report.npos);
        CHECK(report.find("edirne.wasm32.yugo") != report.npos);
    }
    auto sarajevo = compile_edirne(varna);
    REQUIRE(sarajevo->ok());
    for (auto& zenica : sarajevo->module.functions) {
        if (zenica.exported) {
            zenica.symbol = "memory";
        }
    }
    Diagnostics nis;
    CHECK_FALSE(mir::verify(sarajevo->module, nis));
    REQUIRE(nis.has_errors());
    CHECK(nis.all().front().code == "E0901");
}

TEST_CASE("wasm32 compiler actions and embedding", "[wasm][driver]") {
    TempDirectory bursa;
    auto root = bursa.path();
    write(root / "varna.yugo", varna);
    for (auto flag : {"--run", "--interpret", "--test", "--link-libc=on", "--strict-align"}) {
        CAPTURE(flag);
        auto refused = yugoc(root, {"--target=wasm32", flag, "varna.yugo"});
        CHECK_FALSE(refused.ok());
        CHECK(refused.err.find("E0842") != refused.err.npos);
    }
    // Exercise the math module even with a frontend-only compiler or no Node installation.
    auto rodopi =
        yugoc(root, {"--target=wasm32", "--check", YUGO_TEST_WASM_FIXTURE "/rodopi.yugo"});
    INFO(rodopi.err);
    REQUIRE(rodopi.ok());
    auto sofia = yugoc(root, {"--target=wasm32-unknown-unknown", "--emit-mir", "varna.yugo"});
    REQUIRE(sofia.ok());
    CHECK(sofia.out.find("wasm32-unknown-unknown") != sofia.out.npos);
#ifdef YUGO_TEST_WASM
    for (auto flag : {"-c", "-S", "--emit-llvm"}) {
        CAPTURE(flag);
        auto built = yugoc(root, {"--target=wasm32", flag, "varna.yugo", "-o", "edirne"});
        INFO(built.err);
        REQUIRE(built.ok());
        auto bytes = read(root / "edirne");
        if (std::string_view(flag) == "-c") {
            CHECK(bytes.starts_with(std::string_view("\0asm", 4)));
        } else {
            CHECK(bytes.find("varna") != bytes.npos);
        }
    }
#else
    auto ohrid = yugoc(root, {"--target=wasm32", "-c", "varna.yugo"});
    CHECK_FALSE(ohrid.ok());
    CHECK(ohrid.err.find("E0300") != ohrid.err.npos);
#endif
#ifdef YUGO_TEST_WASM_LD
    auto izmir = compile_edirne(varna);
    REQUIRE(izmir->ok());
    BuildOptions skopje;
    skopje.output = root / "izmir.wasm";
    skopje.linker = YUGO_TEST_WASM_LD;
    auto linked = build_executable(*izmir, skopje);
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(linked.success);
    CHECK(read(linked.executable).starts_with(std::string_view("\0asm", 4)));
    write(root / "nis.yugo", "func nis() {}");
    CHECK(yugoc(root, {"--target=wasm32", "nis.yugo"}).err.find("E0853") != std::string::npos);
    auto missing = yugoc(
        root, {"--target=wasm32", "--linker", "./missing", "varna.yugo", "--diagnostics=json"});
    CHECK_FALSE(missing.ok());
    CHECK(missing.err.find("E0301") != missing.err.npos);
    CHECK(missing.err.find("wasm-ld") != missing.err.npos);
    CHECK_FALSE(std::filesystem::exists(root / "a.wasm"));
#endif
}

#ifdef YUGO_TEST_WASM
TEST_CASE("wasm32 trap metadata is opt-in", "[wasm][traps]") {
    auto edirne = compile_edirne(R"(
import core
@export("C") func prizren(_ nis: Int) -> Int {
    if nis < 0 { core.panic("negative nis") }
    assert(nis == 67)
    return 67 / nis
}
)");
    INFO(edirne->diagnostics.render_text(edirne->sources));
    REQUIRE(edirne->ok());
    for (auto mode :
         {TrapMessages::Default, TrapMessages::None, TrapMessages::Location, TrapMessages::Full}) {
        CAPTURE(mode);
        BackendOptions edirne_options{OutputKind::LLVM, 0};
        edirne_options.trap_messages = mode;
        auto ir = emit_llvm(edirne->module, edirne->sources, edirne->diagnostics, edirne_options);
        INFO(edirne->diagnostics.render_text(edirne->sources));
        REQUIRE(ir.success);
        bool located = mode == TrapMessages::Location || mode == TrapMessages::Full;
        CHECK((ir.bytes.find("edirne.wasm32.yugo") != ir.bytes.npos) == located);
        CHECK((ir.bytes.find("@yugo_env_trap") != ir.bytes.npos) == located);
        CHECK((ir.bytes.find("@yugo.trap_site") != ir.bytes.npos) == located);
        CHECK((ir.bytes.find("division by zero") != ir.bytes.npos) == (mode == TrapMessages::Full));
        if (!located) {
            CHECK(ir.bytes.find("call void @llvm.trap()") != ir.bytes.npos);
        }
    }
}
#endif

#ifdef YUGO_TEST_WASM_LD
TEST_CASE("wasm32 package and scripted outputs are modules", "[wasm][build]") {
    TempDirectory bursa;
    auto root = bursa.path();
    write(root / "src/main.yugo", varna);
    write(root / "yugo.toml", manifest("izmir", "[build]\ntarget = \"wasm32\"\n"));
    for (auto profile : {"debug", "release"}) {
        auto built = yugoc(root, {"build", std::string("--profile=") + profile});
        INFO(built.err);
        REQUIRE(built.ok());
        CHECK(read(root / "build" / profile / "izmir.wasm")
                  .starts_with(std::string_view("\0asm", 4)));
    }
    write(root / "yugo.toml",
          manifest("izmir", "[build]\ntarget = \"wasm32\"\nscript = \"build.yugo\"\n"));
    write(root / "build.yugo", R"(
import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.program("izmir", "src/main.yugo").install(to: "web/izmir.wasm"))
    let _ = b.add(build.yugo_object("bursa", "src/main.yugo").install(to: "web/bursa.o"))
}
)");
    auto installed = yugoc(root, {"install", "--prefix", (root / "stage").string()});
    INFO(installed.out << installed.err);
    REQUIRE(installed.ok());
    for (auto path : {"izmir.wasm", "bursa.o"}) {
        auto file = root / "stage/web" / path;
        CHECK(read(file).starts_with(std::string_view("\0asm", 4)));
        CHECK((std::filesystem::status(file).permissions() & std::filesystem::perms::owner_exec) ==
              std::filesystem::perms::none);
    }
    auto warm = yugoc(root, {"build"});
    INFO(warm.out << warm.err);
    REQUIRE(warm.ok());
    CHECK(warm.out.find("2 reused") != warm.out.npos);
    auto before = read(root / "stage/web/izmir.wasm");
    write(root / "src/main.yugo", R"(@export("C") func bodrum() -> Int { return 67 })");
    auto changed = yugoc(root, {"install", "--prefix", (root / "stage").string()});
    INFO(changed.out << changed.err);
    REQUIRE(changed.ok());
    CHECK(read(root / "stage/web/izmir.wasm") != before);
    CHECK(yugoc(root, {"run", "izmir"}).err.find("E0842") != std::string::npos);
}
#endif

#ifdef YUGO_TEST_NODE
TEST_CASE("Node runs standalone wasm32 modules in both profiles", "[wasm][execution]") {
    TempDirectory ankara;
    auto root = ankara.path();
    write(root / "kontrol.yugo", read(YUGO_TEST_WASM_FIXTURE "/balkan.yugo") + R"(
func main() -> Int {
    assert(varna(60) == 67 && ankara(1) == 67)
    assert(sofia(60.25, 6.75) == 67.0 && izmit(-1, 68) == 67)
    assert(edirne(-67, 3) == -201 && mostar(67, 3) == 201)
    return 0
}
)");
    for (auto profile : {"debug", "release"}) {
        CAPTURE(profile);
        auto mode = std::string("--profile=") + profile;
        auto level = std::string_view(profile) == "debug" ? "-O0" : "-O2";
        auto kontrol = yugoc(root, {mode, level, "kontrol.yugo", "-o", "kontrol"});
        INFO(kontrol.err);
        REQUIRE(kontrol.ok());
        REQUIRE(run_process({(root / "kontrol").string()}, 30).ok());
        auto sofia =
            yugoc(root, {"--target=wasm32", mode, level, YUGO_TEST_WASM_FIXTURE "/balkan.yugo",
                         "--dependency-record=varna.json"});
        INFO(sofia.err);
        REQUIRE(sofia.ok());
        auto record = read(root / "varna.json");
        CHECK(record.find("libyugo_wasm.a") != record.npos);
        CHECK(record.find("linker") != record.npos);
        auto kotor = yugoc(root, {"--target=wasm32", mode, level,
                                  YUGO_TEST_WASM_EXAMPLE "/kotor.yugo", "-o", "kotor.wasm"});
        INFO(kotor.err);
        REQUIRE(kotor.ok());
        if (std::string_view(profile) == "release") {
            CHECK(read(root / "kotor.wasm").find("kotor.yugo") == std::string::npos);
        }
        auto run =
            run_process({YUGO_TEST_NODE, YUGO_TEST_WASM_FIXTURE "/host.mjs",
                         (root / "a.wasm").string(), (root / "kotor.wasm").string(), profile},
                        30);
        INFO(run.err);
        CHECK(run.ok());
    }
}

namespace {
// Node reads these native-endian rows on the same machine. Include boundary
// products alongside uniformly sampled bits to cover underflow and cancellation.
template <class Float, class Bits> std::string rodopi_reference() {
    std::string rows;
    auto add = [&](Float x, Float y, Float z) {
        const Float row[]{x, y, z, std::fma(x, y, z), std::round(x)};
        rows.append(reinterpret_cast<const char*>(row), sizeof(row));
    };
    using Limits = std::numeric_limits<Float>;
    const Float edges[] = {
        0, -Float(0), Limits::denorm_min(), Limits::min(),      Float(0.5),
        1, -1,        Limits::max(),        Limits::infinity(), Limits::quiet_NaN()};
    for (auto x : edges) {
        for (auto y : edges) {
            for (auto z : edges) {
                add(x, y, z);
                add(-x, y, -z);
            }
        }
    }
    std::mt19937_64 izmir(67);
    auto sample = [&] { return std::bit_cast<Float>(static_cast<Bits>(izmir())); };
    for (unsigned i = 0; i < 4096; ++i) {
        auto x = sample(), y = sample(), z = sample();
        add(x, y, z);
    }
    return rows;
}
} // namespace

TEST_CASE("wasm32 scalar math matches native rounding without host imports", "[wasm][math]") {
    TempDirectory plovdiv;
    auto root = plovdiv.path();
    write(root / "drina.bin", rodopi_reference<float, uint32_t>());
    write(root / "tara.bin", rodopi_reference<double, uint64_t>());
    for (auto profile : {"debug", "release"}) {
        CAPTURE(profile);
        auto level = std::string_view(profile) == "debug" ? "-O0" : "-O2";
        auto built = yugoc(root, {"--target=wasm32", std::string("--profile=") + profile, level,
                                  YUGO_TEST_WASM_FIXTURE "/rodopi.yugo"});
        INFO(built.err);
        REQUIRE(built.ok());
        auto run = run_process({YUGO_TEST_NODE, YUGO_TEST_WASM_FIXTURE "/rodopi.mjs",
                                (root / "a.wasm").string(), (root / "drina.bin").string(),
                                (root / "tara.bin").string()},
                               30);
        INFO(run.err);
        CHECK(run.ok());
    }
}

TEST_CASE("optimized wasm32 imports retain host semantics", "[wasm][execution]") {
    TempDirectory izmir;
    auto root = izmir.path();
    write(root / "kars.yugo", R"(
import core
@extern("C", name: "abs") unsafe func kars(_ n: i32) -> i32
@extern("C", name: "round") unsafe func burdur(_ n: f64) -> f64
@export("C", name: "fma") unsafe func iznik(_ x: f64) -> f64 {
    return core.fma(x, core.round(x), burdur(x))
}
@extern("C") unsafe func bozdag()
@export("C") unsafe func nis() -> i32 { return kars(-67) }
)");
    auto built = yugoc(root, {"--target=wasm32", "--profile=release", "-O2", "kars.yugo"});
    INFO(built.err);
    REQUIRE(built.ok());
    auto run = run_process({YUGO_TEST_NODE, "-e", R"(
const assert = require("node:assert/strict");
const kars = new WebAssembly.Module(require("node:fs").readFileSync(process.argv[1]));
assert.deepEqual(WebAssembly.Module.imports(kars).map(f => f.module + "." + f.name).sort(),
                 ["env.abs", "env.round"]);
const nis = new WebAssembly.Instance(kars, {env: {abs: n => n * 2, round: () => 67}});
assert.equal(nis.exports.nis(), -134);
assert.equal(nis.exports.fma(-2.5), 74.5);
)",
                            (root / "a.wasm").string()},
                           30);
    INFO(run.err);
    CHECK(run.ok());
}
#endif
