#include "asm_support.h"
#include "yugo/project.h"

using namespace yugo;
using namespace yugo::asm_test;

TEST_CASE("targets resolve a CPU and closed feature sets", "[cpu-features]") {
    auto resolved = [](std::string triple, std::string request) {
        TargetInfo target;
        target.triple = std::move(triple);
        target.cpu_feature_request = std::move(request);
        REQUIRE(resolve_target(target).empty());
        auto error = resolve_cpu_features(target);
        return std::pair{target, error};
    };
    auto [macos, macos_error] = resolved("arm64-macos", "");
    CHECK(macos_error.empty());
    CHECK(macos.cpu == "generic");
    CHECK(cpu_feature_names(macos.cpu_features) ==
          "crc, aes, sha2, sha3, dotprod, fp16, fhm, rdm, rcpc");
    auto [linux, linux_error] = resolved("arm64-linux", "");
    CHECK(linux_error.empty());
    CHECK(linux.cpu == "generic");
    CHECK(linux.cpu_features.empty());
    auto [sbc, sbc_error] = resolved("arm64-linux", "+fhm,sha3,,+dotprod");
    CHECK(sbc_error.empty());
    CHECK(cpu_feature_names(sbc.cpu_features) == "sha2, sha3, dotprod, fp16, fhm");
    auto [m2, m2_error] = resolved("arm64-macos", "+i8mm,+bf16");
    CHECK(m2.cpu_features.contains(CpuFeature::I8mm));
    CHECK(m2.cpu_features.contains(CpuFeature::Bf16));
    CHECK(resolved("arm64-macos", "+i9mm").second.find("unknown CPU feature 'i9mm'") !=
          std::string::npos);
    CHECK(resolved("x86_64-linux", "+dotprod").second.find("not available on x86_64") !=
          std::string::npos);
    auto [x86, x86_error] = resolved("x86_64-macos", "");
    CHECK(x86_error.empty());
    CHECK(x86.cpu == "generic");
    CHECK(cpu_feature_names(x86.cpu_features) == "sse2");
    CHECK(cpu_feature_closure(CpuFeatures{}.insert(CpuFeature::Fhm)) ==
          CpuFeatures{}.insert(CpuFeature::Fhm).insert(CpuFeature::Fp16));
}

TEST_CASE("cpu_has constants follow the build's features", "[cpu-features]") {
    const std::string izmir = R"(import target
func main() -> Int {
    var score = 0
    const if target.cpu_has_dotprod { score += 60 }
    const if target.cpu_has_fhm && target.cpu_has_fp16 { score += 7 }
    const if target.cpu_has_i8mm { score += 100 }
    return score
}
)";
    for (auto [triple, features, expected] :
         {std::tuple{"arm64-macos", "", uint64_t{67}}, {"arm64-macos", "+i8mm", uint64_t{167}}, {"arm64-linux", "", uint64_t{0}},
          {"arm64-linux", "+fhm", uint64_t{7}}, {"arm64-linux", "+dotprod,+fhm", uint64_t{67}}}) {
        auto c = compile(izmir, {triple, features});
        INFO(triple << " " << features);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        CHECK(mir::interpret(c->module).result == expected);
    }
    auto bad = compile(izmir, {"arm64-macos", "+avx2"});
    REQUIRE(!bad->diagnostics.all().empty());
    CHECK(bad->diagnostics.all()[0].code == "E0830");
}

TEST_CASE("target_features is checked at calls and function values", "[cpu-features]") {
    const std::string kotor = R"(@target_features(.i8mm)
func kotor_mmla(_ x: Int) -> Int { return x + 60 }
)";
    auto plain = kotor + "func main() -> Int { return kotor_mmla(7) }\n";
    CHECK(errors(plain) == Codes{{"E0831", "kotor_mmla(7)"}});
    CHECK(errors(plain, {"arm64-macos", "+i8mm"}).empty());
    CHECK(errors(kotor + "func main() -> Int { unsafe { return kotor_mmla(7) } }\n").empty());
    CHECK(errors(kotor + "@target_features(.i8mm)\nfunc ohrid() -> Int { return kotor_mmla(7) }\n"
                         "func main() -> Int { unsafe { return ohrid() } }\n")
              .empty());
    auto repaired = fixed(plain, {}, true);
    CHECK(repaired.find("@target_features(.i8mm) func main()") != std::string::npos);
    CHECK(errors(repaired) == Codes{{"E0830", "target_features"}});
    CHECK(errors("@target_features(.dotprod)\nfunc mostar() -> Int { return 67 }\n"
                 "func main() -> Int { return mostar() }\n")
              .empty());
    CHECK(errors(kotor + R"(@target_features(.i8mm)
func skopje() -> Int {
    let pirot = { [] (x: Int) -> Int in return kotor_mmla(x) }
    return pirot(7)
}
func main() -> Int { unsafe { return skopje() } }
)")
              .empty());
    auto async_source = "import task\n" + kotor + R"(@target_features(.i8mm)
async func bitola() -> Int { return kotor_mmla(7) }
func main() -> Int { unsafe { return task.block_on(bitola()) } }
)";
    auto bitola = compile(async_source, {"arm64-macos", "+i8mm"});
    INFO(bitola->diagnostics.render_text(bitola->sources));
    REQUIRE(bitola->ok());
    CHECK(mir::interpret(bitola->module).result == 67);
    CHECK(errors(async_source).empty());
    CHECK(errors(kotor + "func main() -> Int {\n    let pointer: (Int) -> Int = kotor_mmla\n"
                         "    return pointer(7)\n}\n") == Codes{{"E0832", "kotor_mmla"}});
    CHECK(errors(kotor + "@target_features(.i8mm)\nfunc ohrid() -> Int {\n"
                         "    let pointer: (Int) -> Int = kotor_mmla\n    return pointer(7)\n}\n"
                         "func main() -> Int { unsafe { return ohrid() } }\n")
              .empty());
}

TEST_CASE("target_features names known features where callers can be checked",
          "[cpu-features][diagnostics]") {
    CHECK(errors("@target_features(.dotprd)\nfunc mostar() {}\nfunc main() {}\n") ==
          Codes{{"E0830", ".dotprd"}});
    CHECK(fixed("@target_features(.dotprd)\nfunc mostar() {}\nfunc main() {}\n") ==
          "@target_features(.dotprod)\nfunc mostar() {}\nfunc main() {}\n");
    CHECK(errors("@target_features(\"dotprod\")\nfunc mostar() {}\nfunc main() {}\n") ==
          Codes{{"E0830", "\"dotprod\""}});
    CHECK(errors("@target_features()\nfunc mostar() {}\nfunc main() {}\n") ==
          Codes{{"E0830", "target_features"}});
    CHECK(errors("@target_features(.dotprod)\nfunc main() {}\n") ==
          Codes{{"E0830", "target_features"}});
    CHECK(errors("@target_features(.dotprod) @export(\"C\")\nfunc mostar() -> Int { return 67 }\n"
                 "func main() {}\n") == Codes{{"E0830", "target_features"}});
    CHECK(errors("@test @target_features(.dotprod)\nfunc mostar() {}\nfunc main() {}\n") ==
          Codes{{"E0830", "target_features"}});
    auto requirement = errors("protocol Nis {\n    @target_features(.dotprod)\n"
                              "    func edirne() -> Int\n}\nfunc main() {}\n");
    CHECK(requirement.size() == 1);
    CHECK(has_error(requirement, "E0251"));
    CHECK(fixed("@target_features(.i8mm)\nfunc kotor() -> Int { return 67 }\n@must_use\n"
                "func ohrid() -> Int { return kotor() }\nfunc main() {}\n",
                {}, true)
              .find("@target_features(.i8mm) @must_use\nfunc ohrid()") != std::string::npos);
    auto witness = errors("protocol Nis {\n    func edirne() -> Int\n}\nstruct Pirot: Nis {\n"
                          "    @target_features(.i8mm)\n    func edirne() -> Int { return 67 }\n}\n"
                          "func main() {}\n");
    REQUIRE(witness.size() == 1);
    CHECK(witness[0].first == "E0830");
    CHECK(errors("@target_features(.dotprod)\nfunc mostar() {}\nfunc main() {}\n",
                 {"x86_64-linux", ""})
              .empty());
}

TEST_CASE("CPU features are part of the MIR and LLVM identity", "[cpu-features][mir]") {
    const std::string source = R"(@target_features(.i8mm)
func kotor_mmla(_ x: Int) -> Int { return x + 60 }
func main() -> Int { unsafe { return kotor_mmla(7) } }
)";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    CHECK(dump.find("\ncpu generic features=crc,aes,sha2,sha3,dotprod,fp16,fhm,rdm,rcpc\n") !=
          std::string::npos);
    CHECK(dump.find("Main.kotor_mmla -> i64 cpu_features=i8mm") != std::string::npos);
    auto requested = compile(source, {"arm64-macos", "+i8mm"});
    REQUIRE(requested->ok());
    CHECK(mir::module_identity(c->module) != mir::module_identity(requested->module));
    CHECK(mir::interpret(c->module).result == 67);

    auto rejected = [](mir::Module module, std::string_view reason) {
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
    };
    auto kotor = std::find_if(c->module.functions.begin(), c->module.functions.end(),
                              [](const auto& fn) { return fn.name == "Main.kotor_mmla"; });
    REQUIRE(kotor != c->module.functions.end());
    auto index = static_cast<size_t>(kotor - c->module.functions.begin());
    SECTION("an implied feature missing") {
        auto module = c->module;
        module.functions[index].cpu_features = CpuFeatures{}.insert(CpuFeature::Fhm);
        rejected(std::move(module), "invalid function CPU features");
    }
    SECTION("an unknown feature row") {
        auto module = c->module;
        module.functions[index].cpu_features.bits |= 1u << 30;
        rejected(std::move(module), "invalid function CPU features");
    }
    SECTION("a CPU other than the target's") {
        auto module = c->module;
        module.target.cpu = "apple-m1";
        rejected(std::move(module), "target identity");
    }
    SECTION("a feature set other than the target's") {
        auto module = c->module;
        module.target.cpu_features.insert(CpuFeature::I8mm);
        rejected(std::move(module), "target identity");
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("every function names the CPU and its complete features", "[cpu-features][native]") {
    const std::string source = R"(import arm64
@target_features(.i8mm)
func kotor_mmla(_ x: Int) -> Int { return x + 60 }
func main() -> Int {
    if arm64.is_supported(.i8mm) {
        unsafe { return kotor_mmla(7) }
    }
    return 67
}
)";
    auto c = compile(source);
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 0);
    const std::string build =
        "+crc,+aes,+sha2,+sha3,+dotprod,+fullfp16,+fp16fml,-i8mm,-bf16,+rdm,-lse,+rcpc";
    CHECK(ir.find("\"target-cpu\"=\"generic\" \"target-features\"=\"" + build + "\"") !=
          std::string::npos);
    CHECK(ir.find("\"target-features\"=\"+crc,+aes,+sha2,+sha3,+dotprod,+fullfp16,+fp16fml,+i8mm,"
                  "-bf16,+rdm,-lse,+rcpc\"") != std::string::npos);
    CHECK(ir.find("_yugo_rt_cpu_features") != std::string::npos);
    auto sbc = compile(source, {"arm64-linux", ""});
    REQUIRE(sbc->ok());
    auto sbc_ir = concurrency_test::llvm_ir(*sbc, 0);
    CHECK(sbc_ir.find("\"target-cpu\"=\"generic\"") != std::string::npos);
    CHECK(sbc_ir.find("\"target-features\"=\"-crc,-aes,-sha2,-sha3,-dotprod,-fullfp16,-fp16fml,"
                      "+i8mm,-bf16,-rdm,-lse,-rcpc\"") != std::string::npos);
}

TEST_CASE("half lowering follows the build's features, not a function's",
          "[cpu-features][native]") {
    const std::string source = R"(import core
@target_features(.fp16)
func trabzon(_ x: f16) -> f16 { return core.fma(x, x, x) }
func main() -> Int { unsafe { return Int(trabzon(3.0)) + 55 } }
)";
    auto sbc = compile(source, {"arm64-linux", ""});
    INFO(sbc->diagnostics.render_text(sbc->sources));
    REQUIRE(sbc->ok());
    CHECK(concurrency_test::llvm_ir(*sbc, 0).find("llvm.fma.f16") == std::string::npos);
    auto mac = compile(source);
    REQUIRE(mac->ok());
    CHECK(concurrency_test::llvm_ir(*mac, 0).find("llvm.fma.f16") != std::string::npos);
    CHECK(mir::interpret(mac->module).result == 67);
}

TEST_CASE("is_supported reports the running CPU natively and the build in the interpreter",
          "[cpu-features][native]") {
    const std::string source = R"(import arm64
func main() -> Int {
    var bits = 60
    if arm64.is_supported(.dotprod) { bits += 1 }
    if arm64.is_supported(.i8mm) { bits += 2 }
    if arm64.is_supported(.bf16) { bits += 4 }
    return bits
}
)";
    int host = 61 + (host_reports("hw.optional.arm.FEAT_I8MM") ? 2 : 0) +
               (host_reports("hw.optional.arm.FEAT_BF16") ? 4 : 0);
    for (auto optimization : {0u, 2u}) {
        auto c = compile(source);
        REQUIRE(c->ok());
        CHECK(mir::interpret(c->module).result == 61);
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == host);
    }
    auto requested = compile(source, {"arm64-macos", "+i8mm"});
    REQUIRE(requested->ok());
    CHECK(mir::interpret(requested->module).result == 63);
}
#endif

TEST_CASE("manifests request CPU features", "[cpu-features][project]") {
    Sources sources;
    Diagnostics diagnostics{16};
    auto file = sources.add("/projects/ohrid/yugo.toml",
                            "[package]\nname = \"ohrid\"\nversion = \"0.1.0\"\n"
                            "[build]\ncpu-features = [\"i8mm\", \"bf16\"]\n");
    auto manifest = project::parse_manifest(sources, file, "/projects/ohrid/yugo.toml",
                                            project::ManifestRole::Root, diagnostics);
    INFO(diagnostics.render_text(sources));
    REQUIRE(manifest);
    CHECK(manifest->build.cpu_features == std::vector<std::string>{"i8mm", "bf16"});
}

TEST_CASE("foreign CPU implementations require architecture selection", "[cpu-features][bulga]") {
    const std::string source = R"(
import target
@target_features(.avx2)
func drina() -> Int {
    unsafe { return asm -> (izmir: Int) { mov izmir, #67 } }
}
)";
    auto dispatch = source + R"(
func main() -> Int {
    const if target.is_x86_64 { unsafe { return drina() } } else { return 67 }
}
)";
    for (auto build : {Build{"arm64-macos", ""}, Build{"x86_64-linux", ""}}) {
        auto c = compile(dispatch, build);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        CHECK(mir::interpret(c->module).result == 67);
        CHECK(std::ranges::any_of(c->module.functions, [](const auto& f) {
                  return f.name == "Main.drina";
              }) == (build.triple == "x86_64-linux"));
    }
    for (auto use : {"drina()", "unsafe { drina() }", "unsafe { let kars = drina }"}) {
        CHECK(has_error(errors(source + "func main() { " + use + " }"), "E0830"));
    }
    CHECK(has_error(errors("@target_features(.avx2, .dotprod) func nis() {}"), "E0830"));
    CHECK(has_error(errors(source + "func main() { drina() }", {"x86_64-linux", ""}), "E0831"));

    const std::string paired = R"(
@target_features(.avx2) @reference(izmir) func varna() -> Int { return 0 }
func main() -> Int { return varna() }
)";
    const std::string fallback = "func izmir() -> Int { return 67 }";
    auto arm = compile(paired + fallback);
    INFO(arm->diagnostics.render_text(arm->sources));
    REQUIRE(arm->ok());
    CHECK(mir::interpret(arm->module).result == 67);
    CHECK(has_error(errors(paired + "@target_features(.i8mm) " + fallback), "E0831"));
    CHECK(has_error(errors(paired + "@target_features(.avx2) " + fallback), "E0830"));
}
