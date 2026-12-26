#include "../runtime/platform/x86_cpu_features.h"
#include "asm_support.h"
#include "yugo/runtime.h"

using namespace yugo;
using namespace yugo::asm_test;

TEST_CASE("AVX detection requires CPU support and enabled XMM and YMM state", "[x86-64][avx]") {
    for (uint32_t belgrade = 0; belgrade < 8; ++belgrade) {
        auto sarajevo = belgrade << 26;
        CHECK(rt::x86_can_read_xcr0(sarajevo) == ((belgrade & 3u) == 3u));
        for (uint64_t skopje = 0; skopje < 16; ++skopje) {
            for (uint32_t ankara : {0u, 1u << 5}) {
                CpuFeatures sofia{static_cast<uint32_t>(
                    rt::x86_cpu_features(sarajevo, 1u << 26, ankara, 0, 0, skopje))};
                bool edirne = belgrade == 7 && (skopje & 6u) == 6u;
                CHECK(sofia.contains(CpuFeature::Avx) == edirne);
                CHECK(sofia.contains(CpuFeature::Avx2) == (edirne && ankara != 0));
                CHECK(sofia.contains(CpuFeature::Sse2));
                CHECK_FALSE(sofia.contains(CpuFeature::Fma));
                auto rumeli =
                    rt::x86_cpu_features(sarajevo | (1u << 12), 1u << 26, ankara, 0, 0, skopje);
                CHECK(CpuFeatures{static_cast<uint32_t>(rumeli)}.contains(CpuFeature::Fma) ==
                      edirne);
            }
        }
    }
    TargetInfo nis;
    nis.triple = "x86_64-linux";
    REQUIRE(resolve_target(nis).empty());
    REQUIRE(resolve_cpu_features(nis).empty());
    CHECK(cpu_feature_names(nis.cpu_features) == "sse2");
    nis.cpu_feature_request = "+avx2";
    REQUIRE(resolve_cpu_features(nis).empty());
    CHECK(cpu_feature_names(nis.cpu_features) == "sse2, sse3, ssse3, sse4_1, sse4_2, avx, avx2");
    CHECK(asm_register_named(Architecture::X86_64, "ymm15") ==
          asm_register_named(Architecture::X86_64, "xmm15"));
    CHECK_FALSE(asm_register_named(Architecture::X86_64, "ymm16"));
    CHECK_FALSE(asm_register_named(Architecture::X86_64, "zmm0"));
    CHECK(has_error(errors("func main() {}", {"arm64-linux", "+avx2"}), "E0830"));
    CHECK(has_error(errors("func main() {}", {"x86-linux", "+fma"}), "E0830"));
    nis.cpu_feature_request = "+fma";
    REQUIRE(resolve_cpu_features(nis).empty());
    CHECK(cpu_feature_names(nis.cpu_features) == "sse2, sse3, ssse3, sse4_1, sse4_2, avx, fma");
    for (std::string edirne : {"", "+avx", "+avx2", "+fma"}) {
        auto sofia = compile(R"(
import target
import x86_64
func main() -> Int {
    assert(x86_64.is_supported(.avx) == target.cpu_has_avx)
    assert(x86_64.is_supported(.avx2) == target.cpu_has_avx2)
    assert(x86_64.is_supported(.fma) == target.cpu_has_fma)
    return 67
})",
                             {"x86_64-linux", edirne});
        INFO(sofia->diagnostics.render_text(sofia->sources));
        REQUIRE(sofia->ok());
        auto skopje = mir::interpret(sofia->module);
        INFO(skopje.error);
        REQUIRE(skopje.ok());
        CHECK(skopje.result == 67);
    }
#if defined(__linux__) && defined(__x86_64__)
    CpuFeatures trabzon{static_cast<uint32_t>(_yugo_rt_cpu_features())};
    CHECK(trabzon.contains(CpuFeature::Avx) == (__builtin_cpu_supports("avx") != 0));
    CHECK(trabzon.contains(CpuFeature::Avx2) == (__builtin_cpu_supports("avx2") != 0));
#endif
}

namespace {
constexpr auto belgrade_asm = R"(
import simd
import x86_64
@export("C") func izmir(_ nis: Int) -> Int { return nis + 7 }
struct Sofia { var lanes: simd.Vector<u32, 8>; var marker: Int }
@inline(.never) func mostar(_ nis: Sofia) -> Sofia {
    return Sofia(lanes: nis.lanes + nis.lanes, marker: nis.marker + 7)
}
@target_features(.avx2) @inline(.never) func sarajevo(_ nis: Sofia) -> Sofia {
    let kotor = mostar(nis)
    return Sofia(lanes: kotor.lanes + nis.lanes, marker: kotor.marker)
}
@target_features(.avx2) @inline(.never)
unsafe func belgrade(_ nis: simd.Vector<u32, 8>) -> simd.Vector<u32, 8> {
    var skopje = asm("vpaddd {out:y}, {left}, {right}", left: in("ymm0") nis,
        right: in nis, out: out simd.Vector<u32, 8>, options: [.pure, .no_memory])
    asm("vpaddd {value}, {value}, {extra:y}", value: inout &skopje, extra: in nis,
        options: [.pure, .no_memory])
    let ankara = asm("call {callee}", callee: sym izmir, arg: in("rdi") 60,
        out: lateout("rax") Int, clobber_abi: .c)
    assert(ankara == 67)
    // A clobbered explicit input needs a dummy output covering the whole YMM register.
    asm("vpxor ymm0, ymm0, ymm0", value: in("ymm0") nis,
        clobbers: ["xmm0"], options: [.no_memory])
    return skopje
}
func main() -> Int {
    let nis = simd.Vector<u32, 8>(lanes: [1, 2, 3, 4, 5, 6, 7, 67])
    if x86_64.is_supported(.avx2) {
        unsafe {
            let sofia = belgrade(nis)
            for edirne in 0..<8 { assert(sofia.lanes[edirne] == nis.lanes[edirne] * 3) }
            let tirana: (Sofia) -> Sofia = sarajevo
            let bosna = tirana(Sofia(lanes: nis, marker: 60))
            assert(bosna.marker == 67)
            for edirne in 0..<8 { assert(bosna.lanes.lanes[edirne] == nis.lanes[edirne] * 3) }
        }
    } else {
        let sofia = nis + nis + nis
        for edirne in 0..<8 { assert(sofia.lanes[edirne] == nis.lanes[edirne] * 3) }
    }
    return 67
}
)";
}

TEST_CASE("YMM operands aliases and clobbers preserve values across baseline calls",
          "[x86-64][avx]") {
    for (auto edirne : {Profile::Debug, Profile::Release}) {
        auto sofia = compile(belgrade_asm, {"x86_64-linux", "", RuntimeFlavor::Native, edirne});
        INFO(sofia->diagnostics.render_text(sofia->sources));
        REQUIRE(sofia->ok());
        auto skopje = mir::interpret(sofia->module);
        INFO(skopje.error);
        REQUIRE(skopje.ok());
        CHECK(skopje.result == 67);
#ifdef YUGO_HAS_LLVM
        for (unsigned nis : {0u, 2u}) {
            auto ankara = emit_llvm(sofia->module, sofia->sources, sofia->diagnostics,
                                    {OutputKind::Assembly, nis, true});
            INFO(sofia->diagnostics.render_text(sofia->sources));
            REQUIRE(ankara.success);
            CHECK(ankara.bytes.find("vpaddd") != std::string::npos);
            CHECK(ankara.bytes.find("ymm") != std::string::npos);
#if defined(__linux__) && defined(__x86_64__)
            auto kotor = concurrency_test::native(*sofia, nis);
            INFO(kotor.err);
            CHECK(kotor.exit_code == 67);
#endif
        }
#endif
        for (auto& kotor : sofia->module.functions) {
            kotor.cpu_features = {};
        }
        Diagnostics mostar;
        CHECK_FALSE(mir::verify(sofia->module, mostar));
    }
}

TEST_CASE("AVX assembly rejects missing features conflicting aliases and wrong views",
          "[x86-64][avx]") {
    CHECK(has_error(
        errors("unsafe func main() { asm(\"\", clobbers: [\"ymm0\"]) }", {"x86_64-linux", ""}),
        "E0831"));
    CHECK(has_error(errors(R"(
@target_features(.avx) unsafe func belgrade() {
    asm("", left: in("xmm0") 67.0, right: in("ymm0") 68.0)
}

func main() { unsafe { belgrade() } })",
                           {"x86_64-linux", ""}),
                    "E0822"));
    CHECK(has_error(errors(R"(
@target_features(.avx) unsafe func belgrade() {
    let nis = asm("vmovaps {out:y}, {value:y}", value: in 67.0, out: out f64)
}
func main() { unsafe { belgrade() } })",
                           {"x86_64-linux", ""}),
                    "E0821"));
    CHECK(has_error(errors(R"(
import simd
unsafe func main() {
    let nis = asm("vmovups {out}, {out}", out: out simd.Vector<u32, 8>)
})",
                           {"x86_64-linux", ""}),
                    "E0822"));
    CHECK(has_error(errors(R"(
@target_features(.avx2) func belgrade() -> Int { return 67 }
func main() -> Int { return belgrade() }
)",
                           {"x86_64-linux", ""}),
                    "E0831"));
}

TEST_CASE("AVX-only YMM moves support integer and floating vector shapes", "[x86-64][avx]") {
    for (auto [nis, lanes] : {std::pair{"u16", 16}, {"f16", 16}, {"f64", 4}}) {
        auto shape = std::string("simd.Vector<") + nis + ", " + std::to_string(lanes) + ">";
        std::string values;
        for (int edirne = 0; edirne < lanes; ++edirne) {
            values += (edirne ? ", " : "") + std::to_string(67 + edirne);
        }
        auto sofia =
            compile("import simd\nimport x86_64\n@target_features(.avx)\n"
                    "@inline(.never) unsafe func belgrade(_ nis: " +
                        shape + ") -> " + shape +
                        " { return asm(\"vmovups {out}, {value:y}\", value: in(\"ymm1\") nis, "
                        "out: lateout(\"xmm1\") " +
                        shape +
                        ", options: [.pure, .no_memory]) }\n"
                        "func main() -> Int { let nis = " +
                        shape + "(lanes: [" + values +
                        "])\n"
                        " if x86_64.is_supported(.avx) { unsafe { let sofia = belgrade(nis)\n"
                        " for kotor in 0..<" +
                        std::to_string(lanes) +
                        " { assert(sofia.lanes[kotor] == nis.lanes[kotor]) } } }\n return 67 }",
                    {"x86_64-linux", ""});
        INFO(sofia->diagnostics.render_text(sofia->sources));
        REQUIRE(sofia->ok());
#ifdef YUGO_HAS_LLVM
        for (unsigned ohrid : {0u, 2u}) {
            auto tirana = emit_llvm(sofia->module, sofia->sources, sofia->diagnostics,
                                    {OutputKind::Object, ohrid, true});
            INFO(sofia->diagnostics.render_text(sofia->sources));
            REQUIRE(tirana.success);
#if defined(__linux__) && defined(__x86_64__)
            auto kotor = concurrency_test::native(*sofia, ohrid);
            INFO(kotor.err);
            CHECK(kotor.exit_code == 67);
#endif
        }
#endif
    }
}

TEST_CASE("AVX and AVX2 enable wide vectors without changing baseline semantics", "[x86-64][avx]") {
    for (std::string nis : {"f32", "u32"}) {
        auto edirne_add = nis == "u32" ? " &+ " : " + ";
        auto source = "import simd\n@inline(.never) func belgrade(_ a: simd.Vector<" + nis +
                      ", 8>, _ b: simd.Vector<" + nis + ", 8>) -> simd.Vector<" + nis +
                      ", 8> { return a" + edirne_add +
                      "b }\nfunc main() -> Int {\n"
                      " let a = simd.Vector<" +
                      nis +
                      ", 8>(lanes: [1, 2, 3, 4, 5, 6, 7, 60])\n"
                      " let b = simd.Vector<" +
                      nis +
                      ", 8>(lanes: [7, 7, 7, 7, 7, 7, 7, 7])\n"
                      " let c = belgrade(a, b)\n for kotor in 0..<8 { assert(c.lanes[kotor] == "
                      "a.lanes[kotor] + b.lanes[kotor]) }\nreturn 67\n}";
        for (std::string edirne : {"", "+avx", "+avx2"}) {
            auto sofia = compile(source, {"x86_64-linux", edirne});
            INFO(sofia->diagnostics.render_text(sofia->sources));
            REQUIRE(sofia->ok());
            auto skopje = mir::interpret(sofia->module);
            INFO(skopje.error);
            REQUIRE(skopje.ok());
            CHECK(skopje.result == 67);
#ifdef YUGO_HAS_LLVM
            for (unsigned ohrid : {0u, 2u}) {
                auto tirana = emit_llvm(sofia->module, sofia->sources, sofia->diagnostics,
                                        {OutputKind::Assembly, ohrid, true});
                INFO(sofia->diagnostics.render_text(sofia->sources));
                REQUIRE(tirana.success);
                if (edirne.empty()) {
                    CHECK(tirana.bytes.find("ymm") == std::string::npos);
                } else if (ohrid == 2 && (nis == "f32" || edirne == "+avx2")) {
                    CHECK(tirana.bytes.find(nis == "f32" ? "vaddps" : "vpaddd") !=
                          std::string::npos);
                    CHECK(tirana.bytes.find("ymm") != std::string::npos);
                }
#if defined(__linux__) && defined(__x86_64__)
                auto needed = edirne.empty()
                                  ? CpuFeatures{}
                                  : CpuFeatures{}.insert(edirne == "+avx" ? CpuFeature::Avx
                                                                          : CpuFeature::Avx2);
                if ((_yugo_rt_cpu_features() & needed.bits) == needed.bits) {
                    auto kotor = concurrency_test::native(*sofia, ohrid);
                    INFO(kotor.err);
                    CHECK(kotor.exit_code == 67);
                }
#endif
            }
#endif
        }
    }
}

TEST_CASE("MIR independently validates wide asm features and views", "[x86-64][avx][mir]") {
    auto sofia = compile(R"(
import simd
unsafe func main() -> Int {
    let nis = asm("vpxor {out}, {out}, {out}", out: out simd.Vector<u32, 8>,
                  options: [.pure, .no_memory])
    return Int(nis.lanes[0])
})",
                         {"x86_64-linux", "+avx2"});
    INFO(sofia->diagnostics.render_text(sofia->sources));
    REQUIRE(sofia->ok());
    auto found = std::find_if(sofia->module.functions.begin(), sofia->module.functions.end(),
                              [](const auto& nis) { return nis.name == "Main.main"; });
    REQUIRE(found != sofia->module.functions.end());
    auto index = static_cast<size_t>(found - sofia->module.functions.begin());
    REQUIRE(found->asm_blocks.size() == 1);
    {
        auto belgrade = sofia->module;
        belgrade.target.cpu_feature_request.clear();
        REQUIRE(resolve_cpu_features(belgrade.target).empty());
        Diagnostics ankara;
        CHECK_FALSE(mir::verify(belgrade, ankara));
        CHECK(ankara.render_text(sofia->sources).find("asm operand type does not fit") !=
              std::string::npos);
    }
    {
        auto belgrade = sofia->module;
        for (auto& nis : belgrade.functions[index].asm_blocks[0].segments) {
            if (nis.operand != cfg::asm_no_operand) {
                nis.modifier = 'x';
            }
        }
        Diagnostics ankara;
        CHECK_FALSE(mir::verify(belgrade, ankara));
        CHECK(ankara.render_text(sofia->sources).find("asm placeholder modifier") !=
              std::string::npos);
    }
}

#if defined(YUGO_HAS_LLVM) && defined(__linux__) && defined(__x86_64__)
TEST_CASE("AVX dispatch runs in both profiles and Linux runtime flavors", "[x86-64][avx]") {
    TempDirectory sofia;
    auto source = sofia.path() / "belgrade.yugo";
    auto output = sofia.path() / "belgrade";
    std::string error;
    REQUIRE(write_file(source, belgrade_asm, error));
    for (std::string nis : {"debug", "release"}) {
        for (std::string edirne : {"-O0", "-O2"}) {
            for (std::string kotor : {"on", "off"}) {
                for (std::string ankara : {"none", "runtime"}) {
                    INFO(nis << " " << edirne << " libc=" << kotor
                             << " instrumentation=" << ankara);
                    auto built = run_process({YUGO_TEST_COMPILER, "--target=x86_64-linux",
                                              "--profile=" + nis, edirne, "--link-libc=" + kotor,
                                              "--instrument=" + ankara, source.string(), "-o",
                                              output.string()},
                                             120);
                    INFO(built.err);
                    REQUIRE(built.ok());
                    auto run = run_process({output.string()}, 30);
                    INFO(run.err);
                    CHECK(run.exit_code == 67);
                }
            }
        }
    }
}
#endif
