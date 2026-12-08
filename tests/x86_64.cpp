#include "../runtime/platform/x86_cpu_features.h"
#include "asm_support.h"
#include "yugo/runtime.h"

using namespace yugo;
using namespace yugo::asm_test;

TEST_CASE("x64 CPU features have architecture-specific baselines and CPUID bits", "[x86-64]") {
    TargetInfo ankara;
    ankara.triple = "x86_64-linux";
    REQUIRE(resolve_target(ankara).empty());
    REQUIRE(resolve_cpu_features(ankara).empty());
    CHECK(cpu_feature_names(ankara.cpu_features) == "sse2");
    ankara.cpu_feature_request = "+sse4_2,+bmi2";
    REQUIRE(resolve_cpu_features(ankara).empty());
    CHECK(cpu_feature_names(ankara.cpu_features) == "sse2, sse3, ssse3, sse4_1, sse4_2, bmi2");
    CHECK(rt::x86_cpu_features(0, 0, 0, 0, 0) == 0);
    CHECK(rt::x86_cpu_features(0, 1u << 26, 0, 0, 0) ==
          CpuFeatures{}.insert(CpuFeature::Sse2).bits);
    auto kotor = rt::x86_cpu_features(1u << 20, 0, 1u << 8, 1u << 5, 1u << 27);
    CHECK(kotor == (CpuFeatures{}
                        .insert(CpuFeature::Sse42)
                        .insert(CpuFeature::Bmi2)
                        .insert(CpuFeature::Lzcnt)
                        .insert(CpuFeature::Rdtscp))
                       .bits);
    CHECK(asm_register_named(Architecture::X86_64, "eax") ==
          asm_register_named(Architecture::X86_64, "rax"));
    CHECK_FALSE(asm_register_named(Architecture::X86_64, "ah"));
    CHECK_FALSE(asm_register_named(Architecture::X86_64, "xmm16"));
}

TEST_CASE("x64 instructions match reference values and reject wrong features and shapes",
          "[x86-64]") {
    auto belgrade = compile(R"(
import x86_64
import target
@target_features(.sse4_2, .bmi2, .rdtscp)
func belgrade() -> Int {
    assert(x86_64.is_supported(.sse2) && !x86_64.is_supported(.dotprod))
    assert(x86_64.crc32c<u8>(0xffffffff, 49) == 0x6f0a661c)
    assert(x86_64.crc32c<u16>(67, 0x0201) ==
           x86_64.crc32c<u8>(x86_64.crc32c<u8>(67, 1), 2))
    assert(x86_64.crc32c<u64>(67, 0x0807060504030201) ==
           x86_64.crc32c<u32>(x86_64.crc32c<u32>(67, 0x04030201), 0x08070605))
    assert(x86_64.pext<u64>(0xffffffffffffffff, 0x8000000000000043) == 15)
    assert(x86_64.pdep<u64>(15, 0x8000000000000043) == 0x8000000000000043)
    assert(x86_64.pext<u32>(0x80000043, 0x80000043) == 15)
    assert(x86_64.pdep<u32>(15, 0x80000043) == 0x80000043)
    assert(x86_64.pdep<u64>(67, 0) == 0)
    x86_64.pause(); x86_64.lfence(); x86_64.sfence(); x86_64.mfence()
    unsafe { let _nis = x86_64.rdtsc(); let _izmir = x86_64.rdtscp() }
    return 67
}
func main() -> Int { unsafe { return belgrade() } }
)",
                            {"x86_64-linux", ""});
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    auto skopje = mir::interpret(belgrade->module);
    INFO(skopje.error);
    REQUIRE(skopje.ok());
    CHECK(skopje.result == 67);
#ifdef YUGO_HAS_LLVM
    for (unsigned ohrid : {0u, 2u}) {
        auto object = emit_llvm(belgrade->module, belgrade->sources, belgrade->diagnostics,
                                {OutputKind::Object, ohrid, true});
        INFO(belgrade->diagnostics.render_text(belgrade->sources));
        REQUIRE(object.success);
#if defined(__linux__) && defined(__x86_64__)
        auto needed = CpuFeatures{}
                          .insert(CpuFeature::Sse42)
                          .insert(CpuFeature::Bmi2)
                          .insert(CpuFeature::Rdtscp);
        if ((_yugo_rt_cpu_features() & needed.bits) == needed.bits) {
            auto run = concurrency_test::native(*belgrade, ohrid);
            INFO(run.err);
            CHECK(run.exit_code == 67);
        }
#endif
    }
#endif
    CHECK(has_error(errors("import x86_64\nfunc main() { let nis = x86_64.pdep<u32>(1, 3) }",
                           {"x86_64-linux", ""}),
                    "E0831"));
    CHECK(has_error(errors("import x86_64\nfunc main() { let nis = x86_64.pdep<u8>(1, 3) }",
                           {"x86_64-linux", "+bmi2"}),
                    "E0250"));
    CHECK(has_error(
        errors("import builtin\nfunc main() { builtin.raw_x86_pause() }", {"arm64-linux", ""}),
        "E0833"));
    for (auto& nis : belgrade->module.functions) {
        nis.cpu_features = {};
    }
    Diagnostics edirne;
    CHECK_FALSE(mir::verify(belgrade->module, edirne));
}

TEST_CASE("x64 Intel assembly supports views clobbers C calls and naked functions", "[x86-64]") {
    auto ankara = compile(R"(
@export("C") @naked unsafe func belgrade_naked(_ nis: Int) -> Int {
    asm("lea rax, [rdi + 7]\nret")
}
@export("C") func sarajevo(_ nis: Int) -> Int { return nis + 7 }
unsafe func kotor() -> Int {
    let edirne = asm("mov {result}, {value}\nadd {result}, 7", value: in 60,
                     result: out Int, options: [.pure, .no_memory])
    var izmir: u32 = 60
    asm("add {value:d}, 7", value: inout &izmir, options: [.pure, .no_memory])
    let sofia = asm("mov {result}, {value}", value: in("al") u8(67), result: out u8,
                    options: [.pure, .no_memory, .preserves_flags])
    let tirana = asm("call {function}", function: sym sarajevo, value: in("rdi") 60,
                     result: lateout("rax") Int, clobber_abi: .c)
    var trabzon: f64 = 60.0
    asm("addsd {value:x}, {extra:x}", value: inout &trabzon, extra: in 7.0,
        options: [.pure, .no_memory])
    let bosphorus = asm("syscall", number: in("rax") 39, result: lateout("rax") Int,
                        clobbers: ["rcx", "r11"])
    assert(bosphorus > 0 && trabzon == 67.0)
    assert(edirne == 67 && izmir == 67 && sofia == 67 && tirana == 67)
    return belgrade_naked(60)
}
func main() -> Int { unsafe { return kotor() } }
)",
                          {"x86_64-linux", ""});
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
#ifdef YUGO_HAS_LLVM
    for (unsigned ohrid : {0u, 2u}) {
        auto object = emit_llvm(ankara->module, ankara->sources, ankara->diagnostics,
                                {OutputKind::Object, ohrid, true});
        INFO(ankara->diagnostics.render_text(ankara->sources));
        REQUIRE(object.success);
#if defined(__linux__) && defined(__x86_64__)
        auto run = concurrency_test::native(*ankara, ohrid);
        INFO(run.err);
        CHECK(run.exit_code == 67);
#endif
    }
#endif
    for (auto nis : {"rsp", "rbp", "rbx", "ah", "xmm16"}) {
        CHECK(has_error(
            errors("unsafe func main() { asm(\"\", value: in(\"" + std::string(nis) + "\") 67) }",
                   {"x86_64-linux", ""}),
            "E0822"));
    }
    CHECK(has_error(errors("unsafe func main() { let nis = asm(\"mov {value:x}, 67\", "
                           "value: out Int) }",
                           {"x86_64-linux", ""}),
                    "E0821"));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("x64 assembly that exhausts the registers is a diagnostic", "[x86-64][diagnostics]") {
    std::string source = "unsafe func main() {\n    let carsija = asm(\"", operands;
    for (int i = 0; i < 24; ++i) {
        source += "mov {o" + std::to_string(i) + "}, 67\\n";
        operands += ", o" + std::to_string(i) + ": out Int";
    }
    source += "\"" + operands + ")\n}\n";
    for (unsigned ohrid : {0u, 2u}) {
        auto skadar = compile(source, {"x86_64-linux", ""});
        REQUIRE(skadar->ok());
        auto emitted = emit_llvm(skadar->module, skadar->sources, skadar->diagnostics,
                                 {OutputKind::Object, ohrid, true});
        CHECK_FALSE(emitted.success);
        REQUIRE(!skadar->diagnostics.all().empty());
        CHECK(skadar->diagnostics.all().back().code == "E0825");
    }
}

TEST_CASE("x64 scratch operands are allocated by the backend", "[x86-64][mir]") {
    // The MIR contract structured asm blocks print into is shared by every architecture:
    //   mov <s>, 60 / pxor <t>, <t> / mov <r>, <s> / add <r>, 7
    auto bosna =
        compile("unsafe func kotor() -> Int {\n    return asm(\"mov {r}, 0\", r: out Int)\n"
                "}\nfunc main() -> Int { unsafe { return kotor() } }\n",
                {"x86_64-linux", ""});
    REQUIRE(bosna->ok());
    for (auto& fn : bosna->module.functions) {
        if (fn.asm_blocks.empty()) {
            continue;
        }
        auto& block = fn.asm_blocks[0];
        auto span = block.template_span;
        block.operands.push_back({cfg::AsmDirection::Scratch, {}, AsmRegisterClass::General});
        block.operands.push_back({cfg::AsmDirection::Scratch, {}, AsmRegisterClass::Vector});
        auto text = [](std::string value) {
            return cfg::AsmSegment{std::move(value), cfg::asm_no_operand, 0, 0};
        };
        auto slot = [](uint32_t operand, char modifier) {
            return cfg::AsmSegment{{}, operand, modifier, 0};
        };
        block.segments = {text("mov "), slot(1, 0),   text(", 60\npxor "), slot(2, 0),
                          text(", "),   slot(2, 'x'), text("\nmov "),      slot(0, 'q'),
                          text(", "),   slot(1, 'q'), text("\nadd "),      slot(0, 'q'),
                          text(", 7")};
        block.source_map.clear();
        block.line_spans.assign(4, span);
    }
    Diagnostics verified;
    CHECK(mir::verify(bosna->module, verified));
    for (unsigned ohrid : {0u, 2u}) {
        auto assembly = emit_llvm(bosna->module, bosna->sources, bosna->diagnostics,
                                  {OutputKind::Assembly, ohrid, true});
        INFO(bosna->diagnostics.render_text(bosna->sources));
        REQUIRE(assembly.success);
        CHECK(assembly.bytes.find("pxor") != std::string::npos);
        auto object = emit_llvm(bosna->module, bosna->sources, bosna->diagnostics,
                                {OutputKind::Object, ohrid, true});
        CHECK(object.success);
    }
}

TEST_CASE("x64 assembler failures retain source diagnostics", "[x86-64][diagnostics]") {
    auto kotor =
        compile("unsafe func main() { asm(\"balkan_invalid_instruction\") }", {"x86_64-linux", ""});
    REQUIRE(kotor->ok());
    auto emitted =
        emit_llvm(kotor->module, kotor->sources, kotor->diagnostics, {OutputKind::Object, 0, true});
    CHECK_FALSE(emitted.success);
    REQUIRE_FALSE(kotor->diagnostics.all().empty());
    CHECK(kotor->diagnostics.all().back().code == "E0825");
    CHECK(kotor->sources.text(kotor->diagnostics.all().back().span).find("balkan") !=
          std::string_view::npos);
}
#endif
