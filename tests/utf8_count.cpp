#include "asm_support.h"
#include "debug_support.h"

using namespace yugo;

namespace {
const std::string belgrade_exports = R"(
import core
import builtin
import raw
import text
@no_alloc
@no_trap
func belgrade_intrinsic(_ belgrade_bytes: ReadSpan<u8>) -> Int {
    return builtin.count_utf8_leads(belgrade_bytes)
}
@export("C", name: "belgrade_utf8_count")
func belgrade_utf8_count(_ belgrade_pointer: *u8, _ belgrade_count: Int) -> Int {
    unsafe {
        return belgrade_intrinsic(raw.read_span(belgrade_pointer, count: belgrade_count))
    }
}
@export("C", name: "belgrade_scalar_count")
func belgrade_scalar_count(_ belgrade_pointer: *u8, _ belgrade_count: Int) -> Int {
    unsafe {
        switch text.validate(raw.read_span(belgrade_pointer, count: belgrade_count)) {
        case .ok(let belgrade_view): return text.scalar_count(belgrade_view)
        case .err(let belgrade_error):
            if belgrade_error.kind != .invalid_utf8 { return -2 }
            return -1
        }
    }
}
)";

const std::string ankara_checks = R"(
import core
import builtin
import text
func ankara_check(_ ankara_bytes: ReadSpan<u8>) -> Bool {
    var ankara_count = 0
    for ankara_byte in ankara_bytes {
        if ankara_byte < 0x80 || ankara_byte >= 0xc0 { ankara_count += 1 }
    }
    if builtin.count_utf8_leads(ankara_bytes) != ankara_count { return false }
    switch text.validate(ankara_bytes) {
    case .err(_): return true
    case .ok(let ankara_view):
        var ankara_decoded = 0
        var ankara_at = 0
        while ankara_at < ankara_bytes.count {
            switch text.decode_scalar(ankara_bytes, at: ankara_at) {
            case .ok(let ankara_step): ankara_at = ankara_step.next
            case .err(_): return false
            }
            ankara_decoded += 1
        }
        if text.scalar_count(ankara_view) != ankara_decoded { return false }
    }
    return true
}
func main() -> Int {
    var ankara_data: [u8; 80] = [65; 80]
    for ankara_at in [0, 1, 15, 16, 31, 32, 63, 64, 79] {
        for ankara_byte in 0..<256 {
            ankara_data[ankara_at] = u8(ankara_byte)
            if !ankara_check(core.read_span(ankara_data)) { return 1 }
        }
        ankara_data[ankara_at] = 65
    }
    let ankara_valid = core.string_bytes("İstanbul Београд 東京 😀 İstanbul Београд 東京 😀 İstanbul Београд 東京 😀")
    if !ankara_check(ankara_valid) { return 2 }
    if !ankara_check(ankara_valid[0..<0]) { return 3 }
    return 67
}
)";
} // namespace

TEST_CASE("UTF-8 scalar counts agree with decoding across profiles", "[text][utf8-count]") {
    for (auto edirne_profile : {Profile::Debug, Profile::Release}) {
        auto edirne = collection_test::compile_source(ankara_checks, true, edirne_profile);
        INFO(edirne->diagnostics.render_text(edirne->sources));
        REQUIRE(edirne->ok());
        auto edirne_run = mir::interpret(edirne->module, {}, 20000000);
        INFO(edirne_run.error);
        REQUIRE(edirne_run.ok());
        CHECK(edirne_run.result == 67);
    }
}

TEST_CASE("UTF-8 scalar counting agrees with independent counts and bounded reads",
          "[text][utf8-count][native]") {
#ifdef YUGO_HAS_LLVM
    for (auto bursa_profile : {Profile::Debug, Profile::Release}) {
        auto bursa = collection_test::compile_source(belgrade_exports, true, bursa_profile);
        INFO(bursa->diagnostics.render_text(bursa->sources));
        REQUIRE(bursa->ok());
        for (unsigned bursa_opt : {0u, 2u}) {
            CAPTURE(bursa_profile, bursa_opt);
            TempDirectory bursa_directory;
            auto bursa_object = bursa_directory.path() / "bursa.o";
            auto bursa_binary = bursa_directory.path() / "bursa";
            auto bursa_output = emit_llvm(bursa->module, bursa->sources, bursa->diagnostics,
                                          {OutputKind::Object, bursa_opt, true});
            INFO(bursa->diagnostics.render_text(bursa->sources));
            REQUIRE(bursa_output.success);
            std::string bursa_error;
            REQUIRE(write_file(bursa_object, bursa_output.bytes, bursa_error));
            auto bursa_link =
                run_process({"c++", "-std=c++20", "-O2",
                             (debug_test::source_root() / "tests/fixtures/utf8_count.cpp").string(),
                             bursa_object.string(), YUGO_TEST_RUNTIME, "-o", bursa_binary.string()},
                            60);
            INFO(bursa_link.err);
            REQUIRE(bursa_link.ok());
            auto bursa_run = run_process({bursa_binary.string()}, 120);
            INFO(bursa_run.err);
            CHECK(bursa_run.exit_code == 67);
        }
    }
#else
    SKIP("native backend required");
#endif
}

TEST_CASE("UTF-8 scalar counting retains code generation without SIMD",
          "[text][utf8-count][codegen]") {
    for (auto sofia_target : {"arm64-linux", "x86_64-linux", "arm64-none", "arm64-linux-kernel"}) {
        CAPTURE(sofia_target);
        auto sofia = asm_test::compile(belgrade_exports, {.triple = sofia_target, .features = {}});
        INFO(sofia->diagnostics.render_text(sofia->sources));
        REQUIRE(sofia->ok());
#ifdef YUGO_HAS_LLVM
        for (unsigned sofia_opt : {0u, 2u}) {
            CAPTURE(sofia_opt);
            auto sofia_ir = concurrency_test::llvm_ir(*sofia, sofia_opt);
            CHECK(sofia_ir.find("yugo_count_utf8_leads") != std::string::npos);
            CHECK((sofia_ir.find("<32 x i8>") != std::string::npos) == sofia->module.target.simd);
            auto sofia_output = emit_llvm(sofia->module, sofia->sources, sofia->diagnostics,
                                          {OutputKind::Assembly, sofia_opt, true});
            INFO(sofia->diagnostics.render_text(sofia->sources));
            CHECK(sofia_output.success);
        }
#endif
    }
}

TEST_CASE("MIR rejects malformed UTF-8 counting operands", "[text][utf8-count][mir]") {
    for (unsigned nis_case : {0u, 1u, 2u}) {
        auto nis = collection_test::compile_source(R"(
import core
import builtin
func main() -> Int { return builtin.count_utf8_leads(core.string_bytes("Niš")) }
)");
        REQUIRE(nis->ok());
        bool nis_changed = false;
        for (auto& nis_function : nis->module.functions) {
            for (auto& nis_block : nis_function.blocks) {
                for (auto& nis_instruction : nis_block.instructions) {
                    if (nis_instruction.op != mir::Op::Raw ||
                        nis_instruction.raw != cfg::RawOp::CountUtf8Leads) {
                        continue;
                    }
                    if (nis_case == 0) {
                        nis_instruction.operands.clear();
                    } else if (nis_case == 1) {
                        nis_instruction.element_type.value = mir::builtin(mir::Builtin::U8).value;
                    } else {
                        nis_function.locals[nis_instruction.result.value].type =
                            mir::builtin(mir::Builtin::U32);
                    }
                    nis_changed = true;
                }
            }
        }
        REQUIRE(nis_changed);
        Diagnostics nis_diagnostics;
        CHECK_FALSE(mir::verify(nis->module, nis_diagnostics));
        REQUIRE_FALSE(nis_diagnostics.all().empty());
        CHECK(nis_diagnostics.all().front().code == "E0901");
    }
}
