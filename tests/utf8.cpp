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
func belgrade_intrinsic(_ belgrade_bytes: ReadSpan<u8>) -> Bool {
    return builtin.is_utf8(belgrade_bytes)
}
@export("C", name: "belgrade_utf8")
func belgrade_utf8(_ belgrade_pointer: *u8, _ belgrade_count: Int) -> Int {
    unsafe {
        return if belgrade_intrinsic(raw.read_span(belgrade_pointer, count: belgrade_count)) { 1 } else { 0 }
    }
}
@export("C", name: "belgrade_validate")
func belgrade_validate(_ belgrade_pointer: *u8, _ belgrade_count: Int) -> Int {
    unsafe {
        switch text.validate(raw.read_span(belgrade_pointer, count: belgrade_count)) {
        case .ok(_): return -1
        case .err(let belgrade_error):
            if belgrade_error.kind != .invalid_utf8 { return -2 }
            return belgrade_error.offset
        }
    }
}
)";

const std::string ankara_checks = R"(
import core
import builtin
import text
func ankara_reference(_ ankara_bytes: ReadSpan<u8>) -> Int {
    var ankara_at = 0
    while ankara_at < ankara_bytes.count {
        switch text.decode_scalar(ankara_bytes, at: ankara_at) {
        case .ok(let ankara_step): ankara_at = ankara_step.next
        case .err(let ankara_error): return ankara_error.offset
        }
    }
    return -1
}
func main() -> Int {
    var ankara_data: [u8; 80] = [65; 80]
    for ankara_at in [0, 1, 13, 14, 15, 16, 29, 30, 31, 32, 63, 64, 77, 78, 79] {
        for ankara_byte in [u8(0), 0x7f, 0x80, 0xbf, 0xc0, 0xc2, 0xe0, 0xed, 0xf0, 0xf4, 0xff] {
            ankara_data[ankara_at] = ankara_byte
            let ankara_bytes = core.read_span(ankara_data)
            let ankara_expected = ankara_reference(ankara_bytes)
            if builtin.is_utf8(ankara_bytes) != (ankara_expected == -1) { return 1 }
            switch text.validate(ankara_bytes) {
            case .ok(_): if ankara_expected != -1 { return 2 }
            case .err(let ankara_error): if ankara_error.offset != ankara_expected { return 3 }
            }
        }
        ankara_data[ankara_at] = 65
    }
    let ankara_valid = core.string_bytes("İstanbul Београд 東京 😀 İstanbul Београд 東京 😀 İstanbul Београд 東京 😀")
    if !builtin.is_utf8(ankara_valid) { return 4 }
    if !builtin.is_utf8(ankara_valid[0..<0]) { return 5 }
    return 67
}
)";
} // namespace

TEST_CASE("UTF-8 validation preserves scalar error offsets across profiles", "[text][utf8]") {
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

TEST_CASE("UTF-8 vector validation agrees with an independent decoder and bounded reads",
          "[text][utf8][native]") {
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
            auto bursa_link = run_process(
                {"c++", "-std=c++20", "-O2",
                 (debug_test::source_root() / "tests/fixtures/utf8_validation.cpp").string(),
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

TEST_CASE("UTF-8 validation retains scalar code generation without SIMD", "[text][utf8][codegen]") {
    for (auto sofia_target : {"arm64-linux", "x86_64-linux", "arm64-none", "arm64-linux-kernel"}) {
        CAPTURE(sofia_target);
        auto sofia = asm_test::compile(belgrade_exports, {.triple = sofia_target, .features = {}});
        INFO(sofia->diagnostics.render_text(sofia->sources));
        REQUIRE(sofia->ok());
#ifdef YUGO_HAS_LLVM
        for (unsigned sofia_opt : {0u, 2u}) {
            CAPTURE(sofia_opt);
            auto sofia_ir = concurrency_test::llvm_ir(*sofia, sofia_opt);
            CHECK(sofia_ir.find("yugo_is_utf8") != std::string::npos);
            CHECK((sofia_ir.find("<16 x i8>") != std::string::npos) == sofia->module.target.simd);
            auto sofia_output = emit_llvm(sofia->module, sofia->sources, sofia->diagnostics,
                                          {OutputKind::Assembly, sofia_opt, true});
            INFO(sofia->diagnostics.render_text(sofia->sources));
            CHECK(sofia_output.success);
        }
#endif
    }
}

TEST_CASE("MIR rejects malformed UTF-8 validation operands", "[text][utf8][mir]") {
    for (unsigned nis_case : {0u, 1u, 2u}) {
        auto nis = collection_test::compile_source(R"(
import core
import builtin
func main() -> Int { return if builtin.is_utf8(core.string_bytes("Niš")) { 67 } else { 0 } }
)");
        REQUIRE(nis->ok());
        bool nis_changed = false;
        for (auto& nis_function : nis->module.functions) {
            for (auto& nis_block : nis_function.blocks) {
                for (auto& nis_instruction : nis_block.instructions) {
                    if (nis_instruction.op != mir::Op::Raw ||
                        nis_instruction.raw != cfg::RawOp::IsUtf8) {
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
