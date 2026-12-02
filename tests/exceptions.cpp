#include "collection_support.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/environment.h"
#include "yugo/frontend.h"
#include "yugo/json.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <regex>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> compile_for(std::string_view triple, std::string source,
                                         std::string_view features = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = std::string(triple);
    options.target.cpu_feature_request = std::string(features);
    return compile({{"kotor.yugo", std::move(source)}}, options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::vector<const Diagnostic*> coded(const Compilation& c, std::string_view code) {
    std::vector<const Diagnostic*> result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            result.push_back(&d);
        }
    }
    return result;
}
#ifdef YUGO_HAS_LLVM
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
std::vector<std::string> instructions(const std::string& assembly, const std::string& symbol) {
    std::vector<std::string> result;
    std::istringstream lines(assembly);
    std::string line;
    bool inside = false;
    while (std::getline(lines, line)) {
        if (line == symbol + ":") {
            inside = true;
            continue;
        }
        if (!inside) {
            continue;
        }
        if (line.starts_with(".Lfunc_end") ||
            (!line.empty() && !std::isspace(static_cast<unsigned char>(line[0])) &&
             line.back() == ':' && line[0] != 'L' && line[0] != '.')) {
            break;
        }
        auto first = line.find_first_not_of(" \t");
        if (first == std::string::npos || line[first] == '.' || line[first] == '/' ||
            !std::isspace(static_cast<unsigned char>(line[0]))) {
            continue;
        }
        result.push_back(line.substr(first));
    }
    return result;
}
struct Driven {
    int exit;
    std::string err;
};
Driven drive(std::vector<std::string> arguments) {
    std::ostringstream out, err;
    int exit = run_driver(arguments, out, err);
    return {exit, err.str()};
}
#endif

const std::string kotor_handler = R"(import arm64
@export("C", name: "yugo_env_arm64_exception")
unsafe func kotor_exception(_ frame: *mut arm64.ExceptionFrame) {
    if frame.pointee.exception_class() == .breakpoint {
        frame.pointee.elr += 4
    }
}
@export("C", name: "kotor_boot")
unsafe func kotor_boot() {
    arm64.install_exception_vectors()
}
)";
}

TEST_CASE("naked code blocks are named only by sym operands", "[exceptions][diagnostics]") {
    struct Case {
        std::string source, message, text;
    };
    const std::string block = "@naked unsafe func kotor_block() -> Never {\n"
                              "    asm(\"\"\"\n        b .\n        \"\"\")\n}\n";
    for (const auto& ohrid : {
             Case{"@naked unsafe func kotor_block(_ x: Int) -> Never {\n    asm(\"\"\"\n"
                  "        b .\n        \"\"\")\n}\n",
                  "a naked function without @export is a code block: it takes no parameters and "
                  "returns Never (@export(\"C\") gives it a calling convention)",
                  "naked"},
             Case{"@naked unsafe func kotor_block() -> Int {\n    asm(\"\"\"\n        ret\n"
                  "        \"\"\")\n}\n",
                  "a naked function without @export is a code block: it takes no parameters and "
                  "returns Never (@export(\"C\") gives it a calling convention)",
                  "naked"},
             Case{block + "@export(\"C\", name: \"kotor_call\")\nunsafe func kotor_call() { "
                          "kotor_block() }\n",
                  "a naked code block cannot be called: it has no calling convention",
                  "kotor_block()"},
             Case{block + "@export(\"C\", name: \"kotor_value\")\nunsafe func kotor_value() { let "
                          "f: unsafe () -> Never = kotor_block }\n",
                  "a naked code block is named only by sym operands: it has no calling convention",
                  "kotor_block"},
         }) {
        CAPTURE(ohrid.source);
        auto c = compile_for("arm64-none", ohrid.source);
        INFO(c->diagnostics.render_text(c->sources));
        auto errors = coded(*c, "E0827");
        REQUIRE(errors.size() == 1);
        CHECK(errors[0]->message == ohrid.message);
        CHECK(c->sources.text(errors[0]->span) == ohrid.text);
    }
    auto called = compile_for("arm64-none", block + "@export(\"C\", name: \"kotor_call\")\n"
                                                    "unsafe func kotor_call() { kotor_block() }\n");
    auto error = coded(*called, "E0827");
    REQUIRE(error.size() == 1);
    REQUIRE(error[0]->labels.size() == 1);
    CHECK(error[0]->labels[0].message == "code block declared here");
    CHECK(error[0]->notes == std::vector<std::string>{"name it in a sym operand (`b {block}`), or "
                                                      "give it a calling convention with "
                                                      "@export(\"C\")"});
    CHECK(contains(called->diagnostics.render_json(called->sources), "\"E0827\""));
    auto named = compile_for("arm64-none", block + R"(@export("C", name: "kotor_install")
unsafe func kotor_install() -> u64 {
    return asm("adrp {v}, {t}\nadd {v}, {v}, :lo12:{t}", v: out u64, t: sym kotor_block)
}
)");
    INFO(named->diagnostics.render_text(named->sources));
    CHECK(named->ok());
}

TEST_CASE("the exception frame matches its C header", "[exceptions]") {
#if defined(__aarch64__)
    static_assert(sizeof(yugo_arm64_exception_frame) == 304);
    auto c = compile_for("arm64-none", kotor_handler);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto type = c->module.types.named("arm64.ExceptionFrame");
    REQUIRE(type);
    auto layout = c->module.types.layout(type, c->module.target);
    REQUIRE(layout);
    CHECK(layout->size == sizeof(yugo_arm64_exception_frame));
    CHECK(layout->alignment == alignof(yugo_arm64_exception_frame));
    const size_t offsets[] = {
        offsetof(yugo_arm64_exception_frame, x),    offsetof(yugo_arm64_exception_frame, sp),
        offsetof(yugo_arm64_exception_frame, elr),  offsetof(yugo_arm64_exception_frame, spsr),
        offsetof(yugo_arm64_exception_frame, esr),  offsetof(yugo_arm64_exception_frame, far),
        offsetof(yugo_arm64_exception_frame, slot), offsetof(yugo_arm64_exception_frame, reserved)};
    for (size_t i = 0; i < std::size(offsets); ++i) {
        CAPTURE(i);
        CHECK(c->module.types.field_offset(type, i, c->module.target) == offsets[i]);
    }
#else
    SKIP("the header declares the arm64 frame on arm64 hosts");
#endif
}

TEST_CASE("process builds have no vector table or masking", "[exceptions][diagnostics]") {
    for (auto call : {"arm64.install_exception_vectors()",
                      "_ = arm64.with_interrupts_masked({ [] safe consuming () -> Int in 67 })",
                      "arm64.semihosting_exit(67)"}) {
        CAPTURE(call);
        auto c =
            compile_for("arm64-macos", std::string("import arm64\nfunc main() {\n    unsafe { ") +
                                           call + " }\n}\n");
        REQUIRE(!coded(*c, "E0201").empty());
    }
    auto decoding = compile_for("arm64-macos", R"(import arm64
import raw
func main() -> Int {
    var frame = raw.zero_value<arm64.ExceptionFrame>()
    frame.esr = (0x15 << 26) | 0x43
    return Int(frame.immediate()) + 24
}
)");
    INFO(decoding->diagnostics.render_text(decoding->sources));
    CHECK(decoding->ok());
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("code blocks are emitted only when named", "[exceptions][native]") {
    auto c = compile_for("arm64-none", R"(@naked @section(".text.vectors") @align(2048)
unsafe func kotor_table() -> Never {
    asm("""
        b .
        """)
}
@naked unsafe func kotor_unused() -> Never {
    asm("""
        b .
        """)
}
@export("C", name: "kotor_install")
unsafe func kotor_install() -> u64 {
    return asm("adrp {v}, {t}\nadd {v}, {v}, :lo12:{t}", v: out u64, t: sym kotor_table)
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto object = emitted(*c, OutputKind::Object, optimization);
        bool table = false;
        for (const auto& symbol : object_audit::symbols(object)) {
            CHECK_FALSE(contains(symbol.name, "kotor_unused"));
            if (contains(symbol.name, "kotor_table")) {
                table = true;
                CHECK(symbol.binding == 0);
                CHECK(symbol.section == ".text.vectors");
            }
        }
        CHECK(table);
        for (const auto& section : object_audit::sections(object)) {
            if (section.name == ".text.vectors") {
                CHECK(section.alignment == 2048);
            }
        }
    }
}

TEST_CASE("the vector table hands every slot to the environment's handler",
          "[exceptions][native]") {
    struct Build {
        std::string_view features;
        uint32_t entry;
        std::string_view symbol;
    };
    for (const auto& build : {Build{"", 0xD104C3FF, "_exception_vectors"},
                              Build{"+simd", 0xD10D03FF, "_exception_vectors_simd"}}) {
        CAPTURE(build.features);
        auto c = compile_for("arm64-none", kotor_handler, build.features);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            CAPTURE(optimization);
            auto object = emitted(*c, OutputKind::Object, optimization);
            const object_audit::Section* vectors = nullptr;
            auto sections = object_audit::sections(object);
            for (const auto& section : sections) {
                if (section.name == ".text.vectors") {
                    vectors = &section;
                }
            }
            REQUIRE(vectors);
            CHECK(vectors->alignment == 2048);
            REQUIRE(vectors->size > 0x800);
            for (uint64_t slot = 0; slot < 16; ++slot) {
                CAPTURE(slot);
                CHECK(object_audit::read(object, vectors->offset + slot * 0x80, 4) == build.entry);
            }
            int erets = 0, saved_vectors = 0;
            for (uint64_t at = 0; at + 4 <= vectors->size; at += 4) {
                auto word = object_audit::read(object, vectors->offset + at, 4);
                erets += word == 0xD69F03E0;
                saved_vectors += (word & 0xFFC003E0) == 0xAD0003E0;
            }
            CHECK(erets == 1);
            CHECK(saved_vectors == (build.features.empty() ? 0 : 16));
            bool table = false;
            for (const auto& symbol : object_audit::symbols(object)) {
                table |=
                    contains(symbol.name, std::string(build.symbol) + "_") && symbol.binding == 0;
                CHECK_FALSE(
                    (build.features.empty() && contains(symbol.name, "_exception_vectors_simd_")));
            }
            CHECK(table);
            for (const auto& symbol : object_audit::undefined_symbols(object)) {
                CHECK(symbol == "yugo_env_trap");
            }
            bool call = false;
            for (const auto& relocation : object_audit::relocations(object)) {
                call |= relocation.section == ".rela.text.vectors" && relocation.type == 283;
            }
            CHECK(call);
        }
    }
    auto quiet = compile_for("arm64-none", R"(import arm64
@export("C", name: "kotor_level")
unsafe func kotor_level() -> u64 { return arm64.read_system_register(.currentel) }
)");
    REQUIRE(quiet->ok());
    auto object = emitted(*quiet, OutputKind::Object, 0);
    auto names = object_audit::section_names(object);
    CHECK(std::find(names.begin(), names.end(), ".text.vectors") == names.end());
    CHECK(object_audit::undefined_symbols(object).empty());
}

TEST_CASE("interrupt masking restores the mask it found", "[exceptions][codegen]") {
    auto c = compile_for("arm64-none", R"(import arm64
static let kotor_lock: arm64.IrqSpinLock<Int> = arm64.irq_spin_lock(60)
@export("C", name: "kotor_masked")
func kotor_masked(_ value: Int) -> Int {
    return arm64.with_interrupts_masked({ [value] safe consuming () -> Int in return value + 7 })
}
@export("C", name: "kotor_locked")
func kotor_locked() -> Int {
    return kotor_lock.with({ [] safe consuming (value: inout Int) -> Int in
        value += 7
        return value
    })
}
@export("C", name: "kotor_query")
func kotor_query() -> Bool { return arm64.interrupts_masked() }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto assembly = emitted(*c, OutputKind::Assembly, optimization);
        for (auto symbol : {"kotor_masked", "kotor_locked"}) {
            CAPTURE(symbol);
            auto code = instructions(assembly, symbol);
            auto find = [&](std::string_view prefix, size_t from) {
                for (size_t i = from; i < code.size(); ++i) {
                    if (code[i].starts_with(prefix)) {
                        return i;
                    }
                }
                return code.size();
            };
            auto read = find("mrs\tx", 0);
            auto mask = find("msr\tDAIFSet, #3", read);
            auto restore = find("msr\tDAIF, x", mask);
            CHECK(read < code.size());
            CHECK(mask < code.size());
            CHECK(restore < code.size());
        }
        auto query = instructions(assembly, "kotor_query");
        CHECK(std::any_of(query.begin(), query.end(),
                          [](const std::string& line) { return line.starts_with("mrs\tx"); }));
    }
}

TEST_CASE("assembler errors are reported once", "[exceptions][diagnostics][native]") {
    auto c = compile_for("arm64-none", R"(@naked @section(".text.vectors") @align(2048)
unsafe func kotor_table() -> Never {
    asm("""
        .org 0x0
        nop
        nop
        .org 0x4
        b .
        """)
}
@export("C", name: "kotor_install")
unsafe func kotor_install() -> u64 {
    return asm("adrp {v}, {t}\nadd {v}, {v}, :lo12:{t}", v: out u64, t: sym kotor_table)
}
)");
    REQUIRE(c->ok());
    auto object = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Object, 0, true});
    CHECK_FALSE(object.success);
    auto errors = coded(*c, "E0825");
    REQUIRE(errors.size() == 1);
    CHECK(contains(errors[0]->message, ".org"));
    CHECK(c->sources.text(errors[0]->span) == "0x4");
}

TEST_CASE("a missing handler fails the link with the linker's report",
          "[exceptions][native][driver]") {
    TempDirectory sarajevo;
    auto source = sarajevo.path() / "kotor.yugo";
    auto script =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/fixtures/baremetal/virt.ld";
    std::string error;
    REQUIRE(write_file(source, R"(import arm64
import raw
@naked @section(".text.boot") @export("C", name: "_start")
unsafe func kotor_start() -> Never {
    asm("""
        bl {boot}
        b .
        """, boot: sym kotor_boot)
}
@export("C", name: "kotor_boot")
unsafe func kotor_boot() { arm64.install_exception_vectors() }
@export("C", name: "yugo_env_trap")
unsafe func kotor_trap(_ site: *raw.TrapSite, _ a: u64, _ b: u64) -> Never { while true {} }
)",
                       error));
    auto image = (sarajevo.path() / "kotor.elf").string();
    auto linked = drive({"--target=arm64-none", "--linker-script=" + script.string(),
                         source.string(), "-o", image});
    INFO(linked.err);
    CHECK(linked.exit == 1);
    CHECK(contains(linked.err, "error[E0301]: native linking failed"));
    CHECK(contains(linked.err, "undefined symbol: yugo_env_arm64_exception"));
    CHECK_FALSE(contains(linked.err, "\\x0a"));
}

TEST_CASE("the stack report lists the exception handler", "[exceptions][native][driver]") {
    TempDirectory sarajevo;
    auto source = sarajevo.path() / "kotor.yugo";
    std::string error;
    REQUIRE(write_file(source, kotor_handler, error));
    auto report = sarajevo.path() / "kotor.stack.json";
    auto built = drive({"--target=arm64-none", "-c", "--stack-usage=" + report.string(),
                        source.string(), "-o", (sarajevo.path() / "kotor.o").string()});
    INFO(built.err);
    REQUIRE(built.exit == 0);
    auto text = read_file(report, error);
    REQUIRE(text);
    auto document = json::parse(*text);
    REQUIRE(document.value);
    bool handler = false;
    for (const auto& function : document.value->find("functions")->items()) {
        if (function.string_field("symbol") == "yugo_env_arm64_exception") {
            handler = true;
            CHECK(function.integer_field("stack") > 0);
        }
    }
    CHECK(handler);
}
#endif
