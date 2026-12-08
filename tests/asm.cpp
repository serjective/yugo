#include "asm_support.h"
#include "yugo/format.h"
#include <sstream>

using namespace yugo;
using namespace yugo::asm_test;

namespace {
std::string in_unsafe(const std::string& body, const std::string& before = "") {
    return before + "unsafe func kotor(_ x: u64, _ f: f64, _ p: *mut u64) -> u64 {\n" + body +
           "\n}\nfunc main() {}\n";
}
}

TEST_CASE("asm checks its template, operands and options", "[asm][diagnostics]") {
    CHECK(errors("func kotor(_ x: u64) -> u64 {\n    return asm(\"add {r}, {a}, {a}\", a: in x, "
                 "r: out u64)\n}\nfunc main() {}\n") ==
          Codes{{"E0210", "asm(\"add {r}, {a}, {a}\", a: in x, r: out u64)"}});
    CHECK(errors(in_unsafe("    return asm(\"add {r}, \\(x)\", r: out u64)")) ==
          Codes{{"E0820", "\"add {r}, \\(x)\""}});
    CHECK(has_error(errors(in_unsafe("    return asm(\"mov {r}, {a}\", a: x, r: out u64)")),
                    "E0820"));
    CHECK(has_error(errors(in_unsafe("    return asm(\"mov {r}, {a}\", a: in x, a: in x, r: "
                                     "out u64)")),
                    "E0820"));
    std::string many = "    return asm(\"mov {r}, {o0}\", r: out u64";
    for (int i = 0; i < 64; ++i) {
        many += ", o" + std::to_string(i) + ": in x";
    }
    CHECK(has_error(errors(in_unsafe(many + ")")), "E0820"));
    auto unknown = in_unsafe("    return asm(\"add {r}, {aa}, {a}\", a: in x, r: out u64)");
    CHECK(errors(unknown) == Codes{{"E0821", "aa"}});
    CHECK(fixed(unknown) ==
          in_unsafe("    return asm(\"add {r}, {a}, {a}\", a: in x, r: out u64)"));
    CHECK(errors(in_unsafe("    return asm(\"add {r}, {1a}\", a: in x, r: out u64)")) ==
          Codes{{"E0821", "{1a}"}, {"E0821", "a"}});
    CHECK(errors(in_unsafe("    return asm(\"add {r}, {a\", a: in x, r: out u64)")) ==
          Codes{{"E0821", "{"}, {"E0821", "a"}});
    auto brace = in_unsafe("    return asm(\"add {r}, {a} }\", a: in x, r: out u64)");
    CHECK(errors(brace) == Codes{{"E0821", "}"}});
    CHECK(fixed(brace) == in_unsafe("    return asm(\"add {r}, {a} }}\", a: in x, r: out u64)"));
    CHECK(errors(in_unsafe("    return asm(\"add {r}, {a:z}\", a: in x, r: out u64)")) ==
          Codes{{"E0821", "z"}});
    auto semicolon = in_unsafe("    return asm(\"isb; mrs {r}, cntvct_el0\", r: out u64)");
    CHECK(errors(semicolon) == Codes{{"E0821", ";"}});
    CHECK(fixed(semicolon) ==
          in_unsafe("    return asm(\"isb\\n mrs {r}, cntvct_el0\", r: out u64)"));
    CHECK(errors(fixed(semicolon)).empty());
    auto raw = in_unsafe("    return asm(#\"isb; mrs {r}, cntvct_el0\"#, r: out u64)");
    CHECK(fixed(raw) == in_unsafe("    return asm(#\"isb\\#n mrs {r}, cntvct_el0\"#, r: out u64)"));
    CHECK(errors(in_unsafe("    return asm(\"\"\"\n        sarajevo: add {r}, {a}, #1\n        "
                           "\"\"\", a: in x, r: out u64)")) == Codes{{"E0821", "sarajevo"}});
    CHECK(errors(in_unsafe("    return asm(\"\"\"\n        1: add {r}, {a}, #1\n        // a; "
                           "comment\n        \"\"\", a: in x, r: out u64)"))
              .empty());
    CHECK(errors(in_unsafe("    return asm(\"mov {r}, #67\", a: in x, r: out u64)")) ==
          Codes{{"E0821", "a"}});
    CHECK(
        errors(in_unsafe("    return asm(\"mov {r}, x8\", a: in(\"x8\") x, r: out u64)")).empty());
    auto lines = errors(in_unsafe("    return asm(\"\"\"\n        add {r}, {a}, {a}\n        add "
                                  "{r}, {r}, {b}\n        \"\"\", a: in x, r: out u64)"));
    CHECK(lines == Codes{{"E0821", "b"}});
    auto unknown_register =
        errors(in_unsafe("    return asm(\"mov {r}, x8\", a: in(\"x40\") x, r: out u64)"));
    CHECK(std::find(unknown_register.begin(), unknown_register.end(),
                    std::pair<std::string, std::string>{"E0822", "\"x40\""}) !=
          unknown_register.end());
    for (auto reserved : {"x18", "x19", "x29", "fp", "sp", "xzr"}) {
        INFO(reserved);
        CHECK(has_error(errors(in_unsafe("    return asm(\"mov {r}, #1\", a: in(\"" +
                                         std::string(reserved) + "\") x, r: out u64)")),
                        "E0822"));
    }
    CHECK(has_error(errors(in_unsafe("    return asm(\"mov {r}, #1\", a: in(\"lr\") x, r: out "
                                     "u64)")),
                    "E0822"));
    CHECK(errors(in_unsafe("    return asm(\"mov {r}, #1\", r: out(\"lr\") u64)")).empty());
    CHECK(has_error(errors(in_unsafe("    return asm(\"add {r}, x0, x0\", a: in(\"x0\") x, b: "
                                     "in(\"w0\") x, r: out u64)")),
                    "E0822"));
    CHECK(has_error(errors(in_unsafe("    return asm(\"add x0, x0, x0\", a: in(\"x0\") x, r: "
                                     "out(\"x0\") u64)")),
                    "E0822"));
    CHECK(errors(in_unsafe("    return asm(\"add x0, x0, x0\", a: in(\"x0\") x, r: "
                           "lateout(\"x0\") u64)"))
              .empty());
    // A Bool is an input, passed as 0 or 1; assembly cannot produce one.
    CHECK(errors(in_unsafe("    let b = x > 3\n    return asm(\"mov {r:w}, {b}\", b: in b, r: out "
                           "u64)"))
              .empty());
    CHECK(errors(in_unsafe("    let b: Bool = asm(\"mov {r}, #1\", r: out Bool)\n    return x")) ==
          Codes{{"E0822", "r: out Bool"}});
    CHECK(has_error(errors(in_unsafe("    return asm(\"fmov {r}, {g}\", g: in(\"x0\") f, r: out "
                                     "u64)")),
                    "E0822"));
    CHECK(has_error(errors(in_unsafe("    let v: simd.Vector<f32, 3> = [1, 2, 3]\n    return "
                                     "asm(\"mov {r}, {v}\", v: in v, r: out u64)",
                                     "import simd\n")),
                    "E0822"));
    CHECK(has_error(errors(in_unsafe("    return asm(\"bl {g}\", g: sym edirne, r: out u64)",
                                     "func edirne<T>(_ v: T) {}\n")),
                    "E0822"));
    auto option = in_unsafe("    return asm(\"add {r}, {a}, {a}\", a: in x, r: out u64, options: "
                            "[.pur, .no_memory])");
    CHECK(errors(option) == Codes{{"E0823", ".pur"}});
    CHECK(fixed(option) == in_unsafe("    return asm(\"add {r}, {a}, {a}\", a: in x, r: out u64, "
                                     "options: [.pure, .no_memory])"));
    for (auto options : {"options: .pure", "options: [.no_memory, .readonly]",
                         "options: [.preserves_flags], clobber_abi: .c", "clobbers: [\"fpcr\"]",
                         "clobbers: [\"nzcv\"]", "clobber_abi: .d"}) {
        INFO(options);
        CHECK(has_error(errors(in_unsafe("    return asm(\"add {r}, {a}, {a}\", a: in x, r: out "
                                         "u64, " +
                                         std::string(options) + ")")),
                        "E0823"));
    }
    CHECK(
        has_error(errors(in_unsafe("    asm(\"nop\", options: [.pure, .no_memory])\n    return x")),
                  "E0823"));
    CHECK(has_error(
        errors(in_unsafe("    return asm(\"brk #0\", r: out u64, options: .no_return)")), "E0823"));
    CHECK(has_error(errors(in_unsafe("    asm(\"nop\", clobbers: [\"x19\"])\n    return x")),
                    "E0822"));
    CHECK(errors(in_unsafe("    asm(\"nop\", clobbers: [\"x9\", \"v0\", \"q31\"])\n    return x"))
              .empty());
    CHECK(has_error(errors(in_unsafe("    return asm(\"add {r}, {a}, {a}\", a: in x, r: out u64)"),
                           {"riscv64-linux", ""}),
                    "E0824"));
    CHECK(has_error(errors("const func kotor() -> u64 {\n    unsafe {\n        return asm(\"mov "
                           "{r}, #67\", r: out u64, options: [.pure, .no_memory])\n    }\n}\nfunc "
                           "main() {}\n"),
                    "E0351"));
    CHECK(has_error(errors("import gpu\n@kernel func kotor(_ t: gpu.ThreadInfo) {\n    unsafe {\n "
                           "       let r: u64 = asm(\"mov {r}, #67\", r: out u64, options: [.pure, "
                           ".no_memory])\n        _ = r\n    }\n}\nfunc main() {}\n"),
                    "E0603"));
}

TEST_CASE("asm keeps its spacing through the formatter and counts as a use", "[asm][fmt]") {
    const std::string source = "func main() -> Int {\n    var total = 0\n    for i in (0..<3) {\n"
                               "        total += i\n    }\n    let pirot: u64 = 67\n    unsafe {\n"
                               "        asm(\"svc #0\", n: in(\"x8\") pirot, clobber_abi: .c)\n    "
                               "}\n    return total\n}\n";
    auto formatted = format::format_source("balkan-asm.yugo", source);
    INFO(formatted->diagnostics.render_text(formatted->sources));
    REQUIRE(formatted->ok());
    CHECK(formatted->text == source);
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (const auto& d : c->diagnostics.all()) {
        CHECK(d.code != "W0002");
    }
    CHECK(errors("func main() -> Int {\n    let skopje = { [] (x: u64) -> u64 in unsafe { return "
                 "asm(\"add {r}, {a}, {a}\", a: in x, r: out u64) } }\n    return Int(skopje(3))\n"
                 "}\n")
              .empty());
}

TEST_CASE("the interpreter does not run inline assembly", "[asm]") {
    auto c =
        compile("func main() -> Int {\n    unsafe {\n        let r: u64 = asm(\"mov {r}, #67\", "
                "r: out u64)\n        return Int(r)\n    }\n}\n");
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK_FALSE(result.ok());
    CHECK(result.error.find("interpreter does not execute inline assembly") != std::string::npos);
}

TEST_CASE("the verifier rejects malformed asm", "[asm][mir][hardening]") {
    const std::string source = R"(@export("C")
func helsinki(_ x: Int) -> Int { return x * 3 }
func main() -> Int {
    unsafe {
        let (hi, lo) = asm("umulh {hi}, {a}, {b}\nmul {lo}, {a}, {b}", a: in u64(67),
                           b: in u64(1), hi: out u64, lo: out u64, options: [.pure, .no_memory])
        let r: Int = asm("bl {f}", f: sym helsinki, x: in("x0") 22, y: lateout("x0") Int,
                         clobber_abi: .c)
        return Int(lo + hi) + r - 66
    }
}
)";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto main = std::find_if(c->module.functions.begin(), c->module.functions.end(),
                             [](const auto& fn) { return fn.name == "Main.main"; });
    REQUIRE(main != c->module.functions.end());
    auto f = static_cast<size_t>(main - c->module.functions.begin());
    REQUIRE(c->module.functions[f].asm_blocks.size() == 2);
    auto find = [&](mir::Module& module, size_t block) -> mir::Instruction& {
        size_t seen = 0;
        for (auto& b : module.functions[f].blocks) {
            for (auto& in : b.instructions) {
                if (in.op == mir::Op::Asm && seen++ == block) {
                    return in;
                }
            }
        }
        throw std::logic_error("asm not found");
    };
    auto rejected = [](mir::Module module, std::string_view reason) {
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
        CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
    };
    SECTION("a block index out of range") {
        auto module = c->module;
        find(module, 0).integer = 7;
        rejected(std::move(module), "names no block");
    }
    SECTION("a reserved register") {
        auto module = c->module;
        module.functions[f].asm_blocks[1].operands[1].reg = {AsmRegisterClass::General, 18};
        rejected(std::move(module), "unusable register");
    }
    SECTION("an operand in the other register class") {
        auto module = c->module;
        module.functions[f].asm_blocks[1].operands[1].reg = {AsmRegisterClass::Vector, 0};
        rejected(std::move(module), "does not fit its register");
    }
    SECTION("a modifier of the other register class") {
        auto module = c->module;
        for (auto& segment : module.functions[f].asm_blocks[0].segments) {
            if (segment.operand != cfg::asm_no_operand) {
                segment.modifier = 'q';
            }
        }
        rejected(std::move(module), "modifier does not fit");
    }
    SECTION("pure without memory options") {
        auto module = c->module;
        module.functions[f].asm_blocks[0].options = cfg::AsmPure;
        rejected(std::move(module), "invalid asm options");
    }
    SECTION("a clobbered frame pointer") {
        auto module = c->module;
        module.functions[f].asm_blocks[1].general_clobbers |= 1u << 29;
        rejected(std::move(module), "reserved register");
    }
    SECTION("an operand count other than the block's") {
        auto module = c->module;
        find(module, 0).operands.pop_back();
        rejected(std::move(module), "operands differ");
    }
    SECTION("a sym operand that is not a function address") {
        auto module = c->module;
        auto& in = find(module, 1);
        in.operands[0] = in.operands[1];
        rejected(std::move(module), "one function address");
    }
    SECTION("a naked block in an ordinary function") {
        auto module = c->module;
        module.functions[f].asm_blocks[0].naked = true;
        rejected(std::move(module), "naked asm block");
    }
}

TEST_CASE("an asm block holds a bounded number of registers", "[asm][diagnostics]") {
    auto kapali_carsi = [](int stalls, const std::string& extra = "") {
        std::string source = "unsafe func kotor() -> u64 {\n    let dukkan = asm(\"", operands;
        for (int i = 0; i < stalls; ++i) {
            source += "mov {o" + std::to_string(i) + "}, #67\\n";
            operands += ", o" + std::to_string(i) + ": out u64";
        }
        return source + "\"" + operands + extra + ")\n    return dukkan.0\n}\nfunc main() {}\n";
    };
    CHECK(errors(kapali_carsi(26)).empty());
    auto crowded = errors(kapali_carsi(27));
    REQUIRE(crowded.size() == 1);
    CHECK(crowded[0].first == "E0820");
    // A clobber holds a register no operand may use.
    CHECK(errors(kapali_carsi(24, ", clobbers: [\"x9\", \"x10\"]")).empty());
    CHECK(has_error(errors(kapali_carsi(24, ", clobbers: [\"x9\", \"x10\", \"x11\"]")), "E0820"));
    CHECK(has_error(
        errors("import simd\nunsafe func pirot(_ a: simd.Vector<i32, 4>) {\n    "
               "asm(\"mov {a}.16b, {a}.16b\", a: in a, clobber_abi: .c)\n}\nfunc main() {}\n"),
        "E0820"));
}

namespace {
// One result and two scratch registers, printed as a structured block would print them:
//   mov x<s>, #60 / movi v<t>.16b, #7 / umov w<r>, v<t>.b[0] / add x<r>, x<r>, x<s>
std::unique_ptr<Compilation> sarajevo_scratch_block() {
    auto c =
        compile("unsafe func kotor() -> u64 {\n    return asm(\"mov {r}, #0\", r: out u64)\n}\n"
                "func main() -> Int { unsafe { return Int(kotor()) } }\n");
    REQUIRE(c->ok());
    for (auto& fn : c->module.functions) {
        if (fn.asm_blocks.empty()) {
            continue;
        }
        auto& block = fn.asm_blocks[0];
        auto span = block.template_span;
        block.operands.push_back({cfg::AsmDirection::Scratch, {}, AsmRegisterClass::General});
        block.operands.push_back({cfg::AsmDirection::Scratch, {}, AsmRegisterClass::Vector});
        auto text = [](std::string value) { return cfg::AsmSegment{std::move(value)}; };
        auto slot = [](uint32_t operand, char modifier) {
            return cfg::AsmSegment{{}, operand, modifier};
        };
        block.segments = {text("mov "),
                          slot(1, 'x'),
                          text(", #60\nmovi "),
                          slot(2, 0),
                          text(".16b, #7\numov "),
                          slot(0, 'w'),
                          text(", "),
                          slot(2, 'v'),
                          text(".b[0]\nadd "),
                          slot(0, 'x'),
                          text(", "),
                          slot(0, 'x'),
                          text(", "),
                          slot(1, 0)};
        block.source_map.clear();
        block.line_spans = {{span.file, span.begin, span.begin + 1},
                            {span.file, span.begin + 1, span.begin + 2},
                            {span.file, span.begin + 2, span.begin + 3},
                            {span.file, span.begin + 3, span.begin + 4}};
    }
    return c;
}
cfg::AsmBlock& mostar_block(mir::Module& module) {
    for (auto& fn : module.functions) {
        if (!fn.asm_blocks.empty()) {
            return fn.asm_blocks[0];
        }
    }
    throw std::logic_error("asm not found");
}
}

TEST_CASE("the verifier checks scratch operands and line spans", "[asm][mir][hardening]") {
    auto c = sarajevo_scratch_block();
    Diagnostics accepted;
    CHECK(mir::verify(c->module, accepted));
    CHECK(mir::dump(c->module).find("(out, scratch x, scratch v)") != std::string::npos);
    auto rejected = [](mir::Module module, std::string_view reason) {
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
        CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
    };
    SECTION("a scratch operand without a class") {
        auto module = c->module;
        mostar_block(module).operands[1].scratch = AsmRegisterClass::None;
        rejected(std::move(module), "not one register class");
    }
    SECTION("a scratch operand naming a register") {
        auto module = c->module;
        mostar_block(module).operands[1].reg = {AsmRegisterClass::General, 9};
        rejected(std::move(module), "not one register class");
    }
    SECTION("a value operand with a scratch class") {
        auto module = c->module;
        mostar_block(module).operands[0].scratch = AsmRegisterClass::General;
        rejected(std::move(module), "names a scratch class");
    }
    SECTION("a general view of a vector scratch register") {
        auto module = c->module;
        mostar_block(module).segments[3].modifier = 'x';
        rejected(std::move(module), "modifier does not fit");
    }
    SECTION("fewer line spans than lines") {
        auto module = c->module;
        mostar_block(module).line_spans.pop_back();
        rejected(std::move(module), "line spans differ");
    }
    SECTION("more scratch registers than the target provides") {
        auto module = c->module;
        auto& block = mostar_block(module);
        block.operands.resize(28, {cfg::AsmDirection::Scratch, {}, AsmRegisterClass::General});
        rejected(std::move(module), "more registers than the target provides");
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("asm operands work natively", "[asm][native]") {
    const std::string source = R"(import simd

@export("C")
func helsinki(_ x: Int) -> Int { return x * 3 }

// The 128-bit product: hi and lo of (2^64 - 1) * 2.
unsafe func bosphorus_mul_wide(_ x: u64, _ y: u64) -> (u64, u64) {
    return asm("""
        umulh {hi}, {a}, {b}
        mul   {lo}, {a}, {b}
        """, a: in x, b: in y, hi: out u64, lo: out u64, options: [.pure, .no_memory])
}

func main() -> Int {
    unsafe {
        let (hi, lo) = bosphorus_mul_wide(0xFFFFFFFFFFFFFFFF, 2)
        if hi != 1 || lo != 0xFFFFFFFFFFFFFFFE { return 1 }
        // Floats print in their scalar view (d for f64).
        let doubled: f64 = asm("fadd {r}, {a}, {a}", a: in 16.75, r: out f64,
                               options: [.pure, .no_memory])
        if doubled != 33.5 { return 2 }
        // A vector read and written in place.
        var total: simd.Vector<i32, 4> = [1, 2, 3, 4]
        let lanes: simd.Vector<i32, 4> = [10, 20, 30, 40]
        asm("add {acc}.4s, {acc}.4s, {v}.4s", acc: inout &total, v: in lanes,
            options: [.pure, .no_memory])
        if total.lanes[3] != 44 { return 3 }
        // Memory through a pointer operand (no memory options: it may write).
        var stored: u64 = 0
        let target: *mut u64 = &stored
        asm("str {v}, [{p}]", v: in u64(67), p: in target)
        if stored != 67 { return 4 }
        // Narrow integers arrive extended by signedness.
        let negative: i8 = -3
        let small: u8 = 200
        let wide: Int = asm("mov {r}, {a:x}", a: in negative, r: out Int, options: [.pure, .no_memory])
        let unsigned: Int = asm("mov {r}, {a:x}", a: in small, r: out Int, options: [.pure, .no_memory])
        if wide != -3 || unsigned != 200 { return 5 }
        // A call of a Yugo function, with what a C call clobbers.
        let tripled: Int = asm("bl {f}", f: sym helsinki, x: in("x0") 22, y: lateout("x0") Int,
                               clobber_abi: .c)
        if tripled != 66 { return 6 }
        // The generic timer advances.
        let first: u64 = asm("mrs {t}, cntvct_el0", t: out u64)
        var second = first
        var reads = 0
        while second == first && reads < 100000000 {
            second = asm("isb\nmrs {t}, cntvct_el0", t: out u64)
            reads += 1
        }
        if second <= first { return 7 }
        return 67
    }
}
)";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (auto optimization : {0u, 2u}) {
        INFO("O" << optimization);
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
    }
    auto assembled =
        emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Assembly, 2, true});
    REQUIRE(assembled.success);
    CHECK(assembled.bytes.find("umulh") != std::string::npos);
    CHECK(assembled.bytes.find("add.4s") != std::string::npos);
}

TEST_CASE("scratch registers are allocated and dropped", "[asm][native]") {
    for (unsigned ohrid : {0u, 2u}) {
        auto c = sarajevo_scratch_block();
        auto run = concurrency_test::native(*c, ohrid);
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
    // An assembler error in a printed block lands on the span recorded for its line.
    auto tirana = sarajevo_scratch_block();
    auto& block = mostar_block(tirana->module);
    block.segments[2].text = ", #60\nbogus ";
    auto expected = block.line_spans[1];
    auto emitted = emit_llvm(tirana->module, tirana->sources, tirana->diagnostics,
                             {OutputKind::Object, 0, true});
    CHECK_FALSE(emitted.success);
    REQUIRE(!tirana->diagnostics.all().empty());
    CHECK(tirana->diagnostics.all().back().code == "E0825");
    CHECK(tirana->diagnostics.all().back().span == expected);
}

TEST_CASE("assembler errors map into the template", "[asm][native][diagnostics]") {
    const std::string source = R"(unsafe func kotor(_ x: u64) -> u64 {
    return asm("""
        add {r}, {a}, {a}
        bogus {r}, {a}
        """, a: in x, r: out u64)
}
func main() -> Int { unsafe { return Int(kotor(3)) } }
)";
    auto c = compile(source);
    REQUIRE(c->ok());
    CHECK(concurrency_test::llvm_ir(*c, 0).find("bogus") != std::string::npos);
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Object, 0, true});
    CHECK_FALSE(emitted.success);
    REQUIRE(!c->diagnostics.all().empty());
    const auto& d = c->diagnostics.all().back();
    CHECK(d.code == "E0825");
    CHECK(c->sources.text(d.span) == "bogus");
    auto trebinje = compile(source);
    REQUIRE(trebinje->ok());
    BackendOptions parts{OutputKind::Object, 0, true};
    parts.split_codegen = true;
    parts.split_instructions = 1;
    auto split = emit_llvm(trebinje->module, trebinje->sources, trebinje->diagnostics, parts);
    CHECK_FALSE(split.success);
    REQUIRE(!trebinje->diagnostics.all().empty());
    CHECK(trebinje->diagnostics.all().back().code == "E0825");
    CHECK(trebinje->sources.text(trebinje->diagnostics.all().back().span) == "bogus");
    auto feature = compile(R"(import simd
unsafe func pirot(_ a: simd.Vector<i32, 4>) -> simd.Vector<i32, 4> {
    return asm("smmla {r}.4s, {a}.16b, {a}.16b", a: in a, r: out simd.Vector<i32, 4>)
}
func main() -> Int { unsafe { return Int(pirot([1, 2, 3, 4]).lanes[0]) } }
)");
    REQUIRE(feature->ok());
    auto failed = emit_llvm(feature->module, feature->sources, feature->diagnostics,
                            {OutputKind::Object, 0, true});
    CHECK_FALSE(failed.success);
    REQUIRE(!feature->diagnostics.all().empty());
    const auto& requires_feature = feature->diagnostics.all().back();
    CHECK(requires_feature.code == "E0825");
    CHECK(std::any_of(requires_feature.notes.begin(), requires_feature.notes.end(),
                      [](const std::string& note) {
                          return note.find("@target_features(.i8mm)") != std::string::npos;
                      }));
}

TEST_CASE("a Linux system call cross-builds", "[asm][native]") {
    const std::string source =
        R"(unsafe func edirne_write(_ fd: Int, _ bytes: *u8, _ count: Int) -> Int {
    return asm("svc #0", number: in("x8") 64, descriptor: in("x0") fd, buffer: in("x1") bytes,
               length: in("x2") count, result: lateout("x0") Int)
}
func main() -> Int {
    unsafe { return edirne_write(1, builtin.raw_string_bytes("67\n"), 3) - 3 + 67 }
}
)";
    auto c = compile("import builtin\n" + source, {"arm64-linux", ""});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 0);
    CHECK(ir.find("svc #0") != std::string::npos);
    CHECK(ir.find("{x8}") != std::string::npos);
    CHECK(ir.find("~{x18}") == std::string::npos);
    auto object = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Object, 2, true});
    CHECK(object.success);
}

TEST_CASE("naked functions have no frame", "[naked][native]") {
    const std::string source = R"(@naked @export("C", name: "edirne_add")
unsafe func edirne_add(_ a: Int, _ b: Int) -> Int {
    asm("""
        add x0, x0, x1
        ret
        """)
}
@export("C", name: "helsinki_double")
func helsinki_double(_ x: Int) -> Int { return x * 2 }
@naked @export("C", name: "ohrid_tail")
unsafe func ohrid_tail(_ x: Int) -> Int {
    asm("b {target}", target: sym helsinki_double)
}
func main() -> Int {
    unsafe {
        let pointer: unsafe (Int, Int) -> Int = edirne_add
        return edirne_add(31, 3) + pointer(1, 0) + ohrid_tail(16)
    }
}
)";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (auto optimization : {0u, 2u}) {
        INFO("O" << optimization);
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
    }
    auto assembled =
        emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Assembly, 2, true});
    REQUIRE(assembled.success);
    auto label = assembled.bytes.find("_edirne_add:");
    REQUIRE(label != std::string::npos);
    auto end = assembled.bytes.find("\tret", label);
    REQUIRE(end != std::string::npos);
    auto body = assembled.bytes.substr(label, end - label);
    CHECK(body.find("stp") == std::string::npos);
    CHECK(body.find("add\tx0, x0, x1") != std::string::npos);
    auto result = mir::interpret(c->module);
    CHECK_FALSE(result.ok());
    CHECK(result.error.find("inline assembly") != std::string::npos);
}
#endif

TEST_CASE("naked functions are exported unsafe assembly", "[naked][diagnostics]") {
    auto naked = [](const std::string& head, const std::string& body = "    asm(\"ret\")\n") {
        return head + " {\n" + body + "}\nfunc main() {}\n";
    };
    CHECK(errors(naked("@naked @export(\"C\")\nunsafe func edirne()")).empty());
    CHECK(has_error(errors(naked("@naked @export(\"C\")\nfunc edirne()")), "E0827"));
    CHECK(errors(naked("@naked\nunsafe func edirne()")) == Codes{{"E0827", "naked"}});
    CHECK(has_error(errors(naked("@naked @test @export(\"C\")\nunsafe func edirne()")), "E0827"));
    CHECK(has_error(errors(naked("@naked @target_features(.i8mm) @export(\"C\")\nunsafe func "
                                 "edirne()")),
                    "E0827"));
    CHECK(errors(naked("@naked @export(\"C\")\nunsafe func edirne()",
                       "    asm(\"nop\")\n    asm(\"ret\")\n")) == Codes{{"E0827", "naked"}});
    CHECK(errors(naked("@naked @export(\"C\")\nunsafe func edirne(_ x: u64)",
                       "    asm(\"add x0, x0, {a}\", a: in x)\n")) ==
          Codes{{"E0827", "asm(\"add x0, x0, {a}\", a: in x)"}});
    CHECK(errors(naked("@naked(1) @export(\"C\")\nunsafe func edirne()")) ==
          Codes{{"E0827", "naked"}});
    CHECK(has_error(errors(naked("struct Ohrid {\n    @naked @export(\"C\")\n    unsafe func "
                                 "edirne()",
                                 "        asm(\"ret\")\n    }\n")),
                    "E0827"));
}
