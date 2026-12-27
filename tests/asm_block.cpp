#include "asm_support.h"
#include "yugo/format.h"

using namespace yugo;
using namespace yugo::asm_test;

namespace {
// Scratch registers, implicit inputs, a lane view and an immediate.
const char* plovdiv = R"(unsafe func plovdiv(_ a: u64, _ b: u64) -> u64 {
    return asm -> (sum: u64) {
        var lanes: v
        var low: x
        dup lanes.2d, a
        umov low, lanes.d[1]
        add sum, low, b
        add sum, sum, #7
    }
}
func main() -> Int { unsafe { return Int(plovdiv(40, 20)) } }
)";
// The implicit GPR view follows the lane width, including with a u64 source.
const char* skopje = R"(unsafe func skopje(_ vardar: u64) -> u32 {
    return asm -> (izmir: u32) {
        var nis: v
        dup nis.16b, vardar
        umov izmir, nis.b[15]
    }
}
func main() -> Int { unsafe { return Int(skopje(323)) } }
)";
// Initialised registers, a named label, a post-indexed load and a flag-setting loop.
const char* dubrovnik = R"(unsafe func dubrovnik(_ p: *u8, _ n: Int) -> u64 {
    return asm -> (total: u64) {
        var cursor: x = p
        var left: x = n
        var byte: x
        mov total, #0
    again:
        ldrb byte.w, [cursor], #1
        add total, total, byte
        subs left, left, #1
        b.ne again
    }
}
func main() -> Int {
    let izmir: [u8; 4] = [10, 20, 30, 7]
    unsafe { return Int(dubrovnik(&izmir[0], 4)) }
}
)";
// Compile-time regions select and repeat instructions; `#expr` folds per iteration.
const char* bursa = R"(unsafe func bursa() -> u64 {
    return asm -> (total: u64) {
        mov total, #0
        const for step in 0..<4 {
            const if step % 2 == 0 {
                add total, total, #(step * 10 + 3)
            } else {
                add total, total, #(step + 16)
            }
        }
        add total, total, #5
    }
}
func main() -> Int { unsafe { return Int(bursa()) } }
)";
// A generic function expands its block once per instance.
const char* edirne = R"(unsafe func edirne<const N: Int>(_ base: u64) -> u64 {
    return asm -> (r: u64) {
        add r, base, #(N + 7)
        const if N > 50 {
            sub r, r, #10
        }
    }
}
func main() -> Int { unsafe { return Int(edirne<60>(5) + edirne<3>(0) - 5) } }
)";
// A fragment takes registers, a constant and a label; its own scratch register is reused.
const char* baklava = R"(asm func baklava(acc: x, const layer: Int, done: label) {
    var syrup: x
    var nuts: v
    movi nuts.16b, #layer
    umov syrup.w, nuts.b[3]
    add acc, acc, syrup
    cbz acc, done
}
unsafe func kotor() -> u64 {
    return asm -> (total: u64) {
        mov total, #7
        const for layer in 0..<3 {
            baklava(total, 20, finish)
        }
    finish:
    }
}
func main() -> Int { unsafe { return Int(kotor()) } }
)";
// A Bool arrives as 0 or 1 in a 32-bit view.
const char* cevapi = R"(unsafe func cevapi(_ onions: Bool, _ plain: Bool) -> u64 {
    return asm -> (portion: u64) {
        mov portion, #60
        cbz onions, served
        add portion, portion, #7
        cbz plain, served
        add portion, portion, #100
    served:
    }
}
func main() -> Int { unsafe { return Int(cevapi(true, false)) } }
)";
// A register list needs consecutive machine registers, which pins provide.
const char* mostar = R"(unsafe func mostar(_ p: *mut u8) -> u64 {
    return asm -> (r: u64) {
        var first: v("v1")
        var second: v("v2")
        ld1 {first.16b, second.16b}, [p]
        umov r.w, second.b[0]
    }
}
func main() -> Int {
    var bridge: [u8; 32] = [0; 32]
    bridge[16] = 67
    unsafe { return Int(mostar(&bridge[0])) }
}
)";
std::string in_block(const std::string& body, const std::string& results = "(r: u64)") {
    return "unsafe func kotor(_ a: u64, _ p: *mut u64) -> u64 {\n    return asm -> " + results +
           " {\n" + body + "\n    }\n}\nfunc main() {}\n";
}
}

TEST_CASE("asm blocks parse into instructions and operands", "[asm-block][parser]") {
    for (auto source : {plovdiv, skopje, dubrovnik, bursa, edirne, baklava, mostar, cevapi}) {
        auto c = compile(source);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok());
    }
}

TEST_CASE("the formatter keeps asm bodies as written", "[asm-block][fmt]") {
    // Hand-aligned columns and comments stay; code around the body is still formatted.
    const std::string body = "        var cursor: x = p\n        mov   total, #0   // start\n"
                             "    again:\n        ldrb  byte.w, [cursor], #1\n"
                             "        const for step in 0..<2 {\n"
                             "            ld1 {first.16b, second.16b}, [p]\n        }\n"
                             "        b.ne  again\n";
    const std::string tidy = "unsafe func dubrovnik(_ p: *u8, _ n: Int) -> u64 {\n"
                             "    return asm -> (total: u64) {\n" +
                             body + "    }\n}\n";
    const std::string loose = "unsafe func dubrovnik(_ p: *u8,_ n: Int)->u64 {\n"
                              "    return asm -> (total: u64) {\n" +
                              body + "    }\n}\n";
    for (const auto& source : {tidy, loose}) {
        auto formatted = format::format_source("balkan-asm.yugo", source);
        INFO(formatted->diagnostics.render_text(formatted->sources));
        REQUIRE(formatted->ok());
        CHECK(formatted->text == tidy);
    }
    for (auto source : {plovdiv, skopje, dubrovnik, bursa, edirne, baklava, mostar, cevapi}) {
        auto formatted = format::format_source("balkan-asm.yugo", source);
        INFO(formatted->diagnostics.render_text(formatted->sources));
        REQUIRE(formatted->ok());
        auto again = format::format_source("balkan-asm.yugo", formatted->text);
        REQUIRE(again->ok());
        CHECK(again->text == formatted->text);
        auto c = compile(formatted->text);
        CHECK(c->ok());
    }
}

TEST_CASE("asm blocks print scratch operands and derive their options", "[asm-block][mir]") {
    auto c = compile(plovdiv);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    INFO(dump);
    // One result, the scratch vector and general registers, then the two implicit inputs.
    CHECK(dump.find("(out, scratch v, scratch x, in, in)") != std::string::npos);
    CHECK(dump.find("preserves_flags") != std::string::npos);
    CHECK(dump.find("no_memory") != std::string::npos);
    auto loop = compile(dubrovnik);
    REQUIRE(loop->ok());
    auto looped = mir::dump(loop->module);
    INFO(looped);
    CHECK(looped.find("readonly") != std::string::npos);
    CHECK(looped.find("preserves_flags") == std::string::npos);
    CHECK(looped.find("1:") != std::string::npos);
    CHECK(looped.find("b.ne 1b") != std::string::npos);
    // Three expansions of the fragment share one general and one vector scratch register.
    auto shared = compile(baklava);
    REQUIRE(shared->ok());
    auto fragments = mir::dump(shared->module);
    INFO(fragments);
    CHECK(fragments.find("(out, scratch x, scratch v)") != std::string::npos);
    CHECK(fragments.find("cbz {0:x}, 1f") != std::string::npos);
    auto pinned = compile(mostar);
    REQUIRE(pinned->ok());
    auto listed = mir::dump(pinned->module);
    INFO(listed);
    CHECK(listed.find("ld1 {{v1.16b, v2.16b}}") != std::string::npos);
    CHECK(listed.find("~v1 ~v2") != std::string::npos);
}

TEST_CASE("asm blocks carry typed steps", "[asm-block][mir]") {
    auto c = compile(dubrovnik);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    INFO(dump);
    // Operands: 0 total (out), 1 cursor and 2 left (in/out), 3 byte (scratch). Views: 1 is x,
    // 2 is w. The label precedes step 1; `b.ne` (condition 1) returns to it.
    CHECK(dump.find("steps {mov %0:1 #0; ldrb %3:2 [%1:1]+ #1; add %0:1 %0:1 %3:1; "
                    "subs %2:1 %2:1 #1; b.1 ->1}") != std::string::npos);
    auto listed = compile(mostar);
    REQUIRE(listed->ok());
    auto lists = mir::dump(listed->module);
    INFO(lists);
    CHECK(lists.find("ld1 {2} $v1:9 $v2:9 [%1:1]; umov %0:2 $v2:17[0]") != std::string::npos);
    // A template block has no steps.
    auto plain = compile("unsafe func kotor() -> u64 {\n    return asm(\"mov {r}, #67\", r: out "
                         "u64)\n}\nfunc main() -> Int { unsafe { return Int(kotor()) } }\n");
    REQUIRE(plain->ok());
    CHECK(mir::dump(plain->module).find("steps {") == std::string::npos);
}

namespace {
// A loop counted down from an input, bounded for the proof generator.
const char* sebilj = R"(func sebilj(_ casa: u64) -> u64 {
    unsafe {
        return asm -> (voda: u64) {
            var left: x = casa
            mov voda, #0
        toci: unroll 16
            add voda, voda, #1
            subs left, left, #1
            b.ne toci
        }
    }
}
func main() -> Int { return Int(sebilj(67)) }
)";
}

TEST_CASE("an asm loop carries its unroll bound", "[asm-block][mir]") {
    auto c = compile(sebilj);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    INFO(dump);
    // The label precedes step 1.
    CHECK(dump.find("loops {->1 unroll 16}") != std::string::npos);
    // The bound is for proofs only: the loop runs as written.
    auto run = mir::interpret(c->module);
    INFO(run.error);
    CHECK(run.result == 67);
#ifdef YUGO_HAS_LLVM
    for (int level : {0, 2}) {
        auto native = compile(sebilj);
        REQUIRE(native->ok());
        CHECK(concurrency_test::native(*native, level).exit_code == 67);
    }
#endif
    auto bounded = [](const std::string& clause) {
        std::string source = sebilj;
        source.replace(source.find("unroll 16"), 9, clause);
        return errors(source);
    };
    CHECK(has_error(bounded("unroll 0"), "E0869"));
    CHECK(has_error(bounded("unroll 65"), "E0869"));
    CHECK(has_error(bounded("unroll casa"), "E0350"));
    CHECK(bounded("unroll 4*4").empty());
    // A label nothing branches back to has no loop to bound.
    std::string straight = sebilj;
    straight.replace(straight.find("b.ne toci"), 9, "cbz left, kraj\n        kraj:");
    CHECK(has_error(errors(straight), "E0869"));
}

TEST_CASE("asm loop clauses are checked and recorded", "[asm-block][mir][diagnostics]") {
    const std::string cesma = R"(func cesma(_ casa: u64) -> u64 {
    unsafe {
        return asm -> (voda: u64) {
            var left: x = casa
            mov voda, #0
        toci:
            invariant left >= 1
            decreases left
            add voda, voda, #1
            subs left, left, #1
            b.ne toci
        }
    }
}
func main() -> Int { return Int(cesma(67)) }
)";
    auto c = compile(cesma);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    INFO(dump);
    CHECK(dump.find("loops {->1 invariant}") != std::string::npos);
    CHECK(mir::interpret(c->module).result == 67);
    // In a verified function a clause is a Bool and a measure an integer.
    std::string broj = "@verify " + cesma;
    broj.replace(broj.find("invariant left >= 1"), 19, "invariant left");
    CHECK_FALSE(errors(broj).empty());
    CHECK(errors("@verify " + cesma).empty());
    // Each fragment expansion gets its own label and register bindings.
    const std::string komad = R"(asm func toci(voda: x, left: x) {
again:
    invariant left >= 1
    decreases left
    add voda, voda, #1
    subs left, left, #1
    b.ne again
}
func cesma(_ casa: u64) -> u64 {
    unsafe {
        return asm -> (voda: u64) {
            var left: x = casa
            mov voda, #0
            toci(voda, left)
        }
    }
}
func main() -> Int { return Int(cesma(67)) }
)";
    auto galata = compile(komad);
    REQUIRE(galata->ok());
    CHECK(mir::interpret(galata->module).result == 67);
}

TEST_CASE("the verifier rejects malformed asm loops", "[asm-block][mir][hardening]") {
    auto c = compile(sebilj);
    REQUIRE(c->ok());
    auto block_of = [](mir::Module& module) -> cfg::AsmBlock& {
        for (auto& fn : module.functions) {
            if (!fn.asm_blocks.empty()) {
                return fn.asm_blocks[0];
            }
        }
        throw std::logic_error("asm not found");
    };
    REQUIRE(block_of(c->module).loops.size() == 1);
    auto rejected = [](mir::Module module, std::string_view reason) {
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
        INFO(diagnostics.all()[0].message);
        CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
    };
    SECTION("a head nothing branches back to") {
        auto module = c->module;
        block_of(module).loops[0].head = 2;
        rejected(std::move(module), "nothing branches back to");
    }
    SECTION("a bound out of range") {
        auto module = c->module;
        block_of(module).loops[0].unroll = 0;
        rejected(std::move(module), "unroll bound is out of range");
    }
    SECTION("heads out of order") {
        auto module = c->module;
        block_of(module).loops.push_back(block_of(module).loops[0]);
        rejected(std::move(module), "not in ascending order");
    }
}

TEST_CASE("the verifier rejects malformed asm steps", "[asm-block][mir][hardening]") {
    auto c = compile(dubrovnik);
    REQUIRE(c->ok());
    auto block_of = [](mir::Module& module) -> cfg::AsmBlock& {
        for (auto& fn : module.functions) {
            if (!fn.asm_blocks.empty()) {
                return fn.asm_blocks[0];
            }
        }
        throw std::logic_error("asm not found");
    };
    REQUIRE(block_of(c->module).steps.size() == 5);
    auto rejected = [](mir::Module module, std::string_view reason) {
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
        INFO(diagnostics.all()[0].message);
        CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
    };
    SECTION("an unknown opcode") {
        auto module = c->module;
        block_of(module).steps[0].opcode = UINT16_MAX;
        rejected(std::move(module), "unknown arm64 opcode");
    }
    SECTION("operands outside the block") {
        auto module = c->module;
        block_of(module).steps[4].first = 1000;
        rejected(std::move(module), "operands lie outside");
    }
    SECTION("a register naming no operand") {
        auto module = c->module;
        auto& block = block_of(module);
        block.step_operands[block.steps[0].first].reg.operand = 67;
        rejected(std::move(module), "names no operand");
    }
    SECTION("a vector view of a general register") {
        auto module = c->module;
        auto& block = block_of(module);
        block.step_operands[block.steps[0].first].reg.view = 9;
        rejected(std::move(module), "view does not fit its class");
    }
    SECTION("a label past the last step") {
        auto module = c->module;
        auto& block = block_of(module);
        block.step_operands[block.steps[4].first].value = 6;
        rejected(std::move(module), "label names no step");
    }
    SECTION("steps out of line order") {
        auto module = c->module;
        std::swap(block_of(module).steps[1], block_of(module).steps[2]);
        rejected(std::move(module), "out of line order");
    }
    SECTION("a post-index with nothing after it") {
        auto module = c->module;
        auto& block = block_of(module);
        block.steps[1].count = 2;
        rejected(std::move(module), "no step operand after it");
    }
    SECTION("steps on a template block") {
        auto module = c->module;
        block_of(module).line_spans.clear();
        rejected(std::move(module), "steps on a template block");
    }
}

TEST_CASE("asm blocks report their mistakes", "[asm-block][diagnostics]") {
    CHECK(errors("func kotor() -> u64 {\n    return asm -> (r: u64) {\n        mov r, #67\n    "
                 "}\n}\nfunc main() {}\n")
              .at(0)
              .first == "E0210");
    auto misspelled = in_block("        eorr r, a, a");
    CHECK(errors(misspelled) == Codes{{"E0861", "eorr"}});
    CHECK(fixed(misspelled, {}, true) == in_block("        eor r, a, a"));
    CHECK(errors(in_block("        bl r")) == Codes{{"E0861", "bl"}});
    CHECK(errors(in_block("        add r, a, a\n        add a, a, #1")) == Codes{{"E0863", "a"}});
    CHECK(errors(in_block("        ldr r, [p], #8")) == Codes{{"E0863", "p"}});
    CHECK(errors(in_block("        mov x9, a\n        mov r, a")) == Codes{{"E0862", "x9"}});
    CHECK(errors(in_block("        var t: q\n        mov r, a")) == Codes{{"E0862", "var t: q"}});
    CHECK(errors(in_block("        var t: v\n        mov r, t")) == Codes{{"E0862", "t"}});
    CHECK(errors(in_block("        mov r, a.16b")) == Codes{{"E0862", "a.16b"}});
    CHECK(errors(in_block("        var t: x(\"x18\")\n        mov r, a")).at(0).first == "E0862");
    CHECK(errors(in_block("        var first: v\n        var second: v\n        ld1 {first.16b, "
                          "second.16b}, [p]\n        mov r, a")) ==
          Codes{{"E0864", "first.16b"}, {"E0864", "second.16b"}});
    CHECK(errors(in_block("        var first: v(\"v1\")\n        var second: v(\"v3\")\n        "
                          "ld1 {first.16b, second.16b}, [p]\n        mov r, a")) ==
          Codes{{"E0864", "second.16b"}});
    CHECK(errors(in_block("        mov r, a\n        b nowhere")) == Codes{{"E0865", "nowhere"}});
    CHECK(errors(in_block("    here:\n    here:\n        mov r, a")) == Codes{{"E0865", "here"}});
    CHECK(errors(in_block("        const if true {\n        inner:\n        }\n        mov r, a\n"
                          "        b inner")) == Codes{{"E0865", "inner"}});
    CHECK(errors(in_block("        let t: x\n        mov r, a")).at(0).first == "E0860");
    CHECK(errors(in_block("        const if true {\n            var t: x = a\n        }\n        "
                          "mov r, a"))
              .at(0)
              .first == "E0860");
    CHECK(errors("unsafe func kotor() -> u64 {\n    return asm(.readonly) -> (r: u64) {\n        "
                 "mov r, #67\n    }\n}\nfunc main() {}\n")
              .at(0)
              .first == "E0823");
    // A store through an input pointer reads the pointer; it does not write the register.
    CHECK(errors(in_block("        mov r, a\n        str r, [p]")).empty());
    CHECK(errors("unsafe func kotor(_ p: *mut u64) -> u64 {\n    return asm(.pure) -> (r: u64) "
                 "{\n        mov r, #67\n        str r, [p]\n    }\n}\nfunc main() {}\n")
              .at(0)
              .first == "E0823");
    CHECK(errors(in_block("        mov r, #67"), {"riscv64-linux", ""}).at(0).first == "E0867");
    CHECK(errors("unsafe func kotor(_ hot: Bool) -> Bool {\n    return asm -> (r: Bool) {\n        "
                 "mov r, hot\n    }\n}\nfunc main() {}\n")
              .at(0)
              .first == "E0862");
    // Outside an asm block a vector arrangement is the malformed integer it always was.
    CHECK(errors("func main() -> Int {\n    let ohrid = (1, 2)\n    return ohrid.16b\n}\n")
              .at(0)
              .first == "E0109");
}

TEST_CASE("asm fragments are checked at each expansion", "[asm-block][diagnostics]") {
    auto with = [](const std::string& fragment, const std::string& body) {
        return fragment + "\nunsafe func kotor(_ a: u64) -> u64 {\n    return asm -> (r: u64) {\n" +
               body + "\n    }\n}\nfunc main() {}\n";
    };
    CHECK(errors(with("", "        lokum(r)")) == Codes{{"E0866", "lokum"}});
    CHECK(errors(with("asm func lokum(t: x) {\n    lokum(t)\n}", "        lokum(r)")) ==
          Codes{{"E0866", "lokum(t)"}});
    CHECK(errors(with("asm func lokum(t: x, u: x) {\n    mov t, u\n}", "        lokum(r)")) ==
          Codes{{"E0866", "lokum(r)"}});
    CHECK(errors(with("asm func lokum(t: v) {\n    movi t.16b, #1\n}", "        lokum(r)")) ==
          Codes{{"E0866", "r"}});
    // A fragment cannot reach the caller's values except through its parameters.
    CHECK(errors(with("asm func lokum(t: x) {\n    mov t, a\n}", "        lokum(r)")) ==
          Codes{{"E0866", "a"}});
    CHECK(errors(with("asm func lokum(t: x) {\n    mov t, #1\n}\nasm func lokum(t: x) {\n    mov "
                      "t, #2\n}",
                      "        lokum(r)"))
              .at(0)
              .first == "E0866");
    // An input passed to a fragment is still an input there.
    CHECK(errors(with("asm func lokum(t: x) {\n    mov t, #1\n}", "        mov r, a\n        "
                                                                  "lokum(a)")) ==
          Codes{{"E0863", "t"}});
}

TEST_CASE("asm fragments follow module access rules", "[asm-block][modules]") {
    auto kafana = [](const std::string& fragments) {
        CompileOptions options;
        options.load_module = [fragments](std::string_view name) -> ModuleLoadResult {
            if (name == "kafana") {
                return {{{"kafana/rakija.yugo", fragments}}, {}};
            }
            return {{}, "unknown module"};
        };
        return compile_for_host(
            {{"main.yugo", "import kafana\nunsafe func kotor() -> u64 {\n    return asm -> (r: "
                           "u64) {\n        kafana.sljivovica(r, 67)\n    }\n}\n"
                           "func main() -> Int { unsafe { return Int(kotor()) } }\n"}},
            options);
    };
    auto open = kafana("public asm func sljivovica(glass: x, const proof: Int) {\n    mov glass, "
                       "#proof\n}\n");
    INFO(open->diagnostics.render_text(open->sources));
    REQUIRE(open->ok());
    CHECK(mir::dump(open->module).find("mov {0:x}, #67") != std::string::npos);
    auto closed = kafana("asm func sljivovica(glass: x, const proof: Int) {\n    mov glass, "
                         "#proof\n}\n");
    CHECK_FALSE(closed->ok());
}

TEST_CASE("an asm block warns about a register read before it is written",
          "[asm-block][diagnostics]") {
    auto c = compile(in_block("        var t: x\n        add r, a, t"));
    REQUIRE(c->ok());
    auto warned = std::count_if(c->diagnostics.all().begin(), c->diagnostics.all().end(),
                                [](const Diagnostic& d) { return d.code == "W0013"; });
    CHECK(warned == 1);
}

namespace {
// Bool parameters select code in ordinary functions and in asm blocks, and forward.
const char* skadar = R"(func ohrid<const deep: Bool>(_ base: Int) -> Int {
    const if deep {
        return base + 7
    } else {
        return base
    }
}
func prespa<const deep: Bool>(_ base: Int) -> Int {
    if deep { return ohrid<deep>(base) }
    return ohrid<false>(base) - 1
}
unsafe func skadar<const deep: Bool>(_ base: u64) -> u64 {
    return asm -> (r: u64) {
        const if deep {
            add r, base, #7
        } else {
            mov r, base
        }
    }
}
const duboko = true
func main() -> Int {
    unsafe {
        return prespa<duboko>(20) + prespa<false>(21) + Int(skadar<true>(10)) +
               Int(skadar<false>(3))
    }
}
)";
}

TEST_CASE("Bool generic parameters are explicit compile-time flags", "[asm-block][generics]") {
    auto c = compile(skadar);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    // Each instance keeps only its own arm.
    CHECK(dump.find("add {0:x}, {1:x}, #7") != std::string::npos);
    CHECK(dump.find("mov {0:x}, {1:x}") != std::string::npos);
    auto lake = [](const std::string& use) {
        return "func ohrid<const deep: Bool>(_ base: Int) -> Int { return base }\n" + use +
               "\nfunc main() {}\n";
    };
    CHECK(has_error(errors(lake("func kotor() -> Int { return ohrid<3>(1) }")), "E0250"));
    CHECK(has_error(errors(lake("func kotor() -> Int { return ohrid<Int>(1) }")), "E0250"));
    CHECK_FALSE(errors(lake("func kotor() -> Int { return ohrid(1) }")).empty());
    CHECK(has_error(errors(lake("func kotor<const deep: Bool>(_ a: [Int; deep]) {}")), "E0215"));
    CHECK(has_error(errors(lake("func kotor<const N: Int>() -> Int { return ohrid<N>(1) }")),
                    "E0250"));
    CHECK(has_error(errors(lake("struct Jezero<const deep: Bool> { let dno: Int }")), "E0250"));
    CHECK(has_error(errors(lake("func kotor<const deep: Float>() {}")), "E0250"));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("asm blocks run natively", "[asm-block][native]") {
    for (auto source :
         {plovdiv, skopje, dubrovnik, bursa, edirne, baklava, mostar, cevapi, skadar}) {
        for (unsigned ohrid : {0u, 2u}) {
            auto c = compile(source);
            INFO(source);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto run = concurrency_test::native(*c, ohrid);
            INFO(run.err);
            CHECK(run.exit_code == 67);
        }
    }
}

TEST_CASE("an asm block matches its template twin without register copies", "[asm-block][native]") {
    // The row-averaging loop of a video kernel, as a template and as a block built from a
    // fragment and a generic lane count. All three calls must produce the same pixels.
    const char* pita = R"(unsafe func template_average(_ dst: *mut u8, _ src: *u8, _ rows: Int) {
    asm("""
        mov x9, {src}
        mov x10, {dst}
        mov x11, {rows}
        1:
        ld1 {{v0.16b}}, [x9], #16
        ldr q1, [x10]
        urhadd v0.16b, v0.16b, v1.16b
        st1 {{v0.16b}}, [x10], #16
        subs x11, x11, #1
        b.ne 1b
        """, src: in src, dst: in dst, rows: in rows, clobbers: ["x9", "x10", "x11", "v0", "v1"])
}
asm func average_row(to: x, from: x, const lanes: Int) {
    var fresh, old: v
    const if lanes == 16 {
        ld1 {fresh.16b}, [from], #16
        ldr old.q, [to]
        urhadd fresh.16b, fresh.16b, old.16b
        st1 {fresh.16b}, [to], #16
    } else {
        ld1 {fresh.8b}, [from], #8
        ldr old.d, [to]
        urhadd fresh.8b, fresh.8b, old.8b
        st1 {fresh.8b}, [to], #8
    }
}
unsafe func block_average<const lanes: Int>(_ dst: *mut u8, _ src: *u8, _ rows: Int) {
    asm {
        var from: x = src
        var to: x = dst
        var left: x = rows
    row:
        average_row(to, from, lanes)
        subs left, left, #1
        b.ne row
    }
}
func main() -> Int {
    var pita: [u8; 64] = [0; 64]
    var burek: [u8; 64] = [0; 64]
    var sirnica: [u8; 64] = [0; 64]
    var zeljanica: [u8; 64] = [0; 64]
    for i in 0..<64 {
        pita[i] = u8(i)
        burek[i] = u8(i)
        sirnica[i] = u8(i)
        zeljanica[i] = u8(200 - i * 3)
    }
    let kore = zeljanica
    unsafe {
        template_average(&pita[0], &kore[0], 4)
        block_average<16>(&burek[0], &kore[0], 4)
        block_average<8>(&sirnica[0], &kore[0], 8)
    }
    for i in 0..<64 {
        if pita[i] != burek[i] || pita[i] != sirnica[i] { return 1 }
    }
    if pita[0] != 100 { return 2 }
    return 67
}
)";
    for (unsigned ohrid : {0u, 2u}) {
        auto c = compile(pita);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto run = concurrency_test::native(*c, ohrid);
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
    // The template copies its three inputs into scratch registers; the block's
    // registers are the inputs themselves.
    auto c = compile(pita);
    REQUIRE(c->ok());
    auto assembly =
        emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Assembly, 2, true});
    REQUIRE(assembly.success);
    std::vector<size_t> moves;
    const std::string start = "InlineAsm Start", end = "InlineAsm End";
    for (auto at = assembly.bytes.find(start); at != std::string::npos;
         at = assembly.bytes.find(start, at + 1)) {
        auto region = assembly.bytes.substr(at, assembly.bytes.find(end, at) - at);
        size_t count = 0;
        for (auto mov = region.find("	mov	"); mov != std::string::npos;
             mov = region.find("	mov	", mov + 1)) {
            ++count;
        }
        moves.push_back(count);
    }
    REQUIRE(moves.size() == 3);
    CHECK(moves == std::vector<size_t>{3, 0, 0});
}

TEST_CASE("an assembler error in an asm block names its instruction", "[asm-block][native]") {
    // The table knows `umov`; only the assembler knows it reads a vector lane.
    auto c = compile("unsafe func tirana(_ a: u64) -> u64 {\n    return asm -> (r: u64) {\n        "
                     "mov r, a\n        umov r, a\n    }\n}\n"
                     "func main() -> Int { unsafe { return Int(tirana(67)) } }\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Object, 0, true});
    CHECK_FALSE(emitted.success);
    REQUIRE(!c->diagnostics.all().empty());
    const auto& d = c->diagnostics.all().back();
    CHECK(d.code == "E0825");
    CHECK(c->sources.text(d.span) == "umov r, a");
}
#endif
