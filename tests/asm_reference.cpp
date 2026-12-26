#include "asm_support.h"

// `@reference`: an asm function and its portable twin.
using namespace yugo;
using namespace yugo::asm_test;

namespace {
const char* kafana = R"(func kafana_portable(_ a: u64, _ b: u64) -> u64 { return a + b + 7 }
@reference(kafana_portable)
func kafana(_ a: u64, _ b: u64) -> u64 {
    unsafe {
        return asm -> (r: u64) {
            add r, a, b
            add r, r, #7
        }
    }
}
func main() -> Int { return Int(kafana(40, 20)) }
)";
std::unique_ptr<Compilation> built(const std::string& source, const std::string& triple,
                                   bool references) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = triple;
    options.asm_references = references;
    return compile_for_host({{"balkan-asm.yugo", source}}, options);
}
bool lowers_asm(const Compilation& c) {
    for (const auto& function : c.module.functions) {
        if (!function.asm_blocks.empty()) {
            return true;
        }
    }
    return false;
}
std::string paired(const std::string& reference, const std::string& attribute,
                   const std::string& signature = "(_ a: u64, _ b: u64) -> u64") {
    return reference + "\n" + attribute + "\nfunc kafana" + signature +
           " {\n    unsafe { return asm -> (r: u64) { add r, a, b } }\n}\nfunc main() {}\n";
}
const std::string portable = "func kafana_portable(_ a: u64, _ b: u64) -> u64 { return a + b }";
}

TEST_CASE("a paired function is built from its asm or from its reference", "[asm-reference]") {
    // On arm64 the asm is built; the build option and a target without asm blocks use the
    // reference instead. All three compute the same value.
    auto native = built(kafana, "arm64-macos", false);
    INFO(native->diagnostics.render_text(native->sources));
    REQUIRE(native->ok());
    CHECK(lowers_asm(*native));
    CHECK(mir::interpret(native->module).result == 67);

    auto asked = built(kafana, "arm64-macos", true);
    INFO(asked->diagnostics.render_text(asked->sources));
    REQUIRE(asked->ok());
    CHECK_FALSE(lowers_asm(*asked));
    CHECK(mir::interpret(asked->module).result == 67);

    auto elsewhere = built(kafana, "x86_64-linux", false);
    INFO(elsewhere->diagnostics.render_text(elsewhere->sources));
    REQUIRE(elsewhere->ok());
    CHECK_FALSE(lowers_asm(*elsewhere));
    CHECK(mir::interpret(elsewhere->module).result == 67);

    // On a target without a dialect an unpaired block has nowhere to go.
    std::string alone = kafana;
    alone.erase(alone.find("@reference(kafana_portable)\n"), 28);
    CHECK(has_error(errors(alone, {"riscv64-linux", ""}), "E0867"));
}

TEST_CASE("a paired function passed as a value uses its reference too", "[asm-reference]") {
    const std::string source = std::string(kafana).replace(
        std::string(kafana).find("func main()"), std::string::npos,
        "func ruckaj(_ jelo: (u64, u64) -> u64) -> u64 { return jelo(40, 20) }\n"
        "func main() -> Int { return Int(ruckaj(kafana)) }\n");
    for (bool references : {false, true}) {
        auto c = built(source, "arm64-macos", references);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        CHECK(lowers_asm(*c) == !references);
        CHECK(mir::interpret(c->module).result == 67);
    }
}

TEST_CASE("@reference checks the pair", "[asm-reference][diagnostics]") {
    CHECK(errors(paired(portable, "@reference(kafana_portable)")).empty());
    CHECK(has_error(errors(paired(portable, "@reference(nepoznato)")), "E0868"));
    CHECK(has_error(errors(paired(portable, "@reference()")), "E0868"));
    CHECK(has_error(errors(paired(portable, "@reference(kafana)")), "E0868"));
    CHECK(has_error(errors(paired("func kafana_portable(_ a: u64, _ b: u32) -> u64 { return a }",
                                  "@reference(kafana_portable)")),
                    "E0868"));
    CHECK(has_error(errors(paired("func kafana_portable(_ a: u64, b: u64) -> u64 { return a }",
                                  "@reference(kafana_portable)")),
                    "E0868"));
    CHECK(has_error(errors(paired("func kafana_portable(_ a: u64) -> u64 { return a }",
                                  "@reference(kafana_portable)")),
                    "E0868"));
    CHECK(has_error(errors(paired("func kafana_portable(_ a: u64, _ b: u64) -> i64 { return 0 }",
                                  "@reference(kafana_portable)")),
                    "E0868"));
    CHECK(has_error(
        errors(paired("unsafe func kafana_portable(_ a: u64, _ b: u64) -> u64 { return a }",
                      "@reference(kafana_portable)")),
        "E0868"));
    CHECK(has_error(errors(paired("func kafana_portable<T>(_ a: u64, _ b: u64) -> u64 { return a }",
                                  "@reference(kafana_portable)")),
                    "E0868"));
    // A reference is the end of the chain.
    CHECK(has_error(errors("func dno(_ a: u64, _ b: u64) -> u64 { return a }\n"
                           "@reference(dno)\n" +
                           portable + "\n" + paired("", "@reference(kafana_portable)")),
                    "E0868"));
    CHECK(
        has_error(errors(paired(portable, "@export(\"C\") @reference(kafana_portable)")), "E0868"));
}

TEST_CASE("the test runner checks each pair against its reference",
          "[asm-reference][test-runner]") {
    // One correct pair, one whose asm shifts arithmetically where the reference shifts
    // logically, and one the sampler cannot feed.
    const std::string kernels = R"(func rakija_portable(_ a: u64, _ b: i32, strong: Bool) -> u64 {
    if strong { return a &+ u64(truncating: b) &+ 7 }
    return a
}
@reference(rakija_portable)
func rakija(_ a: u64, _ b: i32, strong: Bool) -> u64 {
    unsafe {
        return asm -> (r: u64) {
            mov r, a
            cbz strong, done
            add r, a, b.w, sxtw
            add r, r, #7
        done:
        }
    }
}
func pogresna_portable(_ a: u32) -> u32 { return a >> 1 }
@reference(pogresna_portable)
func pogresna(_ a: u32) -> u32 {
    unsafe { return asm -> (r: u32) { asr r, a, #1 } }
}
func sa_spanom_portable(_ s: ReadSpan<u8>) -> u64 { return 0 }
@reference(sa_spanom_portable)
func sa_spanom(_ s: ReadSpan<u8>) -> u64 {
    unsafe { return asm -> (r: u64) { mov r, #0 } }
}
func main() {}
)";
    TempDirectory sofra;
    auto source = sofra.path() / "kernels.yugo";
    std::string error;
    REQUIRE(write_file(source, kernels, error));
    std::vector<std::vector<std::string>> modes = {{"--test", "--interpret"}};
#ifdef YUGO_HAS_LLVM
    modes.push_back({"--test"});
#endif
    for (const auto& mode : modes) {
        std::vector<std::string> command{YUGO_TEST_COMPILER};
        command.insert(command.end(), mode.begin(), mode.end());
        command.push_back(source.string());
        auto run = run_process(command);
        INFO(run.out);
        INFO(run.err);
        CHECK(run.exit_code != 0);
        auto output = run.out + run.err;
        CHECK(output.find("agreement_of_rakija    ... ok") != std::string::npos);
        CHECK(output.find("agreement_of_pogresna  ... FAILED") != std::string::npos);
        CHECK(output.find("agreement_of_sa_spanom ... skipped") != std::string::npos);
        // The failure names the pair, the sample and its inputs.
        CHECK(output.find("agreement of 'pogresna' with 'pogresna_portable' failed on sample") !=
              std::string::npos);
        CHECK(output.find(": the result is ") != std::string::npos);
        CHECK(output.find("nothing sizes the span 's' of 'sa_spanom'") != std::string::npos);
        // A build from references has no asm to compare.
        command.insert(command.begin() + 1, "--asm-references");
        auto references = run_process(command);
        INFO(references.out);
        INFO(references.err);
        CHECK(references.exit_code == 0);
        CHECK((references.out + references.err).find("agreement_of_pogresna  ... skipped") !=
              std::string::npos);
    }
}

TEST_CASE("agreement tests build spans, arrays and vectors from the stated inputs",
          "[asm-reference][test-runner]") {
    // `where:` sizes the spans and bounds the integers of a pair that proves nothing; a
    // verified pair uses its `requires`. The buffers are compared with the storage around them.
    const std::string kernels = R"(import simd
typealias Sedlo = simd.Vector<i16, 8>
typealias Planine = [Sedlo; 4]
unsafe func prosek_portable(_ dst: WriteSpan<u8>, _ stride: Int, _ src: ReadSpan<u8>, _ rows: Int) {
    for y in 0..<rows { for x in 0..<16 {
        dst[y*stride+x] = u8((Int(dst[y*stride+x]) + Int(src[y*stride+x]) + 1) >> 1)
    } }
}
@reference(prosek_portable, where: stride >= 16 && stride <= 67 && rows >= 1 && rows <= 8 &&
    dst.count >= (rows - 1) * stride + 16 && src.count >= (rows - 1) * stride + 16)
unsafe func prosek(_ dst: WriteSpan<u8>, _ stride: Int, _ src: ReadSpan<u8>, _ rows: Int) {
    asm {
        let pocetak: x = dst
        let izvor: x = src
        let korak: x = stride
        var to, from: x
        var left: x = rows
        var a, b: v
        mov to, pocetak
        mov from, izvor
    again:
        ldr a.q, [from]
        ldr b.q, [to]
        urhadd a.16b, a.16b, b.16b
        str a.q, [to]
        add from, from, korak
        add to, to, korak
        subs left, left, #1
        b.ne again
    }
}
unsafe func preko_portable(_ dst: WriteSpan<u8>) { for i in 0..<16 { dst[i] = 67 } }
@reference(preko_portable, where: dst.count == 16)
unsafe func preko(_ dst: WriteSpan<u8>) {
    asm {
        let to: x = dst
        var a: v
        movi a.16b, #67
        str a.q, [to, #1]
    }
}
unsafe func greben_portable(_ vrhovi: inout Planine, _ blizu: borrowing Sedlo, _ dubina: Int) -> i16 {
    for k in 0..<8 { vrhovi[1].lanes[k] = vrhovi[1].lanes[k] &+ blizu.lanes[k] }
    return blizu.lanes[0]
}
@reference(greben_portable)
unsafe func greben(_ vrhovi: inout Planine, _ blizu: borrowing Sedlo, _ dubina: Int) -> i16 {
    let out = &vrhovi[1]; let from = &blizu
    return asm -> (r: i16) {
        var a, b: v
        ldr a.q, [out]
        ldr b.q, [from]
        add a.8h, a.8h, b.8h
        str a.q, [out]
        umov r.w, b.h[0]
    }
}
unsafe func lanac_portable(_ vrhovi: inout Planine) { vrhovi[2].lanes[5] = 67 }
@reference(lanac_portable)
unsafe func lanac(_ vrhovi: inout Planine) {
    let out = &vrhovi[2]
    asm {
        var a: x
        mov a, #67
        strh a.w, [out, #8]
    }
}
func ugovor_portable(_ dst: WriteSpan<u8>, _ n: Int) {
    for i in 0..<n { dst[i] = 67 }
}
@verify @reference(ugovor_portable)
func ugovor(_ dst: WriteSpan<u8>, _ n: Int)
    requires n >= 1 && n <= 8 && dst.count == 8
    modifies dst
{
    unsafe { asm {
        let to: x = dst
        var at: x
        var value: x
        mov at, #0
        mov value, #67
    again: unroll 8
        strb value.w, [to, at]
        add at, at, #1
        cmp at, n
        b.lt again
    } }
}
func logika_portable(_ src: ReadSpan<u8>) -> u8 {
    return src[0]
}
@verify @reference(logika_portable)
func logika(_ src: ReadSpan<u8>) -> u8
    requires src.count == 1 && forall (i: MathInt) { 0 <= i && i < 1 ==> src[i] < 67 }
{
    unsafe { return asm -> (r: u8) {
        let from: x = src
        ldrb r.w, [from]
    } }
}
unsafe func pokazivac_portable(_ p: *mut u8) {}
@reference(pokazivac_portable)
unsafe func pokazivac(_ p: *mut u8) { asm { nop } }
unsafe func nigde_portable(_ n: Int) -> Int { return n }
@reference(nigde_portable, where: n > 67 && n < 67)
unsafe func nigde(_ n: Int) -> Int { return asm -> (r: Int) { mov r, n } }
unsafe func retko_portable(_ dst: WriteSpan<u8>, _ n: Int) {}
@reference(retko_portable, where: n >= 2000 && dst.count >= n)
unsafe func retko(_ dst: WriteSpan<u8>, _ n: Int) { asm { nop } }
func main() {}
)";
    TempDirectory sofra;
    auto source = sofra.path() / "kernels.yugo";
    std::string error;
    REQUIRE(write_file(source, kernels, error));
    std::vector<std::vector<std::string>> modes = {{"--test", "--interpret"}};
#ifdef YUGO_HAS_LLVM
    modes.push_back({"--test"});
    modes.push_back({"--test", "-O2"});
#endif
    for (const auto& mode : modes) {
        std::vector<std::string> command{YUGO_TEST_COMPILER};
        command.insert(command.end(), mode.begin(), mode.end());
        command.push_back(source.string());
        auto run = run_process(command);
        INFO(run.out);
        INFO(run.err);
        CHECK(run.exit_code != 0);
        auto output = run.out + run.err;
        auto reported = [&](std::string_view text) {
            return output.find(text) != std::string::npos;
        };
        CHECK(reported("agreement_of_prosek    ... ok"));
        CHECK(reported("agreement_of_greben    ... ok"));
        CHECK(reported("agreement_of_ugovor    ... ok"));
        // A store one byte past the span: the interpreter traps at the instruction, and a
        // native run shows the byte in the storage after the span.
        CHECK(reported("agreement_of_preko     ... FAILED"));
        if (mode.size() > 1 && mode[1] == "--interpret") {
            CHECK(reported("asm accesses memory outside the span its address came from"));
        } else {
            CHECK(reported("agreement of 'preko' with 'preko_portable' failed on sample 0 with "
                           "dst.count = 16: dst["));
        }
        // The wrong lane of an inout array of vectors.
        CHECK(reported("agreement_of_lanac     ... FAILED"));
        CHECK(reported("agreement of 'lanac' with 'lanac_portable' failed on sample 0: "
                       "vrhovi[2][4] is 67, but the reference gives "));
        CHECK(reported("agreement_of_logika    ... skipped"));
        CHECK(reported("the generated test cannot evaluate 'requires forall"));
        CHECK(reported("@reference(logika_portable, where: ...)"));
        CHECK(reported("agreement_of_pokazivac ... skipped"));
        CHECK(reported("has type '*mutu8', which the sampler does not generate"));
        CHECK(reported("agreement_of_nigde     ... skipped"));
        CHECK(reported("the bounds on 'n' of 'nigde' leave it no value"));
        // Every sample asked for more than a sampled span holds: nothing was compared.
        CHECK(reported("agreement_of_retko     ... FAILED"));
        CHECK(reported("agreement of 'retko': no sampled input met its conditions"));
    }
}

TEST_CASE("@reference takes its test inputs after the function", "[asm-reference][diagnostics]") {
    CHECK(errors(paired(portable, "@reference(kafana_portable, where: a < 67 && b > 0)")).empty());
    CHECK(
        has_error(errors(paired(portable, "@reference(kafana_portable, kada: a < 67)")), "E0868"));
    CHECK(has_error(errors(paired(portable, "@reference(where: a < 67)")), "E0868"));
    CHECK(has_error(
        errors(paired(portable, "@reference(kafana_portable, where: a < 67, where: b > 0)")),
        "E0868"));
}
