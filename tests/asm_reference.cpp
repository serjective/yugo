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

    // Without a reference the block has nowhere to go on that target.
    std::string alone = kafana;
    alone.erase(alone.find("@reference(kafana_portable)\n"), 28);
    CHECK(has_error(errors(alone, {"x86_64-linux", ""}), "E0867"));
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
        CHECK(output.find("pogresna(2147483648), pogresna_portable(2147483648)") !=
              std::string::npos);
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
