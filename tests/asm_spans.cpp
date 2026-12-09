#include "asm_support.h"

// Spans as asm registers: a safe signature, borrow-checked, bounds-checked when interpreted.
using namespace yugo;
using namespace yugo::asm_test;

namespace {
const char* zbir = R"(func zbir(_ sto: ReadSpan<u8>) -> u64 {
    unsafe {
        return asm -> (total: u64) {
            let base: x = sto
            let count: x = sto.count
            var index, byte: x
            mov total, #0
            mov index, #0
            cbz count, done
        next:
            ldrb byte.w, [base, index]
            add total, total, byte
            add index, index, #1
            cmp index, count
            b.lo next
        done:
        }
    }
}
)";
// `limit` is the branch that ends the loop: `lo` stays inside the span, `ls` writes one past.
std::string puni(const std::string& limit) {
    return R"(func puni(_ tepsija: WriteSpan<u8>, _ nadjev: u8) {
    unsafe {
        asm {
            let base: x = tepsija
            let count: x = tepsija.count
            var index: x
            mov index, #0
        next:
            strb nadjev, [base, index]
            add index, index, #1
            cmp index, count
            b.)" +
           limit + R"( next
        }
    }
}
)";
}
const std::string trpeza = std::string(zbir) + puni("lo") + R"(func main() -> Int {
    var tepsija: [u8; 8] = [0; 8]
    puni(inout tepsija[2..<6], 16)
    tepsija[7] = 3
    return Int(zbir(tepsija[0..<8]))
}
)";
std::string run(const std::string& source) {
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    return result.ok() ? "ran: " + std::to_string(result.result) : result.error;
}
}

TEST_CASE("asm blocks take spans as input registers", "[asm-spans]") {
    // Four bytes of 16 and a 3: 67. The functions are safe to call.
    CHECK(run(trpeza) == "ran: 67");
    auto c = compile(trpeza);
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    INFO(dump);
    // A read span makes the block read memory; a write span makes it write.
    CHECK(dump.find("(out, in, in, scratch x, scratch x) readonly") != std::string::npos);
    CHECK(dump.find("(in, in, scratch x, in)") != std::string::npos);
    CHECK(dump.find("(in, in, scratch x, in) readonly") == std::string::npos);
    CHECK(dump.find("(in, in, scratch x, in) no_memory") == std::string::npos);
}

TEST_CASE("the interpreter confines asm to the span it was given", "[asm-spans][interpreter]") {
    // The span covers bytes 2 to 5 of an eight-byte array. Writing a fifth byte stays inside
    // the array, which a native run cannot notice, but leaves the span.
    const std::string overrun = puni("ls") + R"(func main() -> Int {
    var tepsija: [u8; 8] = [0; 8]
    puni(inout tepsija[2..<6], 16)
    return Int(tepsija[6])
}
)";
    CHECK(run(overrun).find("outside the span its address came from") != std::string::npos);
    // An empty span admits no access at all.
    CHECK(run(std::string(zbir) + "func main() -> Int {\n    let prazno: [u8; 4] = [1, 2, 3, 4]\n"
                                  "    return Int(zbir(prazno[2..<2])) + 67\n}\n") == "ran: 67");
    const std::string peek = R"(func prvi(_ sto: ReadSpan<u8>) -> u64 {
    unsafe {
        return asm -> (r: u64) {
            ldrb r.w, [sto]
        }
    }
}
func main() -> Int {
    let prazno: [u8; 4] = [1, 2, 3, 4]
    return Int(prvi(prazno[2..<2]))
}
)";
    CHECK(run(peek).find("outside the span") != std::string::npos);
}

TEST_CASE("the interpreter refuses a store through a read-only span", "[asm-spans][interpreter]") {
    // Copying the address into a scratch register hides it from the compile-time check; the
    // interpreter still knows where the address came from.
    CHECK(run("func proba(_ t: ReadSpan<u8>) {\n    unsafe {\n        asm {\n            var "
              "kopija: x\n            mov kopija, t\n            strb wzr, [kopija]\n        }\n"
              "    }\n}\nfunc main() -> Int {\n    let niz: [u8; 2] = [1, 2]\n    "
              "proba(niz[0..<2])\n    return 0\n}\n")
              .find("stores through a read-only span") != std::string::npos);
}

TEST_CASE("the borrow checker sees asm use a span", "[asm-spans][borrow]") {
    auto proba = [](const std::string& after) {
        return "func proba(_ t: WriteSpan<u8>) -> u8 {\n    let prvi = t[0..<1]\n    unsafe {\n"
               "        asm {\n            strb wzr, [t]\n        }\n    }\n" +
               after + "\n}\nfunc main() {}\n";
    };
    // A read-only view taken before the block and used after it would observe the write.
    CHECK(has_error(errors(proba("    return prvi[0]")), "E0211"));
    CHECK(errors(proba("    return 0")).empty());
    // Reading through a read span while a read view is live is fine.
    CHECK(errors("func proba(_ t: ReadSpan<u8>) -> u64 {\n    let prvi = t[0..<1]\n    unsafe {\n"
                 "        let r: u64 = asm -> (r: u64) {\n            ldrb r.w, [t]\n        }\n"
                 "        return r + u64(prvi[0])\n    }\n}\nfunc main() {}\n")
              .empty());
}

TEST_CASE("span registers are inputs of scalar elements", "[asm-spans][diagnostics]") {
    auto block = [](const std::string& parameter, const std::string& body) {
        return "func proba(_ t: " + parameter + ") {\n    unsafe {\n        asm {\n" + body +
               "\n        }\n    }\n}\nfunc main() {}\n";
    };
    CHECK(
        errors(block("WriteSpan<u32>", "            let base: x = t\n            str wzr, [base]"))
            .empty());
    CHECK(has_error(errors(block("WriteSpan<u8>", "            var cursor: x = t\n            strb "
                                                  "wzr, [cursor]")),
                    "E0862"));
    CHECK(has_error(errors(block("WriteSpan<(u8, u8)>", "            let base: x = t\n            "
                                                        "strb wzr, [base]")),
                    "E0862"));
    CHECK(has_error(errors(block("WriteSpan<u8>", "            let base: v = t\n            strb "
                                                  "wzr, [base]")),
                    "E0862"));
    // A read-only span cannot be the base of a store.
    CHECK(has_error(errors(block("ReadSpan<u8>", "            strb wzr, [t]")), "E0863"));
    CHECK(errors(block("ReadSpan<u8>", "            var b: x\n            ldrb b.w, [t]")).empty());
    // A span register cannot be written, like any input.
    CHECK(has_error(errors(block("WriteSpan<u8>", "            strb wzr, [t], #1")), "E0863"));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("span registers run natively", "[asm-spans][native]") {
    for (unsigned ohrid : {0u, 2u}) {
        auto c = compile(trpeza);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto native = concurrency_test::native(*c, ohrid);
        INFO(native.err);
        CHECK(native.exit_code == 67);
    }
    // The template form takes a span the same way.
    auto c = compile("func prvi(_ sto: ReadSpan<u8>) -> u64 {\n    unsafe { return asm(\"ldrb "
                     "{r:w}, [{p}]\", p: in sto, r: out u64, options: [.readonly]) }\n}\n"
                     "func main() -> Int {\n    let niz: [u8; 2] = [67, 1]\n    return "
                     "Int(prvi(niz[0..<2]))\n}\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(concurrency_test::native(*c, 2).exit_code == 67);
}
#endif
