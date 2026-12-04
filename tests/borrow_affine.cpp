#include "borrow_harness.h"
#include "yugo/cfg/loans.h"
#include <array>

using namespace yugo;
using namespace yugo::test;
using E = BorrowExpectation;

namespace {
const std::string add = "func add(_ a: inout Int, _ b: inout Int) { a += b }\n";
}

TEST_CASE("affine index facts separate constant offsets of one snapshot", "[borrowing][affine]") {
    const std::vector<BorrowCase> cases{
        {"sarajevo neighbours", add + R"(func sarajevo(_ i: Int) -> Int {
            var a = [0, 60, 7, 0]; add(&a[i], &a[i + 1]); return a[1]
        }; func main() -> Int { return sarajevo(1) })",
         E::ValidBoth, "", 67},
        {"subtraction", add + R"(func f(_ i: Int) -> Int {
            var a = [60, 7, 0]; add(&a[i - 1], &a[i]); return a[0]
        }; func main() -> Int { return f(1) })",
         E::ValidBoth, "", 67},
        {"constant on the left", add + R"(func f(_ i: Int) -> Int {
            var a = [0, 60, 7]; add(&a[1 + i], &a[i + 2]); return a[1]
        }; func main() -> Int { return f(0) })",
         E::ValidBoth, "", 67},
        {"chains", add + R"(func f(_ i: Int) -> Int {
            var a = [60, 0, 7]; let j = i + 1; let k = j + 1; add(&a[i], &a[k]); return a[0]
        }; func main() -> Int { return f(0) })",
         E::ValidBoth, "", 67},
        {"stored snapshot", add + R"(func f(_ i: Int) -> Int {
            var a = [60, 7]; let next = i + 1; add(&a[i], &a[next]); return a[0]
        }; func main() -> Int { return f(0) })",
         E::ValidBoth, "", 67},
        {"loop neighbours", add + R"(func main() -> Int {
            var a = [1, 2, 3, 61]; var i = 2
            while i >= 0 { add(&a[i], &a[i + 1]); i -= 1 }
            return a[0] })",
         E::ValidBoth, "", 67},
        {"equality with an offset", add + R"(func f(_ i: Int, _ j: Int) -> Int {
            var a = [60, 7, 0]; if j == i + 1 { add(&a[i], &a[j]) }; return a[0]
        }; func main() -> Int { return f(0, 1) })",
         E::ValidBoth, "", 67},
        {"inequality between shifted bases", add + R"(func f(_ i: Int, _ j: Int) -> Int {
            var a = [0, 60, 7]; if i != j { add(&a[i + 1], &a[j + 1]) }; return a[1]
        }; func main() -> Int { return f(0, 1) })",
         E::ValidBoth, "", 67},
        {"shift of a constant inequality", add + R"(func f(_ i: Int) -> Int {
            var a = [7, 60]; if i != 0 { add(&a[i], &a[0 + 1 - 1]) }; return a[1]
        }; func main() -> Int { return f(1) })",
         E::ValidBoth, "", 67},
        {"a cast starts a new snapshot", R"(func add(_ a: inout u8, _ b: inout u8) { a = a &+ b }
            func f(_ i: u8) -> Int { var a: [u8; 256] = [0; 256]; a[1] = 60; a[2] = 7
                add(&a[Int(i)], &a[Int(i &+ 1)]); return Int(a[1]) }
            func main() -> Int { return f(1) })",
         E::BorrowViolation, "E0211"},
        {"unrelated indices", add + R"(func f(_ i: Int, _ j: Int) {
            var a = [60, 7, 0]; add(&a[i + 1], &a[j])
        })",
         E::BorrowViolation, "E0211"},
        {"equal offsets overlap", add + R"(func f(_ i: Int) {
            var a = [60, 7, 0]; add(&a[i + 1], &a[1 + i])
        })",
         E::BorrowViolation, "E0211"},
        {"multiplication is not affine", add + R"(func f(_ i: Int) {
            var a = [60, 7, 0]; add(&a[i * 2], &a[i])
        })",
         E::BorrowViolation, "E0211"},
        {"mutation retires the relation", add + R"(func f(_ i: Int) {
            var a = [60, 7, 0]; var k = i; let j = k + 1; k = j; add(&a[k], &a[j])
        })",
         E::BorrowViolation, "E0211"},
        {"inout call retires the relation", add + R"(func bump(_ x: inout Int) { x += 1 }
            func f(_ i: Int) { var a = [60, 7, 0]; var k = i; let j = k + 1; bump(&k)
                add(&a[k], &a[j]) })",
         E::BorrowViolation, "E0211"},
        {"offset wraps to the same index", add + R"(func f(_ i: Int) {
            var a = [60, 7, 0]
            add(&a[i], &a[i + 9223372036854775807 + 9223372036854775807 + 2])
        })",
         E::BorrowViolation, "E0211"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("affine index facts run natively in every profile", "[borrowing][affine][native]") {
    check_native_parity(add + R"(func istanbul(_ i: Int) -> Int {
        var a = [0, 50, 10, 7, 0]; var k = 2
        while k >= i { add(&a[k], &a[k + 1]); k -= 1 }
        return a[i]
    }
    func main() -> Int { let result = istanbul(1); print(result); return result })",
                        67, "67\n");
}

TEST_CASE("generated offset programs agree with a concrete index model",
          "[borrowing][affine][model]") {
    const std::array<std::string, 3> guards{"true", "i != j", "j == i + 1"};
    unsigned accepted = 0, rejected = 0, conservative = 0;
    for (unsigned guard = 0; guard < guards.size(); ++guard) {
        for (bool same_base : {true, false}) {
            for (unsigned c1 = 0; c1 < 3; ++c1) {
                for (unsigned c2 = 0; c2 < 3; ++c2) {
                    bool safe = true;
                    for (unsigned i = 0; i < 3; ++i) {
                        for (unsigned j = 0; j < 3; ++j) {
                            if ((guard == 1 && i == j) || (guard == 2 && j != i + 1)) {
                                continue;
                            }
                            auto second = (same_base ? i : j) + c2;
                            safe &= i + c1 != second;
                        }
                    }
                    bool precise = same_base || guard == 2 || (guard == 1 && c1 == c2);
                    std::string source =
                        add +
                        "func edirne(_ i: Int, _ j: Int) { var a = [0, 0, 0, 0, 0, 0];\n"
                        "if " +
                        guards[guard] + " { add(&a[i + " + std::to_string(c1) + "], &a[" +
                        (same_base ? "i" : "j") + " + " + std::to_string(c2) + "]) } }\n" +
                        "func main() -> Int { edirne(0, 1); edirne(1, 2); edirne(2, 0); return 67 "
                        "}";
                    if (!safe) {
                        ++rejected;
                        check_borrow_case({"offset unsafe", source, E::BorrowViolation, "E0211"});
                    } else if (precise) {
                        ++accepted;
                        check_borrow_case({"offset precise", source, E::ValidBoth, "", 67});
                    } else {
                        auto c = borrow_compile(source, true);
                        INFO(source);
                        CHECK((c->ok() || c->diagnostics.all()[0].code == "E0211"));
                        conservative += !c->ok();
                    }
                }
            }
        }
    }
    CHECK(accepted > 0);
    CHECK(rejected > 0);
    INFO("conservative rejections: " << conservative);
}

TEST_CASE("affine relations stay bounded in loops and straight-line arithmetic",
          "[borrowing][affine]") {
    std::string source = "func f(_ n: Int) -> Int { var a = [0; 8]; var total = 0; var i = 0\n"
                         "while i < n { a[i + 1] = i; i += 1 }\n";
    for (int step = 0; step < 300; ++step) {
        source += "total = total + " + std::to_string(step % 7 + 1) + "\n";
    }
    source += "return total + a[1] }\nfunc main() -> Int { return f(3) }";
    auto c = borrow_compile(source, false);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    cfg::borrow::Report report;
    Diagnostics diagnostics;
    REQUIRE(cfg::check_borrows(c->module, diagnostics, &report));
    CHECK(report.max_facts <= 4);
}

TEST_CASE("large affine budgets compose offsets without growing the stack",
          "[borrowing][borrow-affine]") {
    using namespace cfg::borrow;
    constexpr uint32_t edirne = 65536;
    auto vardar = [](uint32_t id) { return Term::symbol(DefinitionId{id}); };
    Facts mostar;
    for (uint32_t i = 1; i <= edirne; ++i) {
        mostar.affine.push_back({vardar(i), vardar(i + 1), 1, 32});
    }
    auto drina = mostar.linear(vardar(1));
    CHECK(drina.base == vardar(edirne + 1));
    CHECK(drina.offset == edirne);
    // A different-width definition starts a new snapshot for its consumers.
    mostar.affine[67].bits = 8;
    drina = mostar.linear(vardar(1));
    CHECK(drina.base == vardar(68));
    CHECK(drina.offset == 67);
    CHECK(drina.bits == 32);
}
