#include "borrow_harness.h"
#include <array>

using namespace yugo;
using namespace yugo::test;
namespace {
// Independent finite trace oracle. It knows concrete storage cells, copied loan
// handles and last uses; it does not read CFG, compiler facts or loan IDs. Three
// index values cover equality/inequality combinations (not arbitrary arithmetic).
struct Trace {
    struct Loan {
        unsigned cell, born, last;
        bool exclusive;
    };
    struct Write {
        unsigned cell, time;
        bool exclusive;
    };
    std::vector<Loan> loans;
    std::vector<Write> writes;
    unsigned time = 0;
    size_t borrow(unsigned cell, bool exclusive = false) {
        writes.push_back({cell, time, exclusive});
        loans.push_back({cell, time, time, exclusive});
        ++time;
        return loans.size() - 1;
    }
    void use(size_t loan) {
        loans[loan].last = time++;
    }
    void write(unsigned cell) {
        writes.push_back({cell, time++, true});
    }
    bool safe() const {
        for (auto write : writes) {
            for (auto loan : loans) {
                if (write.cell == loan.cell && loan.born < write.time && write.time < loan.last &&
                    (write.exclusive || loan.exclusive)) {
                    return false;
                }
            }
        }
        return true;
    }
};
bool oracle(unsigned condition, bool old_alias, bool write_j, bool loop) {
    for (bool flag : {false, true}) {
        for (unsigned i = 0; i < 3; ++i) {
            for (unsigned j = 0; j < 3; ++j) {
                Trace trace;
                auto r = trace.borrow(i);
                auto old = r;
                if (old_alias) {
                    trace.use(r);
                }
                for (unsigned iteration = 0; iteration < (loop ? 2u : 1u); ++iteration) {
                    if (flag) {
                        r = trace.borrow(j);
                    }
                    bool write = condition == 0   ? flag
                                 : condition == 1 ? !flag
                                 : condition == 2 ? i != j
                                                  : flag && i != j;
                    if (write) {
                        trace.write(write_j ? j : i);
                    }
                    trace.use(r);
                }
                if (old_alias) {
                    trace.use(old);
                }
                if (!trace.safe()) {
                    return false;
                }
            }
        }
    }
    return true;
}
}

TEST_CASE("generated borrow programs agree with a bounded concrete trace model",
          "[borrowing][expansion][model]") {
    unsigned accepted = 0, rejected = 0;
    const std::array<std::string, 4> conditions{"flag", "!flag", "i != j", "flag && i != j"};
    for (unsigned condition = 0; condition < conditions.size(); ++condition) {
        for (bool old_alias : {false, true}) {
            for (bool write_j : {false, true}) {
                for (bool loop : {false, true}) {
                    std::string source = "func f(_ flag: Bool, _ i: Int, _ j: Int) { "
                                         "var a = [60, 7, 67]; var r = borrow a[i]; ";
                    if (old_alias) {
                        source += "let old = r; ";
                    }
                    if (loop) {
                        source += "for turn in 0..<2 { ";
                    }
                    source += "if flag { r = borrow a[j] }; if " + conditions[condition] + " { a[" +
                              (write_j ? "j" : "i") + "] = 67 }; print(r.pointee); ";
                    if (loop) {
                        source += "}; ";
                    }
                    if (old_alias) {
                        source += "print(old.pointee); ";
                    }
                    source += "}; func main() -> Int { f(false, 0, 1); return 67 }";
                    bool valid = oracle(condition, old_alias, write_j, loop);
                    valid ? ++accepted : ++rejected;
                    check_borrow_case(
                        {"finite trace differential", source,
                         valid ? BorrowExpectation::ValidBoth : BorrowExpectation::BorrowViolation,
                         valid ? "" : "E0211", valid ? std::optional<uint64_t>{67} : std::nullopt});
                    auto sarajevo = source;
                    sarajevo.insert(
                        sarajevo.find("_ j: Int") + std::string("_ j: Int").size(),
                        ", _ belgrade_noise: Bool, _ ankara_noise: Bool, _ izmir_noise: Bool");
                    sarajevo.replace(sarajevo.find("f(false, 0, 1)"),
                                     std::string("f(false, 0, 1)").size(),
                                     "f(false, 0, 1, true, false, true)");
                    sarajevo.insert(
                        sarajevo.find("var r = borrow a[i];") +
                            std::string("var r = borrow a[i];").size(),
                        " let bursa = BalkanNoise(ankara: if belgrade_noise { 1 } else { 0 }, "
                        "ohrid: if ankara_noise { 1 } else { 0 }, "
                        "izmir: if izmir_noise { 1 } else { 0 }); ");
                    sarajevo.insert(
                        sarajevo.find("}; func main()"),
                        "print(bursa.ankara); print(bursa.ohrid); print(bursa.izmir); ");
                    sarajevo = "struct BalkanNoise { let ankara: Int; let ohrid: Int; "
                               "let izmir: Int }\n" +
                               sarajevo;
                    check_borrow_case(
                        {"scalar-noise trace differential", sarajevo,
                         valid ? BorrowExpectation::ValidBoth : BorrowExpectation::BorrowViolation,
                         valid ? "" : "E0211", valid ? std::optional<uint64_t>{67} : std::nullopt});
                }
            }
        }
    }
    CHECK(accepted > 0);
    CHECK(rejected > 0);
}

TEST_CASE("generated exclusive accesses agree with the concrete trace model",
          "[borrowing][expansion][model]") {
    const std::array<std::string, 4> conditions{"i != j", "i == j", "flag && i != j",
                                                "flag || i != j"};
    for (unsigned condition = 0; condition < conditions.size(); ++condition) {
        for (bool second_exclusive : {false, true}) {
            bool safe = true;
            for (bool flag : {false, true}) {
                for (unsigned i = 0; i < 3; ++i) {
                    for (unsigned j = 0; j < 3; ++j) {
                        Trace trace;
                        auto first = trace.borrow(i, true);
                        bool enter = condition == 0   ? i != j
                                     : condition == 1 ? i == j
                                     : condition == 2 ? flag && i != j
                                                      : flag || i != j;
                        if (enter) {
                            auto second = trace.borrow(j, second_exclusive);
                            trace.use(first);
                            trace.use(second);
                        }
                        safe &= trace.safe();
                    }
                }
            }
            std::string source = "func f(_ flag: Bool, _ i: Int, _ j: Int) { "
                                 "var a = [60, 7, 67]; let first = inout a[i]; if " +
                                 conditions[condition] +
                                 " { let second = " + (second_exclusive ? "inout" : "borrow") +
                                 " a[j]; print(first.pointee); print(second.pointee) } }";
            check_borrow_case(
                {"exclusive trace differential", source,
                 safe ? BorrowExpectation::ValidBoth : BorrowExpectation::BorrowViolation,
                 safe ? "" : "E0211"});
        }
    }
}

TEST_CASE("generated stored-index programs agree with a concrete element model",
          "[borrowing][expansion][model]") {
    // Element values used as indices are facts only where the written element is
    // certainly known. Unsafe programs must always be rejected; programs whose
    // components are exactly determined by constants, the written symbol or a
    // guard must be accepted. Other safe programs may be conservatively rejected.
    const std::array<std::string, 3> guards{"true", "i != 0", "i == 0"};
    const std::array<std::string, 2> writes{"0", "i"};
    const std::array<std::string, 3> reads{"0", "1", "i"};
    unsigned accepted = 0, rejected = 0, conservative = 0;
    for (unsigned guard = 0; guard < guards.size(); ++guard) {
        for (unsigned w = 0; w < writes.size(); ++w) {
            for (unsigned r = 0; r < reads.size(); ++r) {
                for (unsigned value : {1u, 2u}) {
                    for (unsigned second = 0; second < 3; ++second) {
                        bool safe = true;
                        for (unsigned i = 0; i < 3; ++i) {
                            if ((guard == 1 && i == 0) || (guard == 2 && i != 0)) {
                                continue;
                            }
                            std::array<unsigned, 3> a{0, 1, 2};
                            a[w == 0 ? 0 : i] = value;
                            auto read = a[r == 0 ? 0 : r == 1 ? 1 : i];
                            safe &= read != second;
                        }
                        bool precise = (w == 0 && r != 2) || (w == 1 && r == 2) || guard == 2 ||
                                       (guard == 1 && w == 1 && r == 0);
                        std::string source =
                            "func add(_ a: inout Int, _ b: inout Int) { a += b }\n"
                            "func istanbul(_ i: Int) { var a = [0, 1, 2]; var b = [60, 7, 67];\n"
                            "if " +
                            guards[guard] + " { a[" + writes[w] + "] = " + std::to_string(value) +
                            "; add(&b[a[" + reads[r] + "]], &b[" + std::to_string(second) +
                            "]) } }\n"
                            "func main() -> Int { istanbul(0); istanbul(1); istanbul(2); "
                            "return 67 }";
                        if (!safe) {
                            ++rejected;
                            check_borrow_case({"stored index unsafe", source,
                                               BorrowExpectation::BorrowViolation, "E0211"});
                        } else if (precise) {
                            ++accepted;
                            check_borrow_case({"stored index precise", source,
                                               BorrowExpectation::ValidBoth, "", 67});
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
    }
    CHECK(accepted > 0);
    CHECK(rejected > 0);
    INFO("conservative rejections: " << conservative);
}
