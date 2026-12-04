#include "../src/collect/borrow_types.h"
#include "borrow_harness.h"
#include "collection_support.h"
#include "yugo/cfg/loans.h"
#include <array>

using namespace yugo;
using namespace yugo::test;

namespace {
std::string balkan_dispatch(unsigned arms, unsigned groups, std::string_view final_arm = {}) {
    std::string source = "import core\nenum BalkanKind: u16 {\n";
    for (unsigned i = 0; i < arms; ++i) {
        source += "case edirne" + std::to_string(i) + "\n";
    }
    source += R"(}
struct BalkanParser {
    var nodes: core.Buffer<u32>
    var extra: core.Buffer<u32>
    var stack: core.Buffer<u32>
    var depth: u32 = 0
}
func mostar(_ sarajevo: inout BalkanParser, _ izmir: u32) -> u32 {
    sarajevo.nodes.append(izmir)
    return u32(sarajevo.nodes.count())
}
func skopje(_ sarajevo: inout BalkanParser, _ kind: BalkanKind, _ izmir: u32) -> u32 {
    var result: u32 = 0
    switch kind {
)";
    for (unsigned i = 0; i < arms; ++i) {
        source += "case .edirne" + std::to_string(i) + ":\n";
        if (i + 1 == arms) {
            source += final_arm;
        }
        for (unsigned j = 0; j < groups; ++j) {
            auto local = "bursa" + std::to_string(i) + "_" + std::to_string(j);
            source += "let " + local + " = mostar(&sarajevo, izmir &+ " + std::to_string(i + j) +
                      ")\nsarajevo.extra.append(" + local + ")\n";
            source += "if sarajevo.stack.count() > 0 { sarajevo.stack[0] = " + local +
                      " } else { sarajevo.stack.append(" + local + ") }\n";
            source += "result = result &+ " + local + "\nsarajevo.depth = sarajevo.depth &+ 1\n";
        }
    }
    source += R"(}
    return result
}
func main() -> Int {
    var sarajevo = BalkanParser(nodes: core.buffer<u32>(capacity: 16),
        extra: core.buffer<u32>(capacity: 16), stack: core.buffer<u32>(capacity: 16))
    return Int(skopje(&sarajevo, .edirne0, 67)) + )";
    return source + std::to_string(67 - groups * (groups + 1) / 2) + "\n}\n";
}

// Irregular values exercise ordinary comparison chains, not a dense-enum shortcut.
std::string vardar_chain(unsigned arms, bool conflict = false) {
    std::string source = R"(
func skopje(_ belgrade: inout [Int; 2], _ edirne: Int) -> Int {
    let ohrid = borrow belgrade[0]
)";
    for (unsigned i = 0; i < arms; ++i) {
        source += "if edirne == " + std::to_string(67 + i * 17) +
                  " { belgrade[1] = 7; return ohrid.pointee }\n";
    }
    source += conflict ? "belgrade[0] = 67\n" : "belgrade[1] = 67\n";
    return source + "return ohrid.pointee\n}\n"
                    "func main() -> Int { var ankara = [67, 7]; return skopje(&ankara, 0) }\n";
}

template <class Check> void both_programs(Compilation& c, Check check) {
    auto& sem = c.semantics;
    detail::BorrowTypes types(sem.types, sem.bodies, sem.globals);
    detail::BorrowProgram program{types, sem.bodies, sem.body_definitions, sem.body_scalar_inputs,
                                  sem.globals};
    check(program);
    check(c.module);
}
} // namespace

TEST_CASE("borrow flags stay compact across sparse and dense local ranges",
          "[borrowing][borrow-dispatch]") {
    cfg::borrow::Bits belgrade, ankara;
    constexpr std::array<size_t, 8> places{0, 1, 63, 64, 67, 127, 4095, 1000000};
    for (auto bit : places) {
        belgrade[bit] = true;
    }
    for (auto at = places.rbegin(); at != places.rend(); ++at) {
        ankara[*at] = true;
    }
    CHECK(belgrade == ankara);
    CHECK(belgrade.cells() < 16);
    belgrade.intersect(belgrade);
    ankara.unite(ankara);
    CHECK(belgrade == ankara);
    for (auto bit : places) {
        belgrade[bit] = false;
    }
    CHECK(belgrade == cfg::borrow::Bits{});
    belgrade[67] = ankara[67];
    CHECK(bool(belgrade[67]));
    // Compare mixed mutations and set operations with a dense reference model.
    std::array<bool, 4096> vardar{}, drina{};
    belgrade = {};
    ankara = {};
    for (unsigned round = 0; round < 12; ++round) {
        for (size_t bit = 0; bit < vardar.size(); ++bit) {
            bool first = (bit + round * 67) % (round + 2) == 0;
            bool second = (bit * 7 + round) % 5 != 0;
            belgrade[bit] = vardar[bit] = first;
            ankara[bit] = drina[bit] = second;
        }
        auto united = belgrade, shared = belgrade;
        united.unite(ankara);
        shared.intersect(ankara);
        for (size_t bit = 0; bit < vardar.size(); ++bit) {
            CHECK(bool(united[bit]) == (vardar[bit] || drina[bit]));
            CHECK(bool(shared[bit]) == (vardar[bit] && drina[bit]));
        }
    }
}

TEST_CASE("large indexed dispatchers fit the existing borrow budgets",
          "[borrowing][borrow-dispatch]") {
    for (auto [arms, groups] : {std::pair{77u, 4u}, {84u, 12u}, {130u, 1u}, {192u, 4u}}) {
        CAPTURE(arms, groups);
        auto c = collection_test::compile_source(balkan_dispatch(arms, groups), false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        both_programs(*c, [&](const auto& program) {
            cfg::borrow::Report report;
            report.detailed = true;
            Diagnostics diagnostics;
            REQUIRE(cfg::check_borrows(program, diagnostics, &report));
            INFO(diagnostics.render_text(c->sources));
            CHECK(report.max_facts <= cfg::borrow::Limits{}.facts);
            CHECK(report.precision_retries == (arms > 129 ? 1 : 0));
            for (const auto& entry : report.per_function) {
                if (program.functions[entry.function.value].name == "Main.skopje") {
                    // The old dense tables exceed 4M well before the largest case.
                    CHECK(entry.cells < 1500000);
                }
            }
        });
    }
}

TEST_CASE("scalar dispatch points preserve the last indexed write and its borrow witness",
          "[borrowing][borrow-dispatch]") {
    for (unsigned izmir : {0u, 1u}) {
        CAPTURE(izmir);
        std::string ohrid = "var belgrade = [60, 7, 67]\nlet drina = borrow belgrade[0]\n";
        ohrid += "belgrade[" + std::to_string(izmir) + "] = 67\n";
        ohrid += "result = result &+ u32(drina.pointee)\n";
        auto c = collection_test::compile_source(balkan_dispatch(256, 4, ohrid), false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        both_programs(*c, [&](const auto& program) {
            cfg::borrow::Limits limits;
            Diagnostics bounded;
            CHECK(cfg::check_borrows(program, bounded, nullptr, limits) == (izmir == 1));
            if (izmir == 0) {
                REQUIRE(bounded.all().size() == 1);
                CHECK(bounded.all()[0].code == "E0900");
                REQUIRE(bounded.all()[0].resource_limit);
                CHECK(bounded.all()[0].resource_limit->resource == "relation-facts");

                // Let the precise pass reach the last arm under the same point limit.
                limits.facts = 512;
                Diagnostics precise;
                REQUIRE_FALSE(cfg::check_borrows(program, precise, nullptr, limits));
                REQUIRE(precise.all().size() == 1);
                const auto& diagnostic = precise.all()[0];
                CHECK(diagnostic.code == "E0211");
                CHECK(c->sources.text(diagnostic.span) == "belgrade[0] = 67");
                REQUIRE(diagnostic.labels.size() == 2);
                CHECK(c->sources.text(diagnostic.labels[0].span) == "borrow belgrade[0]");
                CHECK(c->sources.text(diagnostic.labels[1].span) == "drina.pointee");
            }
        });
    }
}

TEST_CASE("fact exhaustion retries a complete conservative proof on either scheduler",
          "[borrowing][borrow-dispatch]") {
    for (bool conflict : {false, true}) {
        auto c = borrow_compile(vardar_chain(140, conflict), false);
        REQUIRE(c->ok());
        both_programs(*c, [&](const auto& program) {
            std::string alone;
            for (unsigned jobs : {1u, 4u}) {
                CAPTURE(conflict, jobs);
                cfg::borrow::Limits limits;
                limits.jobs = jobs;
                limits.parallel_functions = 1;
                bool parallel = false;
                limits.parallel_proof = &parallel;
                Diagnostics diagnostics;
                CHECK(cfg::check_borrows(program, diagnostics, nullptr, limits) == !conflict);
                auto text = diagnostics.render_text(c->sources);
                if (jobs == 1) {
                    alone = text;
                } else {
                    CHECK(text == alone);
                    CHECK(parallel == !conflict);
                }
                if (conflict) {
                    REQUIRE(diagnostics.all().size() == 1);
                    CHECK(diagnostics.all()[0].code == "E0900");
                    REQUIRE(diagnostics.all()[0].resource_limit);
                    CHECK(diagnostics.all()[0].resource_limit->resource == "relation-facts");
                }
            }
            if (!conflict) {
                cfg::borrow::Report report;
                Diagnostics diagnostics;
                REQUIRE(cfg::check_borrows(program, diagnostics, &report));
                REQUIRE(report.precision_retries > 0);
                for (bool work : {false, true}) {
                    cfg::borrow::Limits limits;
                    if (work) {
                        limits.total_work = report.work - 1;
                        limits.work_per_point = 0;
                    } else {
                        limits.total_cells = report.cells - 1;
                        limits.cells_per_point = 0;
                    }
                    Diagnostics exhausted;
                    CHECK_FALSE(cfg::check_borrows(program, exhausted, nullptr, limits));
                    REQUIRE(!exhausted.all().empty());
                    REQUIRE(exhausted.all()[0].resource_limit);
                    CHECK(exhausted.all()[0].resource_limit->scope == "pass");
                }
            }
        });
    }
}

TEST_CASE("fact retry preserves required inequalities and cancellation diagnostics",
          "[borrowing][borrow-dispatch]") {
    auto c = borrow_compile(R"(
func skopje(_ belgrade: inout [Int; 2], _ vardar: Int, _ drina: Int) -> Int {
    let ohrid = borrow belgrade[vardar]
    if vardar != drina { belgrade[drina] = 67 }
    return ohrid.pointee
}
func main() -> Int { var ankara = [67, 7]; return skopje(&ankara, 0, 1) }
)",
                            false);
    REQUIRE(c->ok());
    both_programs(*c, [&](const auto& program) {
        Diagnostics precise;
        REQUIRE(cfg::check_borrows(program, precise));
        for (unsigned jobs : {1u, 4u}) {
            cfg::borrow::Limits limits;
            limits.jobs = jobs;
            limits.parallel_functions = 1;
            limits.facts = 0;
            Diagnostics diagnostics;
            REQUIRE_FALSE(cfg::check_borrows(program, diagnostics, nullptr, limits));
            REQUIRE(diagnostics.all().size() == 1);
            CHECK(diagnostics.all()[0].code == "E0900");
            REQUIRE(diagnostics.all()[0].resource_limit);
            CHECK(diagnostics.all()[0].resource_limit->resource == "relation-facts");
            std::atomic<bool> cancelled{true};
            limits.cancel = &cancelled;
            Diagnostics stopped;
            CHECK_THROWS_AS(cfg::check_borrows(program, stopped, nullptr, limits), Cancelled);
            CHECK(stopped.all().empty());
        }
    });
}

TEST_CASE("fact retries retain payload loans across loop back edges",
          "[borrowing][borrow-dispatch]") {
    for (bool conflict : {false, true}) {
        auto source = vardar_chain(140, conflict);
        auto begin = source.find("let ohrid = borrow belgrade[0]");
        source.replace(begin, std::string("let ohrid = borrow belgrade[0]").size(), R"(
    let bursa: Ref<Int>? = .some(borrow belgrade[0])
    var izmir = 0
    if let ohrid = bursa {
        while izmir < 2 {
)");
        auto end = source.rfind("return ohrid.pointee\n}");
        REQUIRE(end != std::string::npos);
        source.replace(end, std::string("return ohrid.pointee\n}").size(), R"(
            izmir += 1
        }
        return ohrid.pointee
    }
    return 0
}
)");
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = borrow_compile(source, false, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            both_programs(*c, [&](const auto& program) {
                for (unsigned jobs : {1u, 4u}) {
                    CAPTURE(conflict, jobs, profile);
                    cfg::borrow::Limits limits;
                    limits.jobs = jobs;
                    limits.parallel_functions = 1;
                    Diagnostics diagnostics;
                    CHECK(cfg::check_borrows(program, diagnostics, nullptr, limits) == !conflict);
                    INFO(diagnostics.render_text(c->sources));
                    if (conflict) {
                        REQUIRE(!diagnostics.all().empty());
                        CHECK(diagnostics.all()[0].code == "E0900");
                    }
                }
            });
        }
    }
}

TEST_CASE("large dispatch retry preserves native results at O0 and O2",
          "[borrowing][borrow-dispatch][native]") {
    check_native_parity(vardar_chain(140), 67);
    collection_test::execute(balkan_dispatch(130, 1));
}
