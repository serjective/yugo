#include "../src/collect/borrow_types.h"
#include "borrow_harness.h"
#include "yugo/cfg/loans.h"

using namespace yugo;
using namespace yugo::test;
namespace {
std::string bosphorus_crossings(unsigned count, bool conflict) {
    std::string source = R"(
scoped struct Kopru { let direk: Ref<Int> }
func gecit0(_ kopru: Kopru, _ adim: Int) -> Int { return kopru.direk.pointee }
func uskudar(_ kopru: Kopru, _ adim: Int) -> Int {
    if adim == 0 { return kopru.direk.pointee }
    return besiktas(kopru, adim - 1)
}
func besiktas(_ kopru: Kopru, _ adim: Int) -> Int {
    if adim == 0 { return 0 }
    return uskudar(kopru, adim - 1)
}
func kadikoy(_ kopru: Kopru, _ adim: Int) -> Int {
    if adim == 0 { return kopru.direk.pointee }
    return kadikoy(kopru, adim - 1)
}
)";
    for (unsigned i = 1; i < count; ++i) {
        source += "func gecit" + std::to_string(i) + "(_ kopru: Kopru, _ adim: Int) -> Int { " +
                  "return gecit" + std::to_string(i - 1) + "(kopru, adim) }\n";
    }
    if (conflict) {
        source += R"(
func galata(_ belgrade: Bool) -> Int {
    var vardar = 60; var drina = 7
    var bosphorus = borrow vardar
    if belgrade { bosphorus = borrow drina }
    vardar = 67; drina = 67
    return bosphorus.pointee
}
)";
    }
    source += "func main() -> Int {\n    let ankara = 67; let izmir = 0\n";
    source +=
        "    let zincir = gecit" + std::to_string(count - 1) + "(Kopru(direk: borrow ankara), 0)\n";
    source += "    let cift = uskudar(Kopru(direk: borrow izmir), 4)\n";
    source += "    let tek = kadikoy(Kopru(direk: borrow izmir), 3)\n";
    source += conflict ? "    return zincir + cift + tek + galata(true) - 67\n"
                       : "    return zincir + cift + tek\n";
    source += "}\n";
    return source;
}
struct Outcome {
    bool valid = false, parallel = false;
    std::string text;
};
Outcome contracts(Compilation& c, unsigned jobs) {
    auto& semantics = c.semantics;
    detail::BorrowTypes types(semantics.types, semantics.bodies, semantics.globals);
    detail::BorrowProgram program{types, semantics.bodies, semantics.body_definitions,
                                  semantics.body_scalar_inputs, semantics.globals};
    Outcome outcome;
    cfg::borrow::Limits limits;
    limits.jobs = jobs;
    limits.parallel_functions = 1;
    limits.parallel_proof = &outcome.parallel;
    Diagnostics diagnostics;
    outcome.valid = cfg::check_borrows(program, diagnostics, nullptr, limits);
    diagnostics.publish_warnings();
    outcome.text = diagnostics.render_text(c.sources);
    return outcome;
}
Outcome checked(const Compilation& c, unsigned jobs, cfg::borrow::Limits limits = {}) {
    Outcome outcome;
    limits.jobs = jobs;
    limits.parallel_functions = 1;
    limits.parallel_proof = &outcome.parallel;
    Diagnostics diagnostics;
    outcome.valid = cfg::check_borrows(c.module, diagnostics, nullptr, limits);
    diagnostics.publish_warnings();
    outcome.text = diagnostics.render_text(c.sources);
    return outcome;
}
}

TEST_CASE("threads prove a clean program's borrows", "[borrowing][borrow-parallel]") {
    auto c = borrow_compile(bosphorus_crossings(160, false), true);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    for (unsigned jobs : {1u, 2u, 8u, 33u}) {
        CAPTURE(jobs);
        auto outcome = checked(*c, jobs);
        CHECK(outcome.valid);
        CHECK(outcome.parallel);
        CHECK(outcome.text.empty());
    }
    cfg::borrow::Limits limits;
    limits.jobs = 8;
    bool parallel = false;
    limits.parallel_proof = &parallel;
    limits.parallel_functions = 100000;
    Diagnostics diagnostics;
    CHECK(cfg::check_borrows(c->module, diagnostics, nullptr, limits));
    CHECK_FALSE(parallel);
    limits.parallel_functions = 1;
    cfg::borrow::Report report;
    CHECK(cfg::check_borrows(c->module, diagnostics, &report, limits));
    CHECK_FALSE(parallel);
    CHECK(report.functions > 160);
}

TEST_CASE("borrow violations are reported by one thread whatever the job count",
          "[borrowing][borrow-parallel]") {
    auto c = borrow_compile(bosphorus_crossings(160, true), false);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto alone = checked(*c, 1);
    REQUIRE_FALSE(alone.valid);
    REQUIRE_FALSE(alone.text.empty());
    for (unsigned jobs : {2u, 8u}) {
        CAPTURE(jobs);
        auto outcome = checked(*c, jobs);
        CHECK_FALSE(outcome.valid);
        CHECK_FALSE(outcome.parallel);
        CHECK(outcome.text == alone.text);
    }
}

TEST_CASE("threads prove a program whose trusted bodies are skipped",
          "[borrowing][borrow-parallel]") {
    for (bool conflict : {false, true}) {
        CAPTURE(conflict);
        auto source = bosphorus_crossings(160, conflict);
        source += "func pazar(_ kopru: Kopru) -> Int { return kopru.direk.pointee }\n";
        auto c = borrow_compile(source, false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto scope = main_call_closure(c->module);
        size_t left_out = 0;
        for (size_t f = 1; f < c->module.functions.size(); ++f) {
            left_out += !scope[f] && c->module.functions[f].name == "Main.pazar";
        }
        REQUIRE(left_out == 1);
        auto whole = checked(*c, 1);
        CHECK(whole.valid == !conflict);
        for (unsigned jobs : {1u, 4u}) {
            CAPTURE(jobs);
            cfg::borrow::Limits limits;
            limits.scope = &scope;
            auto outcome = checked(*c, jobs, limits);
            CHECK(outcome.valid == !conflict);
            CHECK(outcome.parallel == !conflict);
            CHECK(outcome.text == whole.text);
        }
    }
}

TEST_CASE("budgets and cancellation are decided by one thread", "[borrowing][borrow-parallel]") {
    auto c = borrow_compile(bosphorus_crossings(160, false), true);
    REQUIRE(c->ok());
    for (auto shrink : {+[](cfg::borrow::Limits& limits) { limits.work = 4; },
                        +[](cfg::borrow::Limits& limits) {
                            limits.total_work = 16;
                            limits.work_per_point = 0;
                        },
                        +[](cfg::borrow::Limits& limits) { limits.summary_iterations = 5; }}) {
        cfg::borrow::Limits limits;
        shrink(limits);
        auto alone = checked(*c, 1, limits);
        REQUIRE_FALSE(alone.valid);
        CHECK(alone.text.find("E0900") != std::string::npos);
        auto outcome = checked(*c, 8, limits);
        CHECK_FALSE(outcome.valid);
        CHECK_FALSE(outcome.parallel);
        CHECK(outcome.text == alone.text);
    }
    std::atomic<bool> cancelled{true};
    cfg::borrow::Limits limits;
    limits.cancel = &cancelled;
    limits.jobs = 8;
    limits.parallel_functions = 1;
    Diagnostics diagnostics;
    CHECK_THROWS_AS(cfg::check_borrows(c->module, diagnostics, nullptr, limits), Cancelled);
    CHECK(diagnostics.all().empty());
}

TEST_CASE("compilations accept a job count", "[borrowing][borrow-parallel]") {
    for (unsigned jobs : {0u, 1u, 8u}) {
        CAPTURE(jobs);
        CompileOptions options;
        options.jobs = jobs;
        auto clean =
            compile_for_host({{"istanbul.yugo", bosphorus_crossings(160, false)}}, options);
        INFO(clean->diagnostics.render_text(clean->sources));
        REQUIRE(clean->ok());
        CHECK(mir::interpret(clean->module).result == 67);
    }
}

TEST_CASE("Collect's borrow pass proves a clean program on threads",
          "[borrowing][borrow-parallel]") {
    auto c = borrow_compile(bosphorus_crossings(160, false), true);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned jobs : {1u, 2u, 8u}) {
        CAPTURE(jobs);
        auto outcome = contracts(*c, jobs);
        CHECK(outcome.valid);
        CHECK(outcome.parallel);
        CHECK(outcome.text.empty());
    }
}

TEST_CASE("Collect's borrow violations are reported by one thread whatever the job count",
          "[borrowing][borrow-parallel]") {
    auto c = borrow_compile(bosphorus_crossings(160, true), false);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto alone = contracts(*c, 1);
    REQUIRE_FALSE(alone.valid);
    CHECK(alone.text.find("E0211") != std::string::npos);
    for (unsigned jobs : {2u, 8u}) {
        CAPTURE(jobs);
        auto outcome = contracts(*c, jobs);
        CHECK_FALSE(outcome.valid);
        CHECK_FALSE(outcome.parallel);
        CHECK(outcome.text == alone.text);
    }
}

TEST_CASE("shared Collect types settle what the proof reads and never expand while shared",
          "[borrowing][borrow-parallel]") {
    auto c = borrow_compile(R"(
struct Sepet<T> { var icerik: T }
func main() -> Int { let ankara = Sepet<Int>(icerik: 67); return ankara.icerik }
)",
                            true);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto& table = c->semantics.types;
    sem::TypeId generic;
    for (uint32_t id = 1; id < table.size(); ++id) {
        const auto& type = table[sem::TypeId{id}];
        if (type.kind == sem::TypeKind::Record && !type.definition && !type.parameters.empty() &&
            type.name.ends_with("Sepet")) {
            generic = sem::TypeId{id};
        }
    }
    REQUIRE(generic);
    auto bursa = table.apply(generic, {{sem::builtin(mir::Builtin::Bool), {}}});
    REQUIRE_FALSE(table[bursa].complete);
    std::deque<cfg::Function<sem::TypeId>> functions(2);
    functions[1].locals.resize(2);
    functions[1].locals[1].type = bursa;
    std::vector<cfg::Global<sem::TypeId>> globals;
    detail::BorrowTypes types(table, functions, globals);
    REQUIRE(types.share({}));
    auto size = table.size();
    CHECK_THROWS_AS(types.record(bursa), cfg::borrow::Unshared);
    CHECK_THROWS_AS(types.scoped(bursa), cfg::borrow::Unshared);
    CHECK_FALSE(table[bursa].complete);
    CHECK(table.size() == size);
    types.unshare();
    detail::BorrowTypes settled(table, functions, globals);
    REQUIRE(settled.share({1}));
    CHECK(table[bursa].complete);
    CHECK(settled.record(bursa).fields.size() == 1);
    CHECK_FALSE(settled.scoped(bursa));
    CHECK_FALSE(settled.needs_drop(bursa));
    CHECK(settled.copyable(bursa));
}
