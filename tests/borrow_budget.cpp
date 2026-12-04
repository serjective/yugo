#include "borrow_harness.h"
#include "yugo/cfg/loans.h"

using namespace yugo;
using namespace yugo::test;
namespace {
struct BalkanProgram {
    using TypeId = sem::TypeId;
    using TypeKind = sem::TypeKind;
    using Function = cfg::Function<TypeId>;
    sem::Types& types;
    std::deque<Function>& functions;
    const std::vector<cfg::FunctionId>& definitions;
    const std::vector<std::vector<std::pair<cfg::LocalId, sem::ParameterId>>>& scalar_inputs;
    const std::vector<cfg::Global<TypeId>>& globals;
};
BalkanProgram abstract_program(Compilation& compilation) {
    auto& semantics = compilation.semantics;
    return {semantics.types, semantics.bodies, semantics.body_definitions,
            semantics.body_scalar_inputs, semantics.globals};
}
const std::string belgrade_borrow = R"(
scoped struct Balkan { let vardar: Ref<Int> }
func ohrid(_ bursa: Balkan) -> Int { return bursa.vardar.pointee }
func main() -> Int { let ankara = 67; return ohrid(Balkan(vardar: borrow ankara)) }
)";
std::string balkan_fields(unsigned count, bool conflict = false) {
    std::string source = "struct BalkanFlags {\n";
    for (unsigned i = 0; i < count; ++i) {
        source += "let bursa" + std::to_string(i) + ": Int\n";
    }
    source += "}\nfunc skopje(_ belgrade: Bool";
    for (unsigned i = 0; i < count; ++i) {
        source += ", _ izmir" + std::to_string(i) + ": Bool";
    }
    source += R"() -> Int {
    var vardar = 60; var drina = 7
    var bosphorus = borrow vardar
    if belgrade { bosphorus = borrow drina }
    let flags = BalkanFlags()";
    for (unsigned i = 0; i < count; ++i) {
        if (i) {
            source += ", ";
        }
        source +=
            "bursa" + std::to_string(i) + ": if izmir" + std::to_string(i) + " { 1 } else { 0 }";
    }
    source += ")\n";
    source += conflict ? "vardar = 67; drina = 67\n"
                       : "if belgrade { vardar = 67 } else { drina = 67 }\n";
    for (unsigned i = 0; i < count; ++i) {
        source += "print(flags.bursa" + std::to_string(i) + ")\n";
    }
    source += "return bosphorus.pointee\n}\nfunc main() {}\n";
    return source;
}
std::string balkan_branches(bool conflict = false) {
    std::string source = "func skopje(_ vardar: inout Int";
    for (unsigned i = 0; i < 9; ++i) {
        source += ", _ bursa" + std::to_string(i) + ": Bool";
    }
    source += ") -> Int { let drina = borrow vardar; var edirne = 0\n";
    for (unsigned i = 0; i < 9; ++i) {
        source += "let izmir" + std::to_string(i) + " = if bursa" + std::to_string(i) +
                  " { 67 } else { 7 }\n";
    }
    for (unsigned i = 0; i < 9; ++i) {
        source += "if izmir" + std::to_string(i) + " == 67 { edirne += 1 }\n";
    }
    if (conflict) {
        source += "vardar = 67\n";
    }
    return source + "return drina.pointee + edirne }\n"
                    "func main() -> Int { var ohrid = 58; "
                    "return skopje(&ohrid, true, true, true, true, true, true, true, true, true) }";
}
}

TEST_CASE("borrow budgets report their exact resource in both analysis phases",
          "[borrowing][borrow-budget][diagnostics]") {
    auto belgrade = borrow_compile(belgrade_borrow, false);
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    struct OhridLimit {
        cfg::borrow::Limits limits;
        std::string resource, scope;
    };
    std::vector<OhridLimit> ohrid;
    auto add = [&](auto set, std::string resource, std::string scope = "function") {
        cfg::borrow::Limits limits;
        set(limits);
        ohrid.push_back({limits, std::move(resource), std::move(scope)});
    };
    add([](auto& l) { l.states = 0; }, "analysis-points");
    add([](auto& l) { l.cells = 0; }, "storage-cells");
    add([](auto& l) { l.work = 0; }, "work");
    add([](auto& l) { l.loans = 0; }, "loans");
    add([](auto& l) { l.type_depth = 0; }, "type-depth");
    add([](auto& l) { l.origin_path = 0; }, "origin-path-depth");
    add([](auto& l) { l.total_work = l.work_per_point = 0; }, "work", "pass");
    add([](auto& l) { l.total_cells = l.cells_per_point = 0; }, "storage-cells", "pass");
    add([](auto& l) { l.summary_iterations = 0; }, "summary-iterations", "pass");
    add([](auto& l) { l.access_work = 0; }, "work", "pass");
    auto inspect = [&](auto& program, std::string phase) {
        cfg::bind_call_accesses(program);
        for (const auto& limit : ohrid) {
            CAPTURE(phase, limit.resource, limit.scope);
            Diagnostics diagnostics;
            CHECK_FALSE(cfg::check_borrows(program, diagnostics, nullptr, limit.limits));
            REQUIRE(diagnostics.all().size() == 1);
            const auto& diagnostic = diagnostics.all().front();
            REQUIRE(diagnostic.code == "E0900");
            REQUIRE(diagnostic.resource_limit);
            const auto& resource = *diagnostic.resource_limit;
            CHECK(resource.resource == limit.resource);
            CHECK(resource.scope == limit.scope);
            CHECK(resource.phase == phase);
            CHECK_FALSE(resource.function.empty());
            CHECK_FALSE(resource.stage.empty());
            CHECK(resource.used > resource.limit);
            CHECK(diagnostic.span.file);
            CHECK(diagnostic.fixes.empty());
            auto json = diagnostics.render_json(belgrade->sources);
            CHECK(json.find("\"resourceLimit\":{") != std::string::npos);
            CHECK(json.find("\"resource\":" + json_quote(limit.resource)) != std::string::npos);
            CHECK(json.find("\"limit\":0") != std::string::npos);
            CHECK(diagnostics.render_text(belgrade->sources)
                      .find("usage " + std::to_string(resource.used)) != std::string::npos);
        }
        Diagnostics recovered;
        REQUIRE(cfg::check_borrows(program, recovered));
        CHECK(recovered.all().empty());
    };
    auto abstract = abstract_program(*belgrade);
    inspect(abstract, "borrow-contracts");
    inspect(belgrade->module, "borrow-check");
}

TEST_CASE("pass budgets grow with the analyzed program", "[borrowing][borrow-budget]") {
    std::string source = "scoped struct Balkan { let vardar: Ref<Int> }\n";
    for (int k = 0; k < 67; ++k) {
        source += "func ohrid" + std::to_string(k) +
                  "(_ bursa: Balkan) -> Int { return bursa.vardar.pointee + " + std::to_string(k) +
                  " }\n";
    }
    source += "func main() -> Int { let ankara = 67; return ohrid0(Balkan(vardar: borrow ankara)) "
              "}\n";
    auto belgrade = borrow_compile(source, false);
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    auto inspect = [](auto& program) {
        cfg::borrow::Report used;
        Diagnostics diagnostics;
        REQUIRE(cfg::check_borrows(program, diagnostics, &used));
        cfg::borrow::Limits counting;
        counting.total_work = 0;
        counting.work_per_point = 1;
        Diagnostics counted;
        REQUIRE_FALSE(cfg::check_borrows(program, counted, nullptr, counting));
        REQUIRE(counted.all().size() == 1);
        auto points = counted.all().front().resource_limit->limit;
        CHECK(points > 67 * 2);
        cfg::borrow::Limits defaults;
        CHECK(used.work < points * defaults.work_per_point);
        CHECK(used.cells < points * defaults.cells_per_point);
        cfg::borrow::Limits scaled;
        scaled.total_work = used.work / 2;
        scaled.total_cells = used.cells / 2;
        CHECK(cfg::check_borrows(program, diagnostics, nullptr, scaled));
        auto fixed = scaled;
        fixed.work_per_point = fixed.cells_per_point = 0;
        Diagnostics exhausted;
        CHECK_FALSE(cfg::check_borrows(program, exhausted, nullptr, fixed));
        REQUIRE(exhausted.all().size() == 1);
        const auto& resource = *exhausted.all().front().resource_limit;
        CHECK(resource.scope == "pass");
        CHECK((resource.limit == scaled.total_work || resource.limit == scaled.total_cells));
    };
    auto abstract = abstract_program(*belgrade);
    cfg::bind_call_accesses(abstract);
    inspect(abstract);
    inspect(belgrade->module);
}

TEST_CASE("an analyzed subset keeps the whole program's pass budget",
          "[borrowing][borrow-budget]") {
    std::string source = "scoped struct Balkan { let vardar: Ref<Int> }\n";
    for (int k = 0; k < 67; ++k) {
        source += "func ohrid" + std::to_string(k) +
                  "(_ bursa: Balkan) -> Int { return bursa.vardar.pointee + " + std::to_string(k) +
                  " }\n";
    }
    source += "func main() -> Int { let ankara = 67; return ohrid0(Balkan(vardar: borrow ankara)) "
              "}\n";
    auto belgrade = borrow_compile(source, false);
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    const auto& module = belgrade->module;
    auto scope = main_call_closure(module);
    cfg::borrow::Report all, subset;
    Diagnostics diagnostics;
    REQUIRE(cfg::check_borrows(module, diagnostics, &all));
    cfg::borrow::Limits limits;
    limits.scope = &scope;
    REQUIRE(cfg::check_borrows(module, diagnostics, &subset, limits));
    CHECK(subset.functions > 0);
    CHECK(subset.functions < all.functions);
    cfg::borrow::Limits counting;
    counting.total_work = 0;
    counting.work_per_point = 1;
    Diagnostics counted;
    REQUIRE_FALSE(cfg::check_borrows(module, counted, nullptr, counting));
    REQUIRE(counted.all().size() == 1);
    auto points = counted.all().front().resource_limit->limit;
    size_t subset_points = 0;
    for (size_t f = 1; f < module.functions.size(); ++f) {
        if (scope[f]) {
            for (const auto& block : module.functions[f].blocks) {
                subset_points += 1 + block.instructions.size();
            }
        }
    }
    auto tight = counting;
    tight.work_per_point = (subset.work + points - 1) / points;
    tight.scope = &scope;
    REQUIRE(subset.work > tight.work_per_point * subset_points);
    Diagnostics passed;
    CHECK(cfg::check_borrows(module, passed, nullptr, tight));
    CHECK(passed.all().empty());
}

TEST_CASE("borrow relation and partition budgets retain distinct explanations",
          "[borrowing][borrow-budget]") {
    const std::vector<std::pair<std::string, std::string>> balkan_cases{
        {R"(func skopje(_ bursa: inout [Int; 2], _ ankara: Int, _ izmir: Int) {
            if ankara != izmir { let vardar = borrow bursa[ankara]; bursa[izmir] = 67; print(vardar.pointee) }
        })",
         "relation-facts"},
        {R"(import builtin
        func skopje(_ bursa: inout [Int; 2]) {
            let span = builtin.write_span<Int, 2>(&bursa)
            let (vardar, drina) = builtin.split_write<Int>(consume span, 1)
            vardar[0] = 67; drina[0] = 7
        })",
         "partition-facts"}};
    for (const auto& [source, expected] : balkan_cases) {
        CAPTURE(expected);
        auto belgrade = borrow_compile(source, false);
        INFO(belgrade->diagnostics.render_text(belgrade->sources));
        REQUIRE(belgrade->ok());
        cfg::borrow::Limits limits;
        limits.facts = 0;
        auto inspect = [&](auto& program) {
            cfg::bind_call_accesses(program);
            Diagnostics diagnostics;
            CHECK_FALSE(cfg::check_borrows(program, diagnostics, nullptr, limits));
            REQUIRE_FALSE(diagnostics.all().empty());
            REQUIRE(diagnostics.all().front().resource_limit);
            CHECK(diagnostics.all().front().resource_limit->resource == expected);
        };
        auto abstract = abstract_program(*belgrade);
        inspect(abstract);
        inspect(belgrade->module);
    }
}

TEST_CASE("scalar demand keeps correlated loans while unrelated fields scale",
          "[borrowing][borrow-demand]") {
    size_t belgrade_previous = 0;
    for (unsigned count : {4u, 8u, 16u, 32u}) {
        CAPTURE(count);
        auto belgrade = borrow_compile(balkan_fields(count), false);
        INFO(belgrade->diagnostics.render_text(belgrade->sources));
        REQUIRE(belgrade->ok());
        cfg::borrow::Limits limits;
        limits.states = 8192;
        auto inspect = [&](auto& program) {
            cfg::bind_call_accesses(program);
            cfg::borrow::Report report;
            report.detailed = true;
            Diagnostics diagnostics;
            REQUIRE(cfg::check_borrows(program, diagnostics, &report, limits));
            size_t points = 0;
            for (const auto& function : report.per_function) {
                if (program.functions[function.function.value].name.find("skopje") !=
                    std::string::npos) {
                    points = function.states;
                    CAPTURE(points, function.max_variants, function.work, function.cells);
                    CHECK(function.max_variants <= 4);
                }
            }
            REQUIRE(points > 0);
            return points;
        };
        auto abstract = abstract_program(*belgrade);
        auto collect_points = inspect(abstract);
        auto mir_points = inspect(belgrade->module);
        // The MIR is checked after result forwarding, which computes `flags` into its binding:
        // its Store, a point in each of the two borrow variants, is gone.
        CHECK(collect_points == mir_points + 2);
        if (belgrade_previous) {
            CHECK(mir_points < 3 * belgrade_previous);
        }
        belgrade_previous = mir_points;
    }
    auto unsafe = borrow_compile(balkan_fields(8, true), true);
    REQUIRE_FALSE(unsafe->ok());
    REQUIRE_FALSE(unsafe->diagnostics.all().empty());
    CHECK(unsafe->diagnostics.all().front().code == "E0211");
    auto unchecked = borrow_compile(balkan_fields(8, true), false);
    REQUIRE(unchecked->ok());
    auto reject = [&](auto& program) {
        cfg::bind_call_accesses(program);
        Diagnostics diagnostics;
        CHECK_FALSE(cfg::check_borrows(program, diagnostics));
        REQUIRE_FALSE(diagnostics.all().empty());
        CHECK(diagnostics.all().front().code == "E0211");
    };
    auto abstract = abstract_program(*unchecked);
    reject(abstract);
    reject(unchecked->module);
}

TEST_CASE("borrow cancellation remains distinct from resource exhaustion",
          "[borrowing][borrow-budget]") {
    auto belgrade = borrow_compile(belgrade_borrow, false);
    REQUIRE(belgrade->ok());
    std::atomic<bool> cancelled{true};
    cfg::borrow::Limits limits;
    limits.cancel = &cancelled;
    Diagnostics diagnostics;
    CHECK_THROWS_AS(cfg::check_borrows(belgrade->module, diagnostics, nullptr, limits), Cancelled);
    CHECK(diagnostics.all().empty());
    cancelled = false;
    REQUIRE(cfg::check_borrows(belgrade->module, diagnostics, nullptr, limits));
}

TEST_CASE("resolved comparisons do not keep equivalent dispatch paths apart",
          "[borrowing][borrow-demand]") {
    std::string belgrade = "func skopje(_ izmir: Int, _ vardar: Ref<Int>) -> Int {\n";
    belgrade += "var bursa = 67\n";
    for (unsigned i = 0; i < 16; ++i) {
        if (i) {
            belgrade += "else ";
        }
        belgrade += "if izmir == " + std::to_string(i) + " { bursa = " + std::to_string(i) + " }\n";
    }
    belgrade += "print(bursa)\nreturn vardar.pointee\n}\n";
    auto ankara = borrow_compile(belgrade, false);
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    auto inspect = [&](auto& program) {
        cfg::bind_call_accesses(program);
        cfg::borrow::Report report;
        report.detailed = true;
        Diagnostics diagnostics;
        REQUIRE(cfg::check_borrows(program, diagnostics, &report));
        REQUIRE_FALSE(report.per_function.empty());
        CHECK(report.per_function.front().max_variants == 1);
    };
    auto abstract = abstract_program(*ankara);
    inspect(abstract);
    inspect(ankara->module);
}

TEST_CASE("borrow point budget boundaries and detailed reports are deterministic",
          "[borrowing][borrow-budget]") {
    auto belgrade = borrow_compile(belgrade_borrow, false);
    REQUIRE(belgrade->ok());
    cfg::borrow::Report first, second;
    first.detailed = second.detailed = true;
    Diagnostics diagnostics;
    REQUIRE(cfg::check_borrows(belgrade->module, diagnostics, &first));
    REQUIRE(cfg::check_borrows(belgrade->module, diagnostics, &second));
    CHECK(first.states == second.states);
    CHECK(first.cells == second.cells);
    CHECK(first.work == second.work);
    REQUIRE(first.per_function.size() == second.per_function.size());
    size_t maximum = 0;
    for (size_t i = 0; i < first.per_function.size(); ++i) {
        const auto& bursa = first.per_function[i];
        maximum = std::max(maximum, bursa.states);
        CHECK(bursa.states == second.per_function[i].states);
        CHECK(bursa.max_variants == second.per_function[i].max_variants);
    }
    cfg::borrow::Limits limits;
    // The allocation-slot budget includes the reserved point zero; reported states do not.
    limits.states = maximum + 1;
    REQUIRE(cfg::check_borrows(belgrade->module, diagnostics, nullptr, limits));
    limits.states = maximum;
    CHECK_FALSE(cfg::check_borrows(belgrade->module, diagnostics, nullptr, limits));
    REQUIRE(diagnostics.all().size() == 1);
    CHECK(diagnostics.all().front().resource_limit->used == maximum);
    CHECK(diagnostics.all().front().resource_limit->limit == maximum);
}

TEST_CASE("scalar demand preserves native behavior and branch precision",
          "[borrowing][borrow-demand][native]") {
    auto belgrade = balkan_fields(6);
    belgrade.replace(belgrade.find("func main() {}"), std::string::npos, R"(
func main() -> Int {
    return skopje(false, true, false, true, false, true, false) +
           skopje(true, false, true, false, true, false, true)
})");
    check_native_parity(belgrade, 67, "1\n0\n1\n0\n1\n0\n0\n1\n0\n1\n0\n1\n");
}

TEST_CASE("scalar demand propagates selected fields stores and saved index facts",
          "[borrowing][borrow-demand]") {
    const std::vector<BorrowCase> balkan_cases{
        {"selected nested field", R"(
struct Ohrid { var index: Int; var noise: Int }
struct Balkan { var inner: Ohrid; var noise: Int }
func belgrade(_ bursa: inout [Int; 3], _ ankara: Int, _ izmir: Int, _ flag: Bool) {
    if ankara != izmir {
        var sarajevo = Balkan(inner: Ohrid(index: ankara, noise: if flag { 1 } else { 0 }), noise: 67)
        sarajevo.inner.noise = 7
        let vardar = borrow bursa[sarajevo.inner.index]
        bursa[izmir] = 67
        print(vardar.pointee)
    }
})",
         BorrowExpectation::ValidBoth},
        {"store changes the selected index", R"(
struct Ohrid { var index: Int; var noise: Int }
func belgrade(_ bursa: inout [Int; 3], _ ankara: Int, _ izmir: Int) {
    if ankara != izmir {
        var sarajevo = Ohrid(index: ankara, noise: 67)
        sarajevo.index = izmir
        let vardar = borrow bursa[sarajevo.index]
        bursa[izmir] = 67
        print(vardar.pointee)
    }
})",
         BorrowExpectation::BorrowViolation, "E0211"},
        {"captured index survives local reassignment", R"(
func belgrade(_ bursa: inout [Int; 3], _ ankara: Int, _ izmir: Int) {
    if ankara != izmir {
        var ohrid = ankara
        let vardar = borrow bursa[ohrid]
        ohrid = izmir
        bursa[ohrid] = 67
        print(vardar.pointee)
    }
})",
         BorrowExpectation::ValidBoth},
        {"tuple unpack retains relevant field", R"(
func belgrade(_ bursa: inout [Int; 3], _ ankara: Int, _ izmir: Int) {
    if ankara != izmir {
        let sarajevo = (ankara, 67)
        let (ohrid, _) = sarajevo
        let vardar = borrow bursa[ohrid]
        bursa[izmir] = 67
        print(vardar.pointee)
    }
})",
         BorrowExpectation::ValidBoth},
    };
    for (const auto& balkan : balkan_cases) {
        check_borrow_case(balkan);
    }
}

TEST_CASE("resource diagnostic metadata is optional escaped and bounded",
          "[borrow-budget][diagnostics]") {
    Sources belgrade;
    auto ankara = belgrade.add("bursa.yugo", "67\n");
    Diagnostics ohrid;
    Diagnostic izmir{Severity::Error, "E0900", "analysis limit", {ankara, 0, 2}, {}, {}, {}};
    izmir.resource_limit = std::make_shared<const ResourceLimit>(ResourceLimit{
        "analysis-points", "borrow-check", "provenance", "function", "sarajevo\"\n", 67, 66});
    ohrid.emit(izmir);
    auto json = ohrid.render_json(belgrade);
    CHECK(json.find("\"function\":\"sarajevo\\\"\\u000a\"") != std::string::npos);
    CHECK(json.find("\"used\":67,\"limit\":66") != std::string::npos);
    CHECK(ohrid.render_text(belgrade).find("usage 67, limit 66") != std::string::npos);
    Diagnostics pristina;
    auto bursa = *izmir.resource_limit;
    bursa.function = std::string(10000, 'b');
    auto original = std::make_shared<const ResourceLimit>(std::move(bursa));
    izmir.resource_limit = original;
    pristina.emit(std::move(izmir));
    CHECK(pristina.truncated());
    CHECK(pristina.render_json(belgrade).size() < 5000);
    CHECK(original->function.size() == 10000);
    auto mutable_edirne = std::make_shared<ResourceLimit>(*original);
    mutable_edirne->function = "edirne";
    Diagnostic edirne;
    edirne.resource_limit = mutable_edirne;
    Diagnostics pristina_snapshot;
    pristina_snapshot.emit(std::move(edirne));
    mutable_edirne->function = "changed";
    CHECK(pristina_snapshot.all().front().resource_limit->function == "edirne");
    Diagnostics sofia;
    sofia.emit({Severity::Error, "E0203", "incompatible types", {ankara, 0, 2}, {}, {}, {}});
    CHECK(sofia.render_json(belgrade).find("resourceLimit") == std::string::npos);
    CHECK(sofia.render_json(belgrade).find("\"schemaVersion\":1") != std::string::npos);
}

TEST_CASE("scalar demand path bounds conservatively retain the whole local",
          "[borrowing][borrow-demand]") {
    cfg::borrow::DemandPaths bursa;
    for (uint32_t i = 0; i < 129; ++i) {
        cfg::borrow::demand_add(bursa, {i});
    }
    REQUIRE(bursa == cfg::borrow::DemandPaths{{}});
    cfg::borrow::DemandPaths izmir;
    cfg::borrow::demand_add(izmir, cfg::borrow::DemandPath(33, 67));
    REQUIRE(izmir == cfg::borrow::DemandPaths{{}});
    cfg::borrow::demand_add(izmir, {7});
    CHECK(izmir == cfg::borrow::DemandPaths{{}});
}

TEST_CASE("increased point default admits long precise borrow graphs",
          "[borrowing][borrow-budget]") {
    std::string belgrade = "func belgrade(_ vardar: Ref<Int>) {\n";
    for (unsigned i = 0; i < 4500; ++i) {
        belgrade += "print(vardar.pointee)\n";
    }
    belgrade += "}\n";
    auto ankara = borrow_compile(belgrade, false);
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    cfg::borrow::Report report;
    report.detailed = true;
    Diagnostics diagnostics;
    REQUIRE(cfg::check_borrows(ankara->module, diagnostics, &report));
    REQUIRE_FALSE(report.per_function.empty());
    CHECK(report.per_function.front().states > 8192);
    CHECK(report.per_function.front().max_variants == 1);
    cfg::borrow::Limits old_limits;
    old_limits.states = 8192;
    CHECK_FALSE(cfg::check_borrows(ankara->module, diagnostics, nullptr, old_limits));
    REQUIRE(diagnostics.all().size() == 1);
    CHECK(diagnostics.all().front().resource_limit->resource == "analysis-points");
}

TEST_CASE("decoder scalar arguments do not multiply borrow paths", "[borrowing][borrow-demand]") {
    std::string belgrade =
        "struct BalkanCpu { var vardar: Int }\nfunc edirne(_ cpu: inout BalkanCpu";
    for (unsigned i = 0; i < 16; ++i) {
        belgrade += ", _ bursa" + std::to_string(i) + ": Int";
    }
    belgrade += ") { cpu.vardar += 7";
    for (unsigned i = 0; i < 16; ++i) {
        belgrade += " + bursa" + std::to_string(i);
    }
    belgrade += R"( }
func skopje(_ cpu: inout BalkanCpu, _ opcode: u32) -> Int {
    if opcode == 0xffffffff { return cpu.vardar }
)";
    for (unsigned i = 0; i < 16; ++i) {
        belgrade += "let bursa" + std::to_string(i) + " = if opcode & " + std::to_string(1u << i) +
                    " == 0 { 0 } else { 1 }\n";
    }
    belgrade += "edirne(&cpu";
    for (unsigned i = 0; i < 16; ++i) {
        belgrade += ", bursa" + std::to_string(i);
    }
    belgrade += R"()
    return cpu.vardar
}
func main() -> Int { var ohrid = BalkanCpu(vardar: 60); return skopje(&ohrid, 0) }
)";
    check_borrow_case(
        {"Balkan instruction operands", belgrade, BorrowExpectation::ValidBoth, "", 67});
}

TEST_CASE("point exhaustion retries a bounded conservative proof", "[borrowing][borrow-budget]") {
    for (bool conflict : {false, true}) {
        CAPTURE(conflict);
        auto belgrade = borrow_compile(balkan_branches(conflict), false);
        INFO(belgrade->diagnostics.render_text(belgrade->sources));
        REQUIRE(belgrade->ok());
        auto inspect = [&](auto& program) {
            cfg::bind_call_accesses(program);
            cfg::borrow::Limits limits;
            limits.states = 1024;
            cfg::borrow::Report report;
            Diagnostics diagnostics;
            CHECK(cfg::check_borrows(program, diagnostics, &report, limits) == !conflict);
            INFO(diagnostics.render_text(belgrade->sources));
            CHECK(report.precision_retries > 0);
            if (conflict) {
                // A widened conflict is not evidence of an actual violation. Preserve
                // precise exhaustion, and never let an unproved body through.
                REQUIRE(diagnostics.all().size() == 1);
                CHECK(diagnostics.all().front().code == "E0900");
                REQUIRE(diagnostics.all().front().resource_limit);
                CHECK(diagnostics.all().front().resource_limit->resource == "analysis-points");
                CHECK(diagnostics.all().front().resource_limit->limit == 1024);
            } else {
                CHECK(diagnostics.all().empty());
                // Failed precise exploration is still charged to the enclosing pass.
                auto bounded = limits;
                bounded.total_work = report.work - 1;
                bounded.work_per_point = 0;
                Diagnostics exhausted;
                CHECK_FALSE(cfg::check_borrows(program, exhausted, nullptr, bounded));
                REQUIRE_FALSE(exhausted.all().empty());
                REQUIRE(exhausted.all().front().resource_limit);
                CHECK(exhausted.all().front().resource_limit->scope == "pass");
            }
        };
        auto abstract = abstract_program(*belgrade);
        inspect(abstract);
        inspect(belgrade->module);
    }
}

TEST_CASE("large scalar initializers use compact borrow liveness", "[borrowing][borrow-budget]") {
    std::string source = "struct BalkanTrace {\n";
    for (unsigned i = 0; i < 8; ++i) {
        source += "var bursa" + std::to_string(i) + ": [u32; 4096] = [0; 4096]\n";
    }
    source += R"(}
func skopje(_ vardar: borrowing Int, _ izmir: Int) -> Int {
    var ohrid = BalkanTrace()
    let drina = borrow vardar
    ohrid.bursa0[izmir] = 67
    return drina.pointee + Int(ohrid.bursa0[izmir])
}
func main() -> Int { let ankara = 0; return skopje(ankara, 7) }
)";
    auto belgrade = borrow_compile(source, false);
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    auto inspect = [&](auto& program) {
        cfg::bind_call_accesses(program);
        cfg::borrow::Report report;
        Diagnostics diagnostics;
        REQUIRE(cfg::check_borrows(program, diagnostics, &report));
        CHECK(report.precision_retries == 0);
        CHECK(report.states < 1024);
        CHECK(report.cells < 1000000);
    };
    auto abstract = abstract_program(*belgrade);
    inspect(abstract);
    inspect(belgrade->module);
    check_native_parity(source, 67);
}

TEST_CASE("conservative borrow retry preserves native behavior", "[borrowing][borrow-budget]") {
    check_native_parity(balkan_branches(), 67);
}

TEST_CASE("MIR checking honors the configured function budget", "[borrowing][borrow-budget]") {
    auto belgrade = borrow_compile(belgrade_borrow, true);
    REQUIRE(belgrade->ok());
    cfg::borrow::Budgets limits;
    limits.states = 1;
    Diagnostics edirne;
    REQUIRE_FALSE(mir::check_borrows(belgrade->module, edirne, nullptr, 1, nullptr, limits));
    REQUIRE(edirne.all().size() == 1);
    REQUIRE(edirne.all()[0].resource_limit);
    const auto& budget = *edirne.all()[0].resource_limit;
    CHECK(budget.phase == "borrow-check");
    CHECK(budget.resource == "analysis-points");
    CHECK(budget.limit == 1);

    CompileOptions options;
    options.borrow_limits.type_depth = 257;
    auto invalid = compile({{"edirne.yugo", belgrade_borrow}}, options);
    REQUIRE_FALSE(invalid->ok());
    REQUIRE(invalid->diagnostics.all().size() == 1);
    CHECK(invalid->diagnostics.all()[0].code == "E0001");
}
