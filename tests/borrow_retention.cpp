#include "../src/collect/borrow_types.h"
#include "borrow_harness.h"
#include "collection_support.h"
#include "yugo/cfg/loans.h"

using namespace yugo;
using namespace yugo::test;

namespace {
const std::string sarajevo_copy = R"(import core
func sarajevo_copy(_ mostar: inout core.LocalVector<u8>, _ izmir: ReadSpan<u8>) {
    for edirne in izmir { mostar.append(edirne) }
}
)";
const std::string sarajevo_main = R"(
func main() -> Int {
    region skopje {
        var mostar = region.vector<u8>()
        sarajevo(&mostar)
        return Int(mostar.at(0).pointee) + Int(mostar.at(1).pointee)
    }
}
)";
const std::string sarajevo_invoke = R"(
func sarajevo(_ mostar: inout core.LocalVector<u8>) {
    let izmir: [u8; 2] = [60, 7]
    sarajevo_copy(&mostar, core.read_span(izmir))
}
)";

// Exercise both CFG adapters and both summary schedulers. Invalid sources compile
// only in trusted mode to expose their MIR, and are never executed.
void expect_retention(const std::string& source, std::string_view code = {}) {
    INFO(source);
    for (auto profile : {Profile::Debug, Profile::Release}) {
        auto c = collection_test::compile_source(source, false, profile);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto check = [&](const auto& program) {
            for (bool parallel : {false, true}) {
                CAPTURE(parallel, code);
                cfg::borrow::Limits limits;
                limits.jobs = 4;
                limits.parallel_functions = parallel ? 1 : SIZE_MAX;
                Diagnostics diagnostics;
                bool valid = cfg::check_borrows(program, diagnostics, nullptr, limits);
                INFO(diagnostics.render_text(c->sources));
                REQUIRE(valid == code.empty());
                if (!code.empty()) {
                    REQUIRE(!diagnostics.all().empty());
                    CHECK(diagnostics.all().front().code == code);
                }
            }
        };
        auto& sem = c->semantics;
        detail::BorrowTypes types(sem.types, sem.bodies, sem.globals);
        detail::BorrowProgram program{types, sem.bodies, sem.body_definitions,
                                      sem.body_scalar_inputs, sem.globals};
        check(program);
        check(c->module);
    }
}
} // namespace

TEST_CASE("scalar copying does not retain a span in caller lent LocalVector storage",
          "[borrowing][borrow-retention][regions][native]") {
    auto source = sarajevo_copy + sarajevo_invoke + sarajevo_main;
    expect_retention(source);
    collection_test::execute(source);
}

TEST_CASE("nonretaining helpers permit source mutation after the call",
          "[borrowing][borrow-retention][native]") {
    auto source = sarajevo_copy + R"(
func main() -> Int {
    region skopje {
        var mostar = region.vector<u8>()
        var izmir: [u8; 2] = [60, 7]
        sarajevo_copy(&mostar, core.read_span(izmir))
        izmir[0] = 67
        return Int(mostar.at(0).pointee) + Int(mostar.at(1).pointee)
    }
}
)";
    expect_retention(source);
    collection_test::execute(source);
}

TEST_CASE("retention summaries compose across helpers and keep targets separate",
          "[borrowing][borrow-retention]") {
    SECTION("an unused span has no retention effect") {
        expect_retention(R"(import core
func edirne(_ mostar: inout core.LocalVector<u8>, _ izmir: ReadSpan<u8>) {}
func sarajevo(_ mostar: inout core.LocalVector<u8>) {
    let izmir: [u8; 2] = [60, 7]
    edirne(&mostar, core.read_span(izmir))
}
func main() {}
)");
    }
    SECTION("helper chain") {
        expect_retention(sarajevo_copy + R"(
func edirne(_ mostar: inout core.LocalVector<u8>, _ izmir: ReadSpan<u8>) {
    sarajevo_copy(&mostar, izmir)
}
func sarajevo(_ mostar: inout core.LocalVector<u8>) {
    let izmir: [u8; 2] = [60, 7]
    edirne(&mostar, core.read_span(izmir))
}
)" + sarajevo_main);
    }
    SECTION("only the second destination retains the source") {
        expect_retention(R"(import core
scoped struct Cetinje { var izmir: ReadSpan<u8> }
func edirne(_ mostar: inout core.LocalVector<u8>, _ cetinje: inout Cetinje,
            _ izmir: ReadSpan<u8>) {
    mostar.append(izmir[0])
    cetinje.izmir = izmir
}
func sarajevo(_ mostar: inout core.LocalVector<u8>) {
    let izmir: [u8; 2] = [60, 7]
    var cetinje = Cetinje(izmir: core.read_span(izmir))
    edirne(&mostar, &cetinje, core.read_span(izmir))
    assert(cetinje.izmir[1] == 7)
}
func main() {}
)");
    }
}

TEST_CASE("retained spans and projected references still require caller lifetimes",
          "[borrowing][borrow-retention][diagnostics]") {
    for (bool projection : {false, true}) {
        CAPTURE(projection);
        auto element = projection ? "Ref<u8>" : "ReadSpan<u8>";
        auto value = projection ? "borrow izmir[0]" : "izmir";
        expect_retention(std::string("import core\nfunc edirne(_ mostar: inout core.LocalVector<") +
                             element + ">, _ izmir: ReadSpan<u8>) { mostar.append(" + value + R"() }
func sarajevo(_ mostar: inout core.LocalVector<)" +
                             element + R"(>) {
    let izmir: [u8; 2] = [60, 7]
    edirne(&mostar, core.read_span(izmir))
}
func main() {}
)",
                         "E0232");
    }
    SECTION("conditional replacement through a reference") {
        expect_retention(R"(import core
scoped struct Cetinje { var izmir: ReadSpan<u8> }
func edirne(_ cetinje: MutRef<Cetinje>, _ izmir: ReadSpan<u8>, _ bursa: Bool) {
    if bursa { cetinje.pointee = Cetinje(izmir: izmir) }
}
func sarajevo(_ cetinje: inout Cetinje) {
    let izmir: [u8; 2] = [60, 7]
    edirne(inout cetinje, core.read_span(izmir), true)
}
func main() {}
)",
                         "E0232");
    }
    SECTION("a direct store remains recorded when overwritten") {
        expect_retention(R"(import core
scoped struct Cetinje { var izmir: ReadSpan<u8> }
func edirne(_ cetinje: inout Cetinje, _ izmir: ReadSpan<u8>, _ bursa: ReadSpan<u8>) {
    cetinje.izmir = izmir
    cetinje.izmir = bursa
}
func sarajevo(_ cetinje: inout Cetinje, _ bursa: ReadSpan<u8>) {
    let izmir: [u8; 2] = [60, 7]
    edirne(&cetinje, core.read_span(izmir), bursa)
}
func main() {}
)",
                         "E0232");
    }
}

TEST_CASE("retention precision does not grant conflicting call access",
          "[borrowing][borrow-retention][diagnostics]") {
    expect_retention(sarajevo_copy + R"(
func main() {
    region skopje {
        var mostar = region.vector<u8>()
        mostar.append(67)
        sarajevo_copy(&mostar, mostar.span())
    }
}
)",
                     "E0211");
}

TEST_CASE("recursive and raw copy effects remain conservative",
          "[borrowing][borrow-retention][diagnostics]") {
    SECTION("recursive helper") {
        expect_retention(R"(import core
func edirne(_ mostar: inout core.LocalVector<u8>, _ izmir: ReadSpan<u8>, _ bursa: Int) {
    if bursa > 0 { edirne(&mostar, izmir, bursa - 1) }
}
func sarajevo(_ mostar: inout core.LocalVector<u8>) {
    let izmir: [u8; 2] = [60, 7]
    edirne(&mostar, core.read_span(izmir), 0)
}
func main() {}
)",
                         "E0232");
    }
    SECTION("raw bulk copy") {
        expect_retention(R"(import core
func sarajevo(_ mostar: inout core.LocalVector<u8>) {
    let izmir: [u8; 2] = [60, 7]
    mostar.append_all(core.read_span(izmir))
}
func main() {}
)",
                         "E0232");
    }
}

TEST_CASE("retention remains conservative for indirect and skipped bodies",
          "[borrowing][borrow-retention][diagnostics]") {
    SECTION("indirect call") {
        expect_retention(sarajevo_copy + R"(
func sarajevo(_ mostar: inout core.LocalVector<u8>,
              _ edirne: (inout core.LocalVector<u8>, ReadSpan<u8>) -> ()) {
    let izmir: [u8; 2] = [60, 7]
    edirne(&mostar, core.read_span(izmir))
}
func main() {}
)",
                         "E0232");
    }
    SECTION("body outside the checked scope") {
        auto c =
            collection_test::compile_source(sarajevo_copy + sarajevo_invoke + sarajevo_main, false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        std::vector<bool> scope(c->module.functions.size(), true);
        size_t skipped = 0;
        for (size_t f = 1; f < c->module.functions.size(); ++f) {
            if (c->module.functions[f].name == "Main.sarajevo_copy") {
                scope[f] = false;
                ++skipped;
            }
        }
        REQUIRE(skipped == 1);
        for (unsigned jobs : {1u, 4u}) {
            cfg::borrow::Limits limits;
            limits.scope = &scope;
            limits.parallel_functions = 1;
            limits.jobs = jobs;
            Diagnostics diagnostics;
            CHECK_FALSE(cfg::check_borrows(c->module, diagnostics, nullptr, limits));
            REQUIRE(!diagnostics.all().empty());
            CHECK(diagnostics.all().front().code == "E0232");
        }
    }
}

TEST_CASE("retained views keep their source live through helper chains",
          "[borrowing][borrow-retention][diagnostics]") {
    expect_retention(R"(import core
scoped struct Cetinje { var izmir: ReadSpan<u8> }
func edirne(_ cetinje: inout Cetinje, _ izmir: ReadSpan<u8>) { cetinje.izmir = izmir }
func sarajevo(_ cetinje: inout Cetinje, _ izmir: ReadSpan<u8>) { edirne(&cetinje, izmir) }
func main() {
    var izmir: [u8; 2] = [60, 7]
    let bursa: [u8; 2] = [7, 60]
    var cetinje = Cetinje(izmir: core.read_span(bursa))
    sarajevo(&cetinje, core.read_span(izmir))
    izmir[0] = 67
    print(cetinje.izmir[0])
}
)",
                     "E0211");
}

TEST_CASE("generic element copying cannot discard reference retention",
          "[borrowing][borrow-retention][diagnostics]") {
    expect_retention(R"(import core
func edirne<T: ?Storable & Copyable>(_ mostar: inout core.LocalVector<T>, _ izmir: ReadSpan<T>) {
    for bursa in izmir { mostar.append(bursa) }
}
func sarajevo(_ mostar: inout core.LocalVector<Ref<u8>>) {
    let izmir: u8 = 67
    let bursa: [Ref<u8>; 1] = [borrow izmir]
    edirne(&mostar, core.read_span(bursa))
}
func main() {}
)",
                     "E0232");
}

TEST_CASE("retention relation precision bounds fall back to unknown",
          "[borrowing][borrow-retention][borrow-budget]") {
    std::string source = R"(import core
scoped struct Cetinje { var izmir: ReadSpan<u8> }
func edirne(_ cetinje: inout Cetinje)";
    for (unsigned i = 0; i < 130; ++i) {
        source += ", _ bursa" + std::to_string(i) + ": ReadSpan<u8>";
    }
    source += ") {\n";
    for (unsigned i = 0; i < 129; ++i) {
        source += "cetinje.izmir = bursa" + std::to_string(i) + "\n";
    }
    source += R"(}
func sarajevo(_ cetinje: inout Cetinje, _ mostar: ReadSpan<u8>) {
    let izmir: [u8; 2] = [60, 7]
    edirne(&cetinje)";
    for (unsigned i = 0; i < 129; ++i) {
        source += ", mostar";
    }
    source += ", core.read_span(izmir))\n}\nfunc main() {}\n";
    // The final source is unused, but exceeding the relation bound must never
    // publish a truncated summary that accidentally proves its absence.
    expect_retention(source, "E0232");
}

TEST_CASE("staged calls use the selected body's retention summary",
          "[borrowing][borrow-retention][bulga]") {
    const std::string source = R"(import core
scoped struct Edirne { var drina: ReadSpan<u8>; var nis: Int = 0 }
func mostar<const N: Int>(_ han: inout Edirne, _ izmir: ReadSpan<u8>) {
    const if N == 1 { han.drina = izmir } else { han.nis += Int(izmir[0]) }
}
func belgrade(_ han: inout Edirne) {
    let skopje: [u8; 2] = [67, 3]
    mostar<)";
    auto call = [&](int n) {
        return source + std::to_string(n) + R"(>(&han, core.read_span(skopje))
}
func main() -> Int {
    let kars: [u8; 2] = [1,2]
    var han = Edirne(drina: core.read_span(kars))
    belgrade(&han)
    return han.nis
}
)";
    };
    expect_retention(call(0));
    expect_retention(call(1), "E0232");
}
