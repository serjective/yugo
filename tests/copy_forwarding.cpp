#include "collection_support.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>

using namespace yugo;

namespace {
constexpr auto kapija = R"(
import core
struct Kapija {
    let id: Int
    deinit { print(self.id) }
}
enum Most { case otvoren(Shared<Kapija>); case zatvoren }
)";

struct Run {
    uint64_t result = 0;
    std::string output;
};
Run interpret(const Compilation& c) {
    auto result = mir::interpret(c.module, {}, 20000000);
    INFO(result.error);
    REQUIRE(result.ok());
    return {result.result, result.output};
}
std::unique_ptr<Compilation> debug_build(const std::string& body) {
    auto c = collection_test::compile_source(std::string(kapija) + body);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    return c;
}
}

TEST_CASE("copies at a last use before their drop become moves", "[mir][copy-forwarding]") {
    auto body = R"(
// The binding and the copy wrapped around it: `return .ok(kapija)` copies kapija, then
// drops it with the scope.
func otvori(_ most: Most) -> Result<Shared<Kapija>, Int> {
    switch consume most {
    case .otvoren(let kapija): return .ok(kapija)
    case .zatvoren: return .err(7)
    }
}
func prizren(_ id: Int) -> Shared<Kapija> {
    let kapija = core.shared(Kapija(id: id))
    return kapija
}
func main() -> Int {
    switch otvori(.otvoren(prizren(60))) {
    case .err(_): return 1
    case .ok(let kapija):
        // Nothing else holds the payload once otvori returns.
        switch core.take_unique(consume kapija) {
        case .err(_): return 2
        case .ok(let vlastita): print(vlastita.pointee.id + 7)
        }
    }
    return 67
}
)";
    auto plain = debug_build(body);
    auto expected = interpret(*plain);
    CHECK(expected.result == 67);
    CHECK(expected.output == "67\n60\n");

    auto forwarded = debug_build(body);
    auto stats = mir::forward_copies(forwarded->module);
    CHECK(stats.forwarded >= 2);
    CHECK(stats.budget == 0);
    Diagnostics diagnostics;
    CHECK(mir::verify(forwarded->module, diagnostics));
    INFO(diagnostics.render_text(forwarded->sources));
    auto dump = mir::dump(forwarded->module);
    auto otvori = dump.substr(dump.find(" Main.otvori "));
    otvori = otvori.substr(0, otvori.find("\n}"));
    INFO(otvori);
    CHECK(otvori.find("= copy %") == std::string::npos);
    auto run = interpret(*forwarded);
    CHECK(run.result == expected.result);
    CHECK(run.output == expected.output);
    CHECK(mir::forward_copies(forwarded->module).forwarded == 0);
}

TEST_CASE("forwarding keeps hand-offs, earlier drops and borrowed sources as copies",
          "[mir][copy-forwarding]") {
    auto body = R"(
// The caller's binding still holds the payload, so the hand-off is never unique.
func predaj(_ kapija: Shared<Kapija>) -> Int {
    switch core.take_unique(consume kapija) {
    case .ok(_): return 1
    case .err(_): return 0
    }
}
func izmir() -> Int {
    let kapija = core.shared(Kapija(id: 7))
    let unique = predaj(kapija)
    print(60 + unique)
    return unique
}
// The inner copy goes first; the payload outlives the print.
func edirne(_ inner: Bool) {
    let kapija = core.shared(Kapija(id: 6))
    if inner {
        let kopija = kapija
        print(kopija.pointee.id + 55)
    }
    print(62)
}
// A view reads the source after the copy. MIR never reaches a moved-out local through a
// reference, so a source anything borrows keeps its copies.
func ohrid() -> (Shared<Kapija>, Int) {
    let kapija = core.shared(Kapija(id: 5))
    let pogled = borrow kapija
    return (kapija, pogled.pointee.pointee.id + 58)
}
func main() -> Int {
    let unique = izmir()
    edirne(true)
    let (kapija, broj) = ohrid()
    print(broj)
    print(kapija.pointee.id + 59)
    return 67 + unique
}
)";
    auto plain = debug_build(body);
    auto expected = interpret(*plain);
    CHECK(expected.result == 67);
    CHECK(expected.output == "60\n7\n61\n62\n6\n63\n64\n5\n");

    auto forwarded = debug_build(body);
    auto stats = mir::forward_copies(forwarded->module);
    CHECK(stats.escaped >= 2);
    CHECK(stats.referenced >= 1);
    Diagnostics diagnostics;
    CHECK(mir::verify(forwarded->module, diagnostics));
    auto run = interpret(*forwarded);
    CHECK(run.result == expected.result);
    CHECK(run.output == expected.output);
}

TEST_CASE("release builds forward copies with unchanged behavior",
          "[mir][copy-forwarding][native]") {
    collection_test::execute(std::string(kapija) + R"(
func otvori(_ most: Most) -> Result<Shared<Kapija>, Int> {
    switch consume most {
    case .otvoren(let kapija): return .ok(kapija)
    case .zatvoren: return .err(7)
    }
}
func predaj(_ kapija: Shared<Kapija>) -> Int {
    switch core.take_unique(consume kapija) {
    case .ok(_): return 1
    case .err(_): return 0
    }
}
func main() -> Int {
    let kapija = core.shared(Kapija(id: 60))
    let unique = predaj(kapija)
    var total = 0
    switch otvori(.otvoren(kapija)) {
    case .ok(let opet): total = opet.pointee.id + 7 + unique
    case .err(let broj): total = broj
    }
    print(total)
    return total
}
)");
}

TEST_CASE("forwarding budgets are per function", "[mir][copy-forwarding]") {
    std::string agir = "func agir() -> Int {\n    var total = 0\n";
    for (int k = 0; k < 40; ++k) {
        auto n = std::to_string(k);
        agir += "    let k" + n + " = core.shared(Kapija(id: " + n + "))\n    let c" + n + " = k" +
                n + "\n    total += c" + n + ".pointee.id\n";
    }
    agir += "    return total\n}\n";
    const std::string prizren = R"(
func prizren(_ id: Int) -> Shared<Kapija> {
    let kapija = core.shared(Kapija(id: id))
    return kapija
}
func main() -> Int { return prizren(67).pointee.id }
)";
    auto body_of = [](const Compilation& c, std::string_view name) {
        auto dump = mir::dump(c.module);
        auto at = dump.find(" Main." + std::string(name) + " ");
        REQUIRE(at != std::string::npos);
        auto body = dump.substr(at);
        return std::regex_replace(body.substr(0, body.find("\n}")), std::regex("@[0-9]+"), "@");
    };
    auto alone = debug_build(prizren);
    auto measured = mir::forward_copies(alone->module);
    REQUIRE(measured.forwarded >= 1);
    size_t limit = 1;
    for (;; limit *= 2) {
        REQUIRE(limit < (size_t{1} << 26));
        auto probe = debug_build(prizren);
        auto stats = mir::forward_copies(probe->module, limit);
        if (stats.budget == 0 && stats.forwarded == measured.forwarded) {
            break;
        }
    }
    auto expected = debug_build(prizren);
    mir::forward_copies(expected->module, limit);
    auto both = debug_build(agir + prizren);
    auto stats = mir::forward_copies(both->module, limit);
    CHECK(stats.budget >= 1);
    CHECK(body_of(*both, "prizren") == body_of(*expected, "prizren"));
    auto results_alone = debug_build(prizren);
    mir::forward_results(results_alone->module, limit);
    auto results_both = debug_build(agir + prizren);
    mir::forward_results(results_both->module, limit);
    CHECK(body_of(*results_both, "prizren") == body_of(*results_alone, "prizren"));
}
