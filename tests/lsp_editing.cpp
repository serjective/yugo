#include "lsp_support.h"
#include "yugo/support.h"
#include <fstream>
#include <set>

using namespace yugo;
using namespace lsp_test;

namespace {
struct Session {
    Client client;
    std::string uri = "untitled:ohrid";
    Marked marked;
    explicit Session(std::string_view source) : marked(lsp_test::marked(source)) {
        client.initialize(object({{"docsBase", "https://yugo.example/docs"}}), {"utf-16"});
        client.open(uri, marked.text);
    }
    json::Value at(size_t marker) const {
        auto lines = line_starts(marked.text);
        auto position =
            line_character(marked.text, lines, marked.offsets.at(marker), PositionEncoding::Utf16);
        return object(
            {{"textDocument", object({{"uri", uri}})},
             {"position", object({{"line", position.line}, {"character", position.character}})}});
    }
    std::set<std::string> labels(size_t marker) {
        auto result = client.request("textDocument/completion", at(marker));
        std::set<std::string> names;
        for (const auto& item : result.find("items")->items()) {
            names.insert(std::string(*item.string_field("label")));
        }
        return names;
    }
};
bool has(const std::set<std::string>& set, const std::string& value) {
    return set.contains(value);
}
}

TEST_CASE("completion offers members, scope names, modules and cases", "[lsp][editing]") {
    Session ohrid(R"(import core
// A lake of the Balkans.
struct Jezero {
    let depth: Int
    func deepest(_ extra: Int) -> Int { return self.depth + extra }
    static func create() -> Jezero { return Jezero(depth: 288) }
}
enum Obala { case north, south }
func sail(_ side: Obala, _ knots: Int) {}
func main() {
    let ohrid = Jezero(depth: 288)
    let broken: Int = true
    let a = ohrid.$
    let b = ohrid.de$
    let c = co$
    let d = core.buf$
    let e = Jezero.$
    sail(.$, 7)
    print(a)
}
)");
    auto members = ohrid.labels(0);
    CHECK(has(members, "depth"));
    CHECK(has(members, "deepest"));
    CHECK_FALSE(has(members, "create"));
    CHECK_FALSE(has(members, "ohrid"));
    auto partial = ohrid.labels(1);
    CHECK(partial == std::set<std::string>{"deepest", "depth"});
    auto scope = ohrid.labels(2);
    CHECK(has(scope, "core"));
    CHECK(has(scope, "continue"));
    CHECK(has(scope, "const"));
    CHECK_FALSE(has(scope, "ohrid"));
    auto module = ohrid.labels(3);
    CHECK(has(module, "buffer"));
    auto type = ohrid.labels(4);
    CHECK(has(type, "create"));
    CHECK_FALSE(has(type, "depth"));
    auto cases = ohrid.labels(5);
    CHECK(cases == std::set<std::string>{"north", "south"});

    auto result = ohrid.client.request("textDocument/completion", ohrid.at(1));
    json::Value deepest;
    for (const auto& item : result.find("items")->items()) {
        if (item.string_field("label") == "deepest") {
            deepest = item;
        }
    }
    REQUIRE(deepest.is_object());
    CHECK(deepest.find("textEdit")->find("range")->find("start")->integer_field("character") == 18);
    CHECK(deepest.integer_field("kind") == 2);
    auto scope_items = ohrid.client.request("textDocument/completion", ohrid.at(2));
    for (const auto& item : scope_items.find("items")->items()) {
        if (item.string_field("label") != "core") {
            continue;
        }
        CHECK(item.integer_field("kind") == 9);
    }
    Session nis("func main() {\n    let belgrade = 1\n    let ni$ = belgrade\n    let pirot = 2\n"
                "    $\n}\n");
    auto locals = nis.labels(1);
    CHECK(has(locals, "belgrade"));
    CHECK(has(locals, "pirot"));
    CHECK(has(locals, "main"));
    CHECK(has(locals, "print"));
    CHECK(has(locals, "Int"));
}
TEST_CASE("completion items resolve documentation and imports list modules", "[lsp][editing]") {
    Session kotor("// The bay's depth.\nfunc depth() -> Int { return 67 }\nfunc main() { de$ }\n");
    auto result = kotor.client.request("textDocument/completion", kotor.at(0));
    json::Value depth;
    for (const auto& item : result.find("items")->items()) {
        if (item.string_field("label") == "depth") {
            depth = item;
        }
    }
    REQUIRE(depth.is_object());
    auto resolved = kotor.client.request("completionItem/resolve", depth);
    CHECK(resolved.find("documentation")->string_field("value") == "The bay's depth.");
    Session imports("import co$\n");
    CHECK(has(imports.labels(0), "core"));
    CHECK_FALSE(has(imports.labels(0), "text"));
}
TEST_CASE("signature help follows the argument being written", "[lsp][editing]") {
    Session sarajevo(R"(// Crosses the river.
func cross(_ river: Int, times count: Int) -> Int { return river * count }
struct Most { let span: Int; let year: Int }
func main() {
    let a = cross($67, times: $
    let b = Most(span: 1, $
}
)");
    auto help = sarajevo.client.request("textDocument/signatureHelp", sarajevo.at(0));
    REQUIRE(help.is_object());
    const auto& signature = help.find("signatures")->items().at(0);
    CHECK(signature.string_field("label") == "func cross(_ river: Int, times count: Int) -> Int");
    CHECK(help.integer_field("activeParameter") == 0);
    const auto& parameters = signature.find("parameters")->items();
    REQUIRE(parameters.size() == 2);
    auto label = std::string(*signature.string_field("label"));
    auto range = parameters[1].find("label")->items();
    CHECK(label.substr(*range[0].integer(), *range[1].integer() - *range[0].integer()) ==
          "times count: Int");
    CHECK(signature.find("documentation")->string_field("value") == "Crosses the river.");
    CHECK(sarajevo.client.request("textDocument/signatureHelp", sarajevo.at(1))
              .integer_field("activeParameter") == 1);
    auto constructor = sarajevo.client.request("textDocument/signatureHelp", sarajevo.at(2));
    CHECK(constructor.find("signatures")->items()[0].string_field("label") ==
          "Most(span: Int, year: Int)");
    CHECK(constructor.integer_field("activeParameter") == 1);
}
TEST_CASE("signature help matches labels past omitted defaults", "[lsp][editing]") {
    Session mostar(R"(enum Grad { case beograd, istanbul }
func most(_ luk: Int, visina: Int = 67, grad: Grad = .beograd) -> Int { return luk }
func main() {
    let a = most(1, grad: .$
    let b = most(1, $
    let c = most(1, visina: 2, $
}
)");
    auto help = mostar.client.request("textDocument/signatureHelp", mostar.at(0));
    REQUIRE(help.is_object());
    CHECK(help.find("signatures")->items().at(0).string_field("label") ==
          "func most(_ luk: Int, visina: Int = 67, grad: Grad = .beograd) -> Int");
    CHECK(help.integer_field("activeParameter") == 2);
    CHECK(has(mostar.labels(0), "istanbul"));
    CHECK(mostar.client.request("textDocument/signatureHelp", mostar.at(1))
              .integer_field("activeParameter") == 1);
    CHECK(mostar.client.request("textDocument/signatureHelp", mostar.at(2))
              .integer_field("activeParameter") == 2);
}
TEST_CASE("synthesized raw value members complete and hover", "[lsp][editing]") {
    Session tuzla(R"(enum Grad: u8 { case beograd = 1, istanbul }
func main() -> Int {
    let a = Grad.$
    let b = Grad.istanbul.$
    return Int(Grad.beograd.raw_$value())
}
)");
    auto statics = tuzla.labels(0);
    CHECK(has(statics, "all_cases"));
    CHECK(has(statics, "from_raw_value"));
    CHECK(has(statics, "istanbul"));
    CHECK(has(tuzla.labels(1), "raw_value"));
    auto hover = tuzla.client.request("textDocument/hover", tuzla.at(2));
    REQUIRE(hover.is_object());
    CHECK(hover.find("contents")->string_field("value")->find("func raw_value() -> u8") !=
          std::string::npos);
}
TEST_CASE("nested types navigate and complete", "[lsp][editing]") {
    Session zenica(R"(struct Grad {
    struct Ulica { var broj: Int }
    enum Kvart { case centar }
    func prva() -> Ul$ica { return Ulica(broj: 1) }
}
func main() -> Int {
    let u = Grad.Ul$ica(broj: 67)
    let k = Grad.$
    return u.broj
}
)");
    auto hover = zenica.client.request("textDocument/hover", zenica.at(0));
    REQUIRE(hover.is_object());
    CHECK(hover.find("contents")->string_field("value")->find("struct Ulica") != std::string::npos);
    auto definition = zenica.client.request("textDocument/definition", zenica.at(1));
    REQUIRE(definition.is_object());
    CHECK(definition.find("range")->find("start")->integer_field("line") == 1);
    auto members = zenica.labels(2);
    CHECK(has(members, "Ulica"));
    CHECK(has(members, "Kvart"));
}
TEST_CASE("aliases hover and navigate", "[lsp][editing]") {
    Session bihac(R"(typealias Broj = Int
typealias Par<T> = (T, T)
func zbir(_ p: Par<Br$oj>) -> Broj { return p.0 + p.1 }
func main() -> Int { let p: P$ar<Int> = (60, 7); return zbir(p) }
)");
    auto hover = bihac.client.request("textDocument/hover", bihac.at(0));
    REQUIRE(hover.is_object());
    CHECK(hover.find("contents")->string_field("value")->find("typealias Broj = Int") !=
          std::string::npos);
    auto definition = bihac.client.request("textDocument/definition", bihac.at(1));
    REQUIRE(definition.is_object());
    CHECK(definition.find("range")->find("start")->integer_field("line") == 1);
}
TEST_CASE("code actions apply fix-it groups from diagnostics", "[lsp][editing]") {
    Client client;
    client.initialize();
    const std::string document = "untitled:fixes";
    client.open(document, "struct Kotor { let x: Int\n deinit {} }\n"
                          "enum Boka { case open(Kotor), shut }\n"
                          "func main() { let n = 67 let m = 7\n"
                          "let bay = Boka.open(Kotor(x: 67))\n"
                          "switch bay { case .open(let k): drop(k)\ncase .shut: print(67) } }\n");
    auto published = client.diagnostics(document);
    REQUIRE(published);
    auto diagnostics = *published->find("diagnostics");
    auto actions = client.request(
        "textDocument/codeAction",
        object({{"textDocument", object({{"uri", document}})},
                {"range", object({{"start", object({{"line", 0}, {"character", 0}})},
                                  {"end", object({{"line", 6}, {"character", 0}})}})},
                {"context", object({{"diagnostics", diagnostics}})}}));
    std::vector<std::string> titles;
    std::vector<bool> preferred;
    for (const auto& action : actions.items()) {
        titles.emplace_back(*action.string_field("title"));
        preferred.push_back(*action.bool_field("isPreferred"));
        CHECK(action.string_field("kind") == "quickfix");
        CHECK(action.find("edit")->find("changes")->find(document));
    }
    CHECK(titles == std::vector<std::string>{"Insert '; ' (E0101)", "Insert 'borrow ' (E0220)",
                                             "Insert 'consume ' (E0220)"});
    CHECK(preferred == std::vector<bool>{true, false, false});
    auto none = client.request(
        "textDocument/codeAction",
        object(
            {{"textDocument", object({{"uri", document}})},
             {"range", object({{"start", object({{"line", 0}, {"character", 0}})},
                               {"end", object({{"line", 0}, {"character", 0}})}})},
             {"context", object({{"diagnostics", diagnostics}, {"only", array({"refactor"})}})}}));
    CHECK(none.size() == 0);
}
TEST_CASE("rename edits every reference or explains why it cannot", "[lsp][editing]") {
    Session mostar(R"(import core
func depth(amount: Int, to $limit: Int) -> Int { return amount + limit }
func main() {
    let neretva = depth(a$mount: 1, to: 2)
    let s$ea = neretva + neretva
    print(sea)
    let b = core.buf$fer<Int>(capacity: 4)
}
)");
    auto rename = [&](size_t marker, std::string name, bool* error = nullptr) {
        auto params = mostar.at(marker);
        params.set("newName", name);
        return mostar.client.request("textDocument/rename", params, error);
    };
    auto count = [](const json::Value& edit) {
        size_t edits = 0;
        const auto* changes = edit.find("changes");
        REQUIRE(changes);
        for (const auto& [uri, list] : changes->members()) {
            edits += list.size();
        }
        return edits;
    };
    auto prepared = mostar.client.request("textDocument/prepareRename", mostar.at(2));
    CHECK(prepared.string_field("placeholder") == "sea");
    CHECK(count(rename(2, "more")) == 2);
    CHECK(count(rename(1, "quantity")) == 3);
    CHECK(count(rename(0, "bound")) == 2);
    bool error = false;
    auto refused = rename(3, "vector", &error);
    CHECK(error);
    CHECK(refused.string_field("message")->find("standard library") != std::string::npos);
    auto invalid = rename(2, "let", &error);
    CHECK(error);
    CHECK(invalid.string_field("message")->find("not a valid Yugo name") != std::string::npos);
    auto nothing =
        mostar.client.request("textDocument/prepareRename",
                              object({{"textDocument", object({{"uri", mostar.uri}})},
                                      {"position", object({{"line", 2}, {"character", 0}})}}),
                              &error);
    CHECK(error);
}
TEST_CASE("inlay hints show inferred binding types and workspace symbols search units",
          "[lsp][editing]") {
    Session edirne("struct Tava { let meat: Int }\nfunc main() {\n    let tava = Tava(meat: 67)\n"
                   "    let annotated: Int = 7\n    for i in 0..<3 { print(i) }\n}\n");
    auto hints = edirne.client.request(
        "textDocument/inlayHint",
        object({{"textDocument", object({{"uri", edirne.uri}})},
                {"range", object({{"start", object({{"line", 0}, {"character", 0}})},
                                  {"end", object({{"line", 9}, {"character", 0}})}})}}));
    std::vector<std::string> labels;
    for (const auto& hint : hints.items()) {
        labels.emplace_back(*hint.string_field("label"));
    }
    CHECK(labels == std::vector<std::string>{": Tava", ": Int"});
    auto symbols = edirne.client.request("workspace/symbol", object({{"query", "tav"}}));
    REQUIRE(symbols.size() == 1);
    CHECK(symbols.items()[0].string_field("name") == "Tava");
    CHECK(symbols.items()[0].integer_field("kind") == 23);
    auto members = edirne.client.request("workspace/symbol", object({{"query", "meat"}}));
    REQUIRE(members.size() == 1);
    CHECK(members.items()[0].string_field("containerName") == "Tava");
}
namespace {
std::string apply_edits(const std::string& text, const json::Value& edits,
                        PositionEncoding encoding = PositionEncoding::Utf16) {
    auto lines = line_starts(text);
    std::vector<std::tuple<uint32_t, uint32_t, std::string>> changes;
    auto offset = [&](const json::Value& position) {
        auto result = offset_at(text, lines,
                                {static_cast<uint32_t>(*position.integer_field("line")),
                                 static_cast<uint32_t>(*position.integer_field("character"))},
                                encoding);
        REQUIRE(result);
        return *result;
    };
    for (const auto& edit : edits.items()) {
        const auto& range = *edit.find("range");
        changes.emplace_back(offset(*range.find("start")), offset(*range.find("end")),
                             std::string(*edit.string_field("newText")));
    }
    std::sort(changes.begin(), changes.end());
    auto result = text;
    for (auto change = changes.rbegin(); change != changes.rend(); ++change) {
        auto [begin, end, replacement] = *change;
        result.replace(begin, end - begin, replacement);
    }
    return result;
}
}
TEST_CASE("formatting reflows Unicode documents with precise range edits", "[lsp][editing]") {
    Client belgrade;
    belgrade.initialize({}, {"utf-16"});
    const std::string uri = "untitled:belgrade";
    const std::string source =
        "func belgrade() {\n    if true { visit(\"🌉\"); visit(\"İzmir\") }\n"
        "  let edirne=67\n}\n";
    belgrade.open(uri, source);
    auto document = object({{"uri", uri}});
    auto options = object({{"tabSize", 4}, {"insertSpaces", true}});
    auto edits = belgrade.request("textDocument/formatting",
                                  object({{"textDocument", document}, {"options", options}}));
    CHECK(apply_edits(source, edits) ==
          "func belgrade() {\n    if true {\n        visit(\"🌉\")\n        visit(\"İzmir\")\n"
          "    }\n    let edirne = 67\n}\n");
    auto range = object({{"start", object({{"line", 1}, {"character", 4}})},
                         {"end", object({{"line", 1}, {"character", 6}})}});
    auto selected = belgrade.request(
        "textDocument/rangeFormatting",
        object({{"textDocument", document}, {"options", options}, {"range", range}}));
    CHECK(apply_edits(source, selected) ==
          "func belgrade() {\n    if true {\n        visit(\"🌉\")\n        visit(\"İzmir\")\n"
          "    }\n  let edirne=67\n}\n");
}
TEST_CASE("formatting edits the lines that change, in the document or a range", "[lsp][editing]") {
    Client client;
    auto initialized = client.initialize();
    const auto& capabilities = *initialized.find("capabilities");
    CHECK(capabilities.bool_field("documentFormattingProvider") == true);
    CHECK(capabilities.bool_field("documentRangeFormattingProvider") == true);
    const std::string uri = "untitled:novi_sad";
    const std::string messy = "func main() {\nlet x=67\n\n\n    print(x)\n  let y = x\n}";
    client.open(uri, messy);
    auto document = object({{"uri", uri}});
    auto options = object({{"tabSize", 4}, {"insertSpaces", true}});
    auto edits = client.request("textDocument/formatting",
                                object({{"textDocument", document}, {"options", options}}));
    CHECK_FALSE(edits.size() == 0);
    CHECK(apply_edits(messy, edits) ==
          "func main() {\n    let x = 67\n\n    print(x)\n    let y = x\n}\n");
    auto range = [](uint32_t first, uint32_t last) {
        return object({{"start", object({{"line", first}, {"character", 0}})},
                       {"end", object({{"line", last}, {"character", 0}})}});
    };
    auto ranged = client.request(
        "textDocument/rangeFormatting",
        object({{"textDocument", document}, {"options", options}, {"range", range(1, 2)}}));
    CHECK(apply_edits(messy, ranged) ==
          "func main() {\n    let x = 67\n\n\n    print(x)\n  let y = x\n}");
    auto two =
        client.request("textDocument/formatting",
                       object({{"textDocument", document}, {"options", object({{"tabSize", 2}})}}));
    CHECK(apply_edits(messy, two) == "func main() {\n  let x = 67\n\n  print(x)\n  let y = x\n}\n");

    client.change(uri, "func main() {\n}\n", 2);
    CHECK(client
              .request("textDocument/formatting",
                       object({{"textDocument", document}, {"options", options}}))
              .size() == 0);
    client.change(uri, "func main() { let x = }\n", 3);
    bool error = false;
    auto refused =
        client.request("textDocument/formatting",
                       object({{"textDocument", document}, {"options", options}}), &error);
    CHECK(error);
    CHECK(refused.integer_field("code") == -32803);
    CHECK(refused.string_field("message")->starts_with("E0101: line 1:"));
}

TEST_CASE("completion offers effects after uses and provide", "[lsp][editing][effects]") {
    Session bitola(R"(import core
import system
effect Saat { func now() -> Int }
struct Sabit: Saat { func now() -> Int { return 67 } }
protocol Ilac { func dose() -> Int }
func olc() -> Int uses $ { return 0 }
func iki() -> Int uses Saat, sys$ { return 0 }
func main() -> Int {
    provide $ = Sabit() { return 0 }
}
)");
    auto after_uses = bitola.labels(0);
    CHECK(has(after_uses, "Saat"));
    CHECK(has(after_uses, "system.Clock"));
    CHECK(has(after_uses, "system.Files"));
    CHECK_FALSE(has(after_uses, "Ilac"));
    CHECK_FALSE(has(after_uses, "Sabit"));
    CHECK_FALSE(has(after_uses, "core.Alloc"));
    auto listed = bitola.labels(1);
    CHECK(has(listed, "system.Entropy"));
    CHECK_FALSE(has(listed, "Saat"));
    auto provided = bitola.labels(2);
    CHECK(has(provided, "Saat"));
    CHECK(has(provided, "core.Alloc"));
    CHECK(has(provided, "core.Console"));
}

TEST_CASE("completion offers tuple loop locals and dereferenced members", "[lsp][ergonomics]") {
    Session nis(R"(struct Grad { var population: Int }
func main() {
    for (sarajevo, (istanbul, _)) in [(60, (7, 0))] { print($) }
    let grad = Grad(population: 67)
    let pogled = borrow grad
    print((*pogled).$)
}
)");
    auto names = nis.labels(0);
    CHECK(has(names, "sarajevo"));
    CHECK(has(names, "istanbul"));
    CHECK(has(nis.labels(1), "population"));
}

TEST_CASE("constructor signatures and enum completion follow field defaults",
          "[lsp][editing][field-defaults]") {
    Session mostar(R"(enum Grad { case sarajevo, istanbul }
struct Most {
    static func broj() -> Int { return 67 }
    let visina: Int = 67
    let grad: Grad = .sarajevo
    let sirina: Int = 7
}
func main() {
    let nis = Most(grad: .$
    let kotor = Most(sirina: $
    let izmir = Most(visina: 60, $
}
)");
    auto pomoc = mostar.client.request("textDocument/signatureHelp", mostar.at(0));
    REQUIRE(pomoc.is_object());
    CHECK(pomoc.find("signatures")->items()[0].string_field("label") ==
          "Most(visina: Int = 67, grad: Grad = .sarajevo, sirina: Int = 7)");
    CHECK(pomoc.integer_field("activeParameter") == 1);
    CHECK(has(mostar.labels(0), "istanbul"));
    CHECK(mostar.client.request("textDocument/signatureHelp", mostar.at(1))
              .integer_field("activeParameter") == 2);
    CHECK(mostar.client.request("textDocument/signatureHelp", mostar.at(2))
              .integer_field("activeParameter") == 1);
}
TEST_CASE("renaming either name of a shorthand capture expands it", "[lsp][editing]") {
    Session sabac(R"(func main() -> Int {
    let gr$ad = 60
    let f = { [g$rad] () -> Int in return gr$ad + 7 }
    let g = { [borrow grad] () -> Int in return grad.pointee }
    return f() + g() - 60
}
)");
    auto renamed = [&](size_t marker, std::string name) {
        auto params = sabac.at(marker);
        params.set("newName", name);
        auto edit = sabac.client.request("textDocument/rename", params);
        const auto* edits = edit.find("changes")->find(sabac.uri);
        REQUIRE(edits);
        return apply_edits(sabac.marked.text, *edits);
    };
    CHECK(renamed(0, "tvrdjava") == R"(func main() -> Int {
    let tvrdjava = 60
    let f = { [grad = tvrdjava] () -> Int in return grad + 7 }
    let g = { [grad = borrow tvrdjava] () -> Int in return grad.pointee }
    return f() + g() - 60
}
)");
    auto kula = R"(func main() -> Int {
    let grad = 60
    let f = { [kula = grad] () -> Int in return kula + 7 }
    let g = { [borrow grad] () -> Int in return grad.pointee }
    return f() + g() - 60
}
)";
    CHECK(renamed(1, "kula") == kula);
    CHECK(renamed(2, "kula") == kula);
    auto tokens = sabac.client.request("textDocument/semanticTokens/full",
                                       sabac.client.text_document(sabac.uri));
    const auto& data = tokens.find("data")->items();
    REQUIRE(data.size() % 5 == 0);
    for (size_t i = 5; i < data.size(); i += 5) {
        CHECK((*data[i].integer() != 0 || *data[i + 1].integer() != 0));
    }
}
TEST_CASE("a name in an inline handler's operation finds its capture", "[lsp][editing]") {
    Session carsija(R"(effect Saat { func monotonic() -> Int }
func main() -> Int {
    let baza = 60
    let tezga = handler Saat [baza] {
        func monotonic() -> Int { return ba$za + 7 }
    }
    provide Saat = tezga {
        return Saat.monotonic()
    }
}
)");
    auto definition = carsija.client.request("textDocument/definition", carsija.at(0));
    REQUIRE(definition.is_object());
    CHECK(definition.find("range")->find("start")->integer_field("line") == 3);
    auto hover = carsija.client.request("textDocument/hover", carsija.at(0));
    CHECK(hover.is_object());
}
TEST_CASE("closure headers show what their context supplies", "[lsp][editing]") {
    Session pazar(
        R"(func ponovi(_ puta: Int = 1, uz f: (borrowing Int) -> Bool) -> Int { return puta }
func main() {
    let a = ponovi(2) { [] x in x > $1 }
    let b = ponovi { [] x in x > 1 }
    let f = { [] (n: Int) in n + 7 }
    _ = a + b + f(1)
}
)");
    auto hints = pazar.client.request(
        "textDocument/inlayHint",
        object({{"textDocument", object({{"uri", pazar.uri}})},
                {"range", object({{"start", object({{"line", 0}, {"character", 0}})},
                                  {"end", object({{"line", 9}, {"character", 0}})}})}}));
    std::vector<std::string> labels;
    for (const auto& hint : hints.items()) {
        labels.emplace_back(*hint.string_field("label"));
    }
    auto count = [&](const std::string& label) {
        return std::count(labels.begin(), labels.end(), label);
    };
    CHECK(count(": borrowing Int") == 2);
    CHECK(count("-> Bool") == 2);
    CHECK(count("-> Int") == 1);
    CHECK(count(": Int") >= 2);
    auto help = pazar.client.request("textDocument/signatureHelp", pazar.at(0));
    REQUIRE(help.is_object());
    CHECK(help.find("signatures")->items().at(0).string_field("label") ==
          "func ponovi(_ puta: Int = 1, uz f: (borrowing Int) -> Bool) -> Int");
    CHECK(help.integer_field("activeParameter") == 1);
}

TEST_CASE("renaming optional shorthand preserves both source and unwrapped bindings",
          "[patterns][lsp][editing]") {
    Session nis(R"(func main() -> Int {
    let gr$ad: Optional<Int> = .some(67)
    guard let g$rad else { return 0 }
    return gr$ad
}
)");
    auto rename = [&](size_t marker, const std::string& name) {
        auto params = nis.at(marker);
        params.set("newName", name);
        auto edit = nis.client.request("textDocument/rename", params);
        auto changes = edit.find("changes");
        REQUIRE(changes);
        auto edits = changes->find(nis.uri);
        REQUIRE(edits);
        return apply_edits(nis.marked.text, *edits);
    };
    CHECK(rename(0, "mostar") == R"(func main() -> Int {
    let mostar: Optional<Int> = .some(67)
    guard let grad = mostar else { return 0 }
    return grad
}
)");
    CHECK(rename(1, "kotor") == R"(func main() -> Int {
    let grad: Optional<Int> = .some(67)
    guard let kotor = grad else { return 0 }
    return kotor
}
)");
    CHECK(rename(1, "kotor") == rename(2, "kotor"));
}

TEST_CASE("enum payload and struct pattern labels rename with their declarations",
          "[patterns][lsp][editing]") {
    Session nis(R"(enum Oblik { case rect(sir$ina: Int, visina: Int) }
func mostar() -> Int {
    let oblik = Oblik.rect(sirina: 30, visina: 37)
    switch oblik { case .rect(visina: let nis, sirina: let kotor): return nis + kotor }
}
)");
    auto params = nis.at(0);
    params.set("newName", "duzina");
    auto edit = nis.client.request("textDocument/rename", params);
    auto changes = edit.find("changes");
    REQUIRE(changes);
    auto edits = changes->find(nis.uri);
    REQUIRE(edits);
    CHECK(edits->size() == 3);
    auto source = apply_edits(nis.marked.text, *edits);
    CHECK(source.find("sirina") == std::string::npos);
}

TEST_CASE("nested module imports complete below their path and rename through 'as'",
          "[lsp][editing][modules]") {
    TempDirectory sarajevo;
    auto root = std::filesystem::canonical(sarajevo.path());
    auto write = [](const std::filesystem::path& path, std::string_view text) {
        std::filesystem::create_directories(path.parent_path());
        std::ofstream(path) << text;
    };
    write(root / "host" / "audio" / "a.yugo", "public func rate() -> Int { return 60 }\n");
    write(root / "host" / "clock" / "c.yugo", "public func tick() -> Int { return 7 }\n");
    auto open = [&](Client& client, std::string_view source) {
        auto marked = lsp_test::marked(source);
        client.initialize(object({}), {"utf-16"});
        client.open("untitled:bitola", marked.text);
        return marked;
    };
    auto at = [](const Marked& marked, size_t marker) {
        auto lines = line_starts(marked.text);
        auto position =
            line_character(marked.text, lines, marked.offsets.at(marker), PositionEncoding::Utf16);
        return object(
            {{"textDocument", object({{"uri", "untitled:bitola"}})},
             {"position", object({{"line", position.line}, {"character", position.character}})}});
    };
    auto labels = [&](Client& client, const json::Value& params) {
        std::set<std::string> names;
        auto result = client.request("textDocument/completion", params);
        for (const auto& item : result.find("items")->items()) {
            names.insert(std::string(*item.string_field("label")));
        }
        return names;
    };
    Client completing(options({root}));
    auto typed = open(completing, "import $\nimport host.$\npublic import host.c$\n");
    auto top = labels(completing, at(typed, 0));
    CHECK(has(top, "host"));
    CHECK(has(top, "core"));
    auto nested = labels(completing, at(typed, 1));
    CHECK(nested == std::set<std::string>{"audio", "clock"});
    CHECK(labels(completing, at(typed, 2)) == std::set<std::string>{"clock"});

    Client renaming(options({root}));
    auto source = open(renaming, "import host.audio\nimport host.clock as sat\n"
                                 "func main() -> Int { return au$dio.rate() + sa$t.tick() }\n");
    auto prepared = renaming.request("textDocument/prepareRename", at(source, 0));
    CHECK(prepared.string_field("placeholder") == "audio");
    auto renamed = [&](size_t marker, std::string name) {
        auto params = at(source, marker);
        params.set("newName", name);
        auto edit = renaming.request("textDocument/rename", params);
        const auto* changes = edit.find("changes");
        REQUIRE(changes);
        REQUIRE(changes->members().size() == 1);
        return apply_edits(source.text, changes->members().begin()->second);
    };
    CHECK(renamed(0, "zvuk") == "import host.audio as zvuk\nimport host.clock as sat\n"
                                "func main() -> Int { return zvuk.rate() + sat.tick() }\n");
    CHECK(renamed(1, "sahat") == "import host.audio\nimport host.clock as sahat\n"
                                 "func main() -> Int { return audio.rate() + sahat.tick() }\n");
}
TEST_CASE("an extent's field path hovers as its view", "[lsp][editing][extents]") {
    Session prizren(R"(import core
noncopyable scoped struct Pair {
    let a: ReadSpan<Int>
    let b: WriteSpan<Int>
}
func struga(_ p: borrowing Pair) {
    extent n of (p.a, inout p.b) {
        for i in n.indices() { p.b$[i] = p.a[i] }
        let e = p.b.$
    }
}
func main() -> Int { return 0 }
)");
    auto hover = prizren.client.request("textDocument/hover", prizren.at(0));
    REQUIRE(hover.is_object());
    auto text = *hover.find("contents")->string_field("value");
    INFO(text);
    CHECK(text.find("p.b") != std::string::npos);
    CHECK(text.find("WriteSpan<Int, n>") != std::string::npos);
    auto definition = prizren.client.request("textDocument/definition", prizren.at(0));
    REQUIRE(definition.is_object());
    CHECK(definition.find("range")->find("start")->integer_field("line") == 6);
    CHECK(has(prizren.labels(1), "count"));
}

TEST_CASE("extent blocks hover and complete", "[lsp][editing][extents]") {
    Session ohrid(R"(import core
func struga(_ a: ReadSpan<Int>, _ b: WriteSpan<Int>) {
    extent n of (a, inout b) {
        for i in n.indices() { b[i$] = a[i] }
        let first = n.$
        let e = a.$
    }
}
func main() -> Int { return 0 }
)");
    auto hover = ohrid.client.request("textDocument/hover", ohrid.at(0));
    REQUIRE(hover.is_object());
    INFO(*hover.find("contents")->string_field("value"));
    CHECK(hover.find("contents")->string_field("value")->find("Index<n>") != std::string::npos);
    auto extent = ohrid.labels(1);
    CHECK(has(extent, "indices"));
    CHECK(has(extent, "index"));
    CHECK(has(extent, "count"));
    CHECK(has(extent, "view"));
    CHECK(has(extent, "mutable_view"));
    CHECK(has(ohrid.labels(2), "extent"));
}
