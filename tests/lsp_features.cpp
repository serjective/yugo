#include "lsp_support.h"
#include "yugo/support.h"
#include "yugo/token.h"
#include <set>

using namespace yugo;
using namespace lsp_test;

namespace {
const char* mostar_source = R"(import core
// The old bridge 🌉 over the river.
struct M$ost {
    let sp$an: Int
    func he$ight(_ water: Int) -> Int { return self.sp$an - water }
}
enum Rijeka { case neretva, bosna }
func main() {
    let label = "🌉"; let mo$st = Most(sp$an: 67)
    let h = mo$st.hei$ght($7)
    let b = core.buf$fer<Int>(capacity: 4)
    let belgrade = $b'\x43'; let ankara = b'\b'; let sofia = b'\f'
    print(h)
}
)";
struct Opened {
    Client client;
    std::string uri;
    Marked marked;
    std::string encoding;
    json::Value position(size_t marker) const {
        auto lines = line_starts(marked.text);
        auto kind = encoding == "utf-8"    ? PositionEncoding::Utf8
                    : encoding == "utf-16" ? PositionEncoding::Utf16
                                           : PositionEncoding::Utf32;
        auto at = line_character(marked.text, lines, marked.offsets.at(marker), kind);
        return object({{"line", at.line}, {"character", at.character}});
    }
    json::Value at(size_t marker) const {
        return object({{"textDocument", object({{"uri", uri}})}, {"position", position(marker)}});
    }
};
std::unique_ptr<Opened> open(const std::string& encoding = "utf-16") {
    auto opened =
        std::unique_ptr<Opened>(new Opened{Client{}, "", marked(mostar_source), encoding});
    TempDirectory directory;
    opened->uri = uri(directory.path() / "mostar.yugo");
    opened->client.initialize(json::Value::object(), {encoding});
    opened->client.open(opened->uri, opened->marked.text);
    auto published = opened->client.diagnostics(opened->uri);
    REQUIRE(published);
    INFO(published->dump());
    REQUIRE(error_codes(*published).empty());
    return opened;
}
std::string range_text(const std::string& text, const json::Value& range,
                       PositionEncoding encoding) {
    auto lines = line_starts(text);
    auto begin =
        offset_at(text, lines,
                  {static_cast<uint32_t>(*range.find("start")->integer_field("line")),
                   static_cast<uint32_t>(*range.find("start")->integer_field("character"))},
                  encoding);
    auto end = offset_at(text, lines,
                         {static_cast<uint32_t>(*range.find("end")->integer_field("line")),
                          static_cast<uint32_t>(*range.find("end")->integer_field("character"))},
                         encoding);
    REQUIRE(begin);
    REQUIRE(end);
    return text.substr(*begin, *end - *begin);
}
}

TEST_CASE("document symbols form the declaration hierarchy", "[lsp][features]") {
    auto mostar = open();
    auto symbols = mostar->client.request("textDocument/documentSymbol",
                                          mostar->client.text_document(mostar->uri));
    std::vector<std::string> names;
    for (const auto& symbol : symbols.items()) {
        names.emplace_back(*symbol.string_field("name"));
    }
    CHECK(names == std::vector<std::string>{"core", "Most", "Rijeka", "main"});
    const auto& most = symbols.items()[1];
    CHECK(most.integer_field("kind") == 23);
    CHECK(range_text(mostar->marked.text, *most.find("selectionRange"), PositionEncoding::Utf16) ==
          "Most");
    const auto& children = most.find("children")->items();
    REQUIRE(children.size() == 2);
    CHECK(children[0].string_field("name") == "span");
    CHECK(children[0].integer_field("kind") == 8);
    CHECK(children[1].string_field("name") == "height");
    CHECK(children[1].integer_field("kind") == 6);
    CHECK(children[1].string_field("detail") == "func height(_ water: Int) -> Int");
    CHECK(symbols.items()[2].find("children")->size() == 2);
}
TEST_CASE("semantic tokens classify names and literals in every encoding", "[lsp][features]") {
    for (auto encoding : {"utf-8", "utf-16", "utf-32"}) {
        INFO(encoding);
        auto mostar = open(encoding);
        auto kind = std::string(encoding) == "utf-8"    ? PositionEncoding::Utf8
                    : std::string(encoding) == "utf-16" ? PositionEncoding::Utf16
                                                        : PositionEncoding::Utf32;
        auto result = mostar->client.request("textDocument/semanticTokens/full",
                                             mostar->client.text_document(mostar->uri));
        const auto& data = result.find("data")->items();
        REQUIRE(data.size() % 5 == 0);
        const auto& text = mostar->marked.text;
        auto lines = line_starts(text);
        std::map<std::string, std::pair<int64_t, int64_t>> first;
        std::vector<std::string> strings;
        uint32_t line = 0, character = 0;
        for (size_t i = 0; i < data.size(); i += 5) {
            auto delta_line = *data[i].integer();
            line += static_cast<uint32_t>(delta_line);
            character = delta_line ? static_cast<uint32_t>(*data[i + 1].integer())
                                   : character + static_cast<uint32_t>(*data[i + 1].integer());
            auto begin = *offset_at(text, lines, {line, character}, kind);
            auto end =
                *offset_at(text, lines,
                           {line, character + static_cast<uint32_t>(*data[i + 2].integer())}, kind);
            auto word = text.substr(begin, end - begin);
            first.emplace(word, std::pair{*data[i + 3].integer(), *data[i + 4].integer()});
            if (*data[i + 3].integer() == 14) {
                strings.push_back(word);
            }
        }
        constexpr int declaration = 1, readonly = 2, library = 16;
        CHECK(first.at("Most") == std::pair<int64_t, int64_t>{2, declaration});
        CHECK(first.at("span").first == 8);
        CHECK((first.at("span").second & readonly));
        CHECK(first.at("height") == std::pair<int64_t, int64_t>{11, declaration});
        CHECK(first.at("most").first == 7);
        CHECK(first.at("core").first == 0);
        CHECK(first.at("buffer").first == 10);
        CHECK((first.at("buffer").second & library));
        CHECK(first.at("func").first == 12);
        CHECK(first.at("67").first == 15);
        CHECK(first.at("// The old bridge 🌉 over the river.").first == 13);
        CHECK(first.at("-").first == 16);
        CHECK(std::find(strings.begin(), strings.end(), "\"🌉\"") != strings.end());
        CHECK(std::find(strings.begin(), strings.end(), "b'\\x43'") != strings.end());
        CHECK(std::find(strings.begin(), strings.end(), "b'\\b'") != strings.end());
        CHECK(std::find(strings.begin(), strings.end(), "b'\\f'") != strings.end());
    }
}
TEST_CASE("semantic tokens tell the matrix product from attributes", "[lsp][features]") {
    Client client;
    client.initialize(json::Value::object(), {"utf-8"});
    TempDirectory directory;
    auto document = uri(directory.path() / "kotor.yugo");
    const std::string text = "import simd\n@must_use\nfunc kotor(_ a: simd.Vector<f32, 2>) -> f32 "
                             "{\n    return a @ a\n}\nfunc main() {}\n";
    client.open(document, text);
    auto published = client.diagnostics(document);
    REQUIRE(published);
    REQUIRE(error_codes(*published).empty());
    auto result =
        client.request("textDocument/semanticTokens/full", client.text_document(document));
    const auto& data = result.find("data")->items();
    std::map<uint32_t, int64_t> types;
    auto lines = line_starts(text);
    uint32_t line = 0, character = 0;
    for (size_t i = 0; i < data.size(); i += 5) {
        auto delta = static_cast<uint32_t>(*data[i].integer());
        line += delta;
        character = delta ? static_cast<uint32_t>(*data[i + 1].integer())
                          : character + static_cast<uint32_t>(*data[i + 1].integer());
        types[*offset_at(text, lines, {line, character}, PositionEncoding::Utf8)] =
            *data[i + 3].integer();
    }
    constexpr int64_t function = 10, decorator = 17;
    auto attribute = static_cast<uint32_t>(text.find("@must_use"));
    auto product = static_cast<uint32_t>(text.find("a @ a") + 2);
    CHECK(types.at(attribute) == decorator);
    CHECK(types.at(attribute + 1) == decorator);
    CHECK(types.at(product) == function);
    CHECK(types.at(product + 2) != decorator);
}
TEST_CASE("semantic tokens classify proof backend labels as parameters", "[lsp][features]") {
    Client client;
    client.initialize(json::Value::object(), {"utf-8"});
    TempDirectory directory;
    auto document = uri(directory.path() / "belgrade.yugo");
    const std::string text = R"(@proof(lean: "Belgrade.lean", hol4: "BelgradeScript.sml")
proof func belgrade(_ ankara: MathInt)
    ensures ankara + 1 > ankara

func main() { let lean = 67; print(lean) }
)";
    client.open(document, text);
    auto published = client.diagnostics(document);
    REQUIRE(published);
    REQUIRE(error_codes(*published).empty());
    auto result =
        client.request("textDocument/semanticTokens/full", client.text_document(document));
    const auto& data = result.find("data")->items();
    REQUIRE(data.size() % 5 == 0);
    auto lines = line_starts(text);
    std::map<size_t, std::pair<int64_t, int64_t>> tokens;
    uint32_t line = 0, character = 0;
    for (size_t i = 0; i < data.size(); i += 5) {
        auto delta = static_cast<uint32_t>(*data[i].integer());
        line += delta;
        character = delta ? static_cast<uint32_t>(*data[i + 1].integer())
                          : character + static_cast<uint32_t>(*data[i + 1].integer());
        auto start = *offset_at(text, lines, {line, character}, PositionEncoding::Utf8);
        tokens.emplace(start, std::pair{*data[i + 3].integer(), *data[i + 4].integer()});
    }
    constexpr int64_t parameter = 6, variable = 7, default_library = 16;
    for (auto backend : {"lean:", "hol4:"}) {
        auto start = text.find(backend);
        INFO(backend);
        REQUIRE(tokens.contains(start));
        const auto& [type, modifiers] = tokens.at(start);
        CHECK(type == parameter);
        CHECK((modifiers & default_library) != 0);
    }
    CHECK(tokens.at(text.find("lean =")).first == variable);
}
TEST_CASE("semantic tokens classify every resolved identifier of the examples", "[lsp][features]") {
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    Client client(options({root / "examples/lib"}));
    client.initialize(json::Value::object(), {"utf-8"});
    size_t checked = 0;
    for (const auto& entry : std::filesystem::directory_iterator(root / "examples")) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        INFO(entry.path().string());
        std::string error;
        auto text = read_file(entry.path(), error);
        REQUIRE(text);
        auto document = uri(entry.path());
        client.open(document, *text);
        auto published = client.diagnostics(document);
        REQUIRE(published);
        if (!codes(*published).empty()) {
            client.close(document);
            continue;
        }
        auto result =
            client.request("textDocument/semanticTokens/full", client.text_document(document));
        const auto& data = result.find("data")->items();
        std::set<uint32_t> starts;
        auto lines = line_starts(*text);
        uint32_t line = 0, character = 0;
        for (size_t i = 0; i < data.size(); i += 5) {
            auto delta = static_cast<uint32_t>(*data[i].integer());
            line += delta;
            character = delta ? static_cast<uint32_t>(*data[i + 1].integer())
                              : character + static_cast<uint32_t>(*data[i + 1].integer());
            starts.insert(*offset_at(*text, lines, {line, character}, PositionEncoding::Utf8));
        }
        Sources sources;
        Atoms atoms;
        Diagnostics ignored(100);
        auto file = sources.add("example.yugo", *text);
        size_t identifiers = 0, classified = 0;
        std::string missed;
        for (const auto& token : lex(file, sources, atoms, ignored)) {
            if (token.kind == TokenKind::Identifier) {
                ++identifiers;
                if (starts.contains(token.span.begin)) {
                    ++classified;
                } else if (missed.size() < 600) {
                    auto position = sources.position(token.span);
                    missed += std::string(sources.text(token.span)) + "@" +
                              std::to_string(position.line) + ":" +
                              std::to_string(position.column) + " ";
                }
            }
        }
        INFO(identifiers << " identifiers, " << classified << " classified; missed " << missed);
        // Members inside specification clauses (`values.count` in `requires`) have no
        // semantic information and stay unclassified.
        CHECK(classified * 100 >= identifiers * 95);
        client.close(document);
        ++checked;
    }
    CHECK(checked > 15);
}
TEST_CASE("hover shows declarations, documentation and expression types", "[lsp][features]") {
    auto mostar = open();
    auto value = [&](size_t marker) {
        auto result = mostar->client.request("textDocument/hover", mostar->at(marker));
        REQUIRE(result.is_object());
        return std::string(*result.find("contents")->string_field("value"));
    };
    CHECK(value(4).find("let most: Most") != std::string::npos);
    CHECK(value(7).find("func height(_ water: Int) -> Int") != std::string::npos);
    auto most = value(0);
    CHECK(most.find("struct Most") != std::string::npos);
    CHECK(most.find("The old bridge 🌉 over the river.") != std::string::npos);
    CHECK(value(8) == "```yugo\nInt\n```");
    CHECK(value(10) == "```yugo\nu8\n```");
    auto buffer = value(9);
    CHECK(buffer.find("func buffer") != std::string::npos);
    CHECK(buffer.find("*module* `core`") != std::string::npos);
    auto label = mostar->client.request("textDocument/hover", mostar->at(3));
    CHECK(label.find("contents")->string_field("value")->find("let span: Int") !=
          std::string::npos);
}
TEST_CASE("definitions, type definitions and references navigate across files", "[lsp][features]") {
    auto mostar = open();
    auto height = mostar->client.request("textDocument/definition", mostar->at(7));
    CHECK(height.string_field("uri") == mostar->uri);
    CHECK(range_text(mostar->marked.text, *height.find("range"), PositionEncoding::Utf16) ==
          "height");
    auto buffer = mostar->client.request("textDocument/definition", mostar->at(9));
    CHECK(buffer.string_field("uri")->find("/stdlib/core/") != std::string::npos);
    auto type = mostar->client.request("textDocument/typeDefinition", mostar->at(4));
    CHECK(range_text(mostar->marked.text, *type.find("range"), PositionEncoding::Utf16) == "Most");
    auto declaration = mostar->client.request("textDocument/declaration", mostar->at(2));
    CHECK(range_text(mostar->marked.text, *declaration.find("range"), PositionEncoding::Utf16) ==
          "height");

    auto with = [&](bool include) {
        auto params = mostar->at(1);
        params.set("context", object({{"includeDeclaration", include}}));
        return mostar->client.request("textDocument/references", params);
    };
    CHECK(with(true).size() == 3);
    CHECK(with(false).size() == 2);
    auto highlights = mostar->client.request("textDocument/documentHighlight", mostar->at(4));
    REQUIRE(highlights.size() == 2);
    CHECK(highlights.items()[0].integer_field("kind") == 3);
    CHECK(highlights.items()[1].integer_field("kind") == 2);
    auto nothing = mostar->client.request(
        "textDocument/definition", object({{"textDocument", object({{"uri", mostar->uri}})},
                                           {"position", object({{"line", 0}, {"character", 0}})}}));
    CHECK(nothing.is_null());
}
TEST_CASE("folding and selection ranges follow the syntax", "[lsp][features]") {
    auto mostar = open();
    auto folds = mostar->client.request("textDocument/foldingRange",
                                        mostar->client.text_document(mostar->uri));
    std::vector<std::pair<int64_t, int64_t>> ranges;
    for (const auto& fold : folds.items()) {
        ranges.emplace_back(*fold.integer_field("startLine"), *fold.integer_field("endLine"));
    }
    CHECK(std::find(ranges.begin(), ranges.end(), std::pair<int64_t, int64_t>{2, 4}) !=
          ranges.end());
    CHECK(std::find(ranges.begin(), ranges.end(), std::pair<int64_t, int64_t>{7, 12}) !=
          ranges.end());
    auto selection = mostar->client.request(
        "textDocument/selectionRange", object({{"textDocument", object({{"uri", mostar->uri}})},
                                               {"positions", array({mostar->position(7)})}}));
    REQUIRE(selection.size() == 1);
    std::vector<std::string> chain;
    for (const auto* range = &selection.items()[0]; range; range = range->find("parent")) {
        chain.push_back(
            range_text(mostar->marked.text, *range->find("range"), PositionEncoding::Utf16));
    }
    REQUIRE(chain.size() >= 4);
    CHECK(chain.front() == "height");
    for (size_t i = 1; i < chain.size(); ++i) {
        CHECK(chain[i].size() > chain[i - 1].size());
        CHECK(chain[i].find(chain[i - 1]) != std::string::npos);
    }
}
TEST_CASE("feature requests answer inside recovered syntax", "[lsp][features]") {
    Client client;
    client.initialize();
    const std::string document = "untitled:broken";
    auto source = marked("struct Kasa { let para: Int }\nfunc main() {\n"
                         "    let ka$sa = Kasa(para: 67)\n    let x = ka$sa.\n    print(x\n");
    client.open(document, source.text);
    auto published = client.diagnostics(document);
    REQUIRE(published);
    CHECK_FALSE(codes(*published).empty());
    auto at = [&](size_t marker) {
        auto lines = line_starts(source.text);
        auto position =
            line_character(source.text, lines, source.offsets[marker], PositionEncoding::Utf16);
        return object(
            {{"textDocument", object({{"uri", document}})},
             {"position", object({{"line", position.line}, {"character", position.character}})}});
    };
    auto hover = client.request("textDocument/hover", at(1));
    CHECK(hover.find("contents")->string_field("value")->find("let kasa: Kasa") !=
          std::string::npos);
    CHECK(client.request("textDocument/references", at(0)).size() == 2);
    for (auto method : {"textDocument/documentSymbol", "textDocument/semanticTokens/full",
                        "textDocument/foldingRange"}) {
        bool error = true;
        client.request(method, client.text_document(document), &error);
        CHECK_FALSE(error);
    }
}

TEST_CASE("code lenses offer to run each test", "[lsp][features]") {
    Client client;
    auto capabilities = client.initialize();
    REQUIRE(capabilities.find("capabilities"));
    const auto* lens_provider = capabilities.find("capabilities")->find("codeLensProvider");
    REQUIRE(lens_provider);
    CHECK_FALSE(lens_provider->find("resolveProvider")->boolean());
    TempDirectory directory;
    auto document = uri(directory.path() / "nis.yugo");
    client.open(document, "@test func sabira() { assert(60 + 7 == 67) }\n"
                          "@test(skip: \"spor\") func sporo() {}\n"
                          "func pomoc() {}\n"
                          "struct Kutija { @test func m() {} }\n"
                          "@test func pokvarena() { let x: Int = true }\n");
    client.diagnostics(document);
    auto lenses = client.request("textDocument/codeLens",
                                 object({{"textDocument", object({{"uri", document}})}}));
    REQUIRE(lenses.is_array());
    REQUIRE(lenses.items().size() == 3);
    const auto& first = lenses.items()[0];
    CHECK(first.find("range")->find("start")->integer_field("line") == 0);
    const auto* command = first.find("command");
    CHECK(command->string_field("title") == "Run test");
    CHECK(command->string_field("command") == "yugo.runTest");
    const auto& argument = command->find("arguments")->items().at(0);
    CHECK(argument.string_field("name") == "Main.sabira");
    CHECK(argument.string_field("moduleName") == "Main");
    CHECK(argument.string_field("unit") == "program");
    CHECK_FALSE(argument.find("includeSkipped")->boolean());
    REQUIRE(argument.find("files")->items().size() == 1);
    const auto& skipped = lenses.items()[1].find("command");
    CHECK(skipped->string_field("title") == "Run skipped test");
    CHECK(skipped->find("arguments")->items().at(0).find("includeSkipped")->boolean());
    CHECK(
        lenses.items()[2].find("command")->find("arguments")->items().at(0).string_field("name") ==
        "Main.pokvarena");
    client.notify("workspace/didChangeConfiguration",
                  object({{"settings", object({{"yugo", object({{"codeLens", false}})}})}}));
    auto none = client.request("textDocument/codeLens",
                               object({{"textDocument", object({{"uri", document}})}}));
    CHECK(none.items().empty());
}

TEST_CASE("hover and highlight follow effect handlers", "[lsp][features][effects]") {
    auto source = marked(R"(effect Clock { func monotonic() -> Int }
struct Fixed: Clock { func monotonic() -> Int { return 67 } }
func now() -> Int uses C$lock { return C$lock.monotonic() }
func main() -> Int {
    provide Cl$ock = Fixed() {
        let a = C$lock.monotonic()
        return a + n$ow() - 67
    }
}
)");
    Client client;
    client.initialize(json::Value::object(), {"utf-16"});
    std::string uri = "untitled:prespa";
    client.open(uri, source.text);
    auto at = [&](size_t marker) {
        auto lines = line_starts(source.text);
        auto position =
            line_character(source.text, lines, source.offsets.at(marker), PositionEncoding::Utf16);
        return object(
            {{"textDocument", object({{"uri", uri}})},
             {"position", object({{"line", position.line}, {"character", position.character}})}});
    };
    auto hover = [&](size_t marker) {
        auto result = client.request("textDocument/hover", at(marker));
        REQUIRE(result.is_object());
        return std::string(*result.find("contents")->string_field("value"));
    };
    CHECK(hover(1).find("handled by the caller's handler (`uses Clock`, line 3)") !=
          std::string::npos);
    CHECK(hover(3).find("handled by `provide Clock = Fixed()` (line 5)") != std::string::npos);
    auto highlights = client.request("textDocument/documentHighlight", at(2));
    REQUIRE(highlights.size() == 3);
    CHECK(highlights.items()[0].integer_field("kind") == 3);
    std::vector<std::string> texts;
    for (const auto& item : highlights.items()) {
        texts.push_back(range_text(source.text, *item.find("range"), PositionEncoding::Utf16));
    }
    CHECK(texts == std::vector<std::string>{"Clock", "Clock", "now"});
    CHECK(client.request("textDocument/documentHighlight", at(3)).size() == 3);
}

TEST_CASE("extension members in other files of a module navigate and complete",
          "[lsp][features][extensions]") {
    TempDirectory directory;
    auto module = directory.path() / "lib" / "Kotor";
    std::filesystem::create_directories(module);
    auto kutija = marked("public struct Kutija { public let v: Int }\npublic func mjera(_ k: "
                         "Kutija) -> Int { return k.$dubina() }\n");
    auto dodaci =
        marked("extension Kutija {\n    public func $dubina() -> Int { return self.v + 7 }\n}\n");
    std::string error;
    REQUIRE(write_file(module / "kutija.yugo", kutija.text, error));
    REQUIRE(write_file(module / "dodaci.yugo", dodaci.text, error));
    auto kutija_uri = uri(module / "kutija.yugo"), dodaci_uri = uri(module / "dodaci.yugo");
    Client kotor;
    kotor.initialize(object({{"modulePaths", array({"lib"})}}), {"utf-16"},
                     directory.path().string());
    kotor.open(kutija_uri, kutija.text);
    kotor.open(dodaci_uri, dodaci.text);
    for (const auto& document : {kutija_uri, dodaci_uri}) {
        auto published = kotor.diagnostics(document);
        REQUIRE(published);
        INFO(published->dump());
        CHECK(error_codes(*published).empty());
    }
    auto at = [](const std::string& document, const Marked& text, size_t marker) {
        auto lines = line_starts(text.text);
        auto position =
            line_character(text.text, lines, text.offsets.at(marker), PositionEncoding::Utf16);
        return object(
            {{"textDocument", object({{"uri", document}})},
             {"position", object({{"line", position.line}, {"character", position.character}})}});
    };
    auto definition = kotor.request("textDocument/definition", at(kutija_uri, kutija, 0));
    CHECK(definition.string_field("uri") == dodaci_uri);
    CHECK(range_text(dodaci.text, *definition.find("range"), PositionEncoding::Utf16) == "dubina");

    auto references = at(dodaci_uri, dodaci, 0);
    references.set("context", object({{"includeDeclaration", true}}));
    auto found = kotor.request("textDocument/references", references);
    std::set<std::string> documents;
    for (const auto& location : found.items()) {
        documents.insert(std::string(*location.string_field("uri")));
    }
    CHECK(found.size() == 2);
    CHECK(documents == std::set<std::string>{kutija_uri, dodaci_uri});

    auto completion = kotor.request("textDocument/completion", at(kutija_uri, kutija, 0));
    std::set<std::string> labels;
    for (const auto& item : completion.find("items")->items()) {
        labels.insert(std::string(*item.string_field("label")));
    }
    CHECK(labels.contains("dubina"));
    CHECK(labels.contains("v"));

    auto symbols = kotor.request("textDocument/documentSymbol", kotor.text_document(dodaci_uri));
    REQUIRE(symbols.size() == 1);
    CHECK(symbols.items()[0].string_field("name") == "extension Kutija");
    const auto* children = symbols.items()[0].find("children");
    REQUIRE(children);
    REQUIRE(children->size() == 1);
    CHECK(children->items()[0].string_field("name") == "dubina");
}
