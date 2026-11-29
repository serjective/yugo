#include "lsp_support.h"
#include "yugo/support.h"
#include <fstream>

using namespace yugo;
using namespace lsp_test;

namespace {
json::Value error_of(const json::Value& message) {
    const auto* error = message.find("error");
    REQUIRE(error);
    return *error;
}
std::string text_of(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error);
    REQUIRE(text);
    return *text;
}
}

TEST_CASE("the language server negotiates position encodings", "[lsp][protocol]") {
    const std::vector<std::pair<std::vector<std::string>, std::string>> cases = {
        {{"utf-16"}, "utf-16"},
        {{"utf-16", "utf-8"}, "utf-8"},
        {{"utf-32", "utf-16"}, "utf-32"},
        {{"utf-8", "utf-32", "utf-16"}, "utf-8"},
        {{}, "utf-16"},
    };
    for (const auto& [offered, expected] : cases) {
        INFO(expected);
        Client client;
        auto result = client.initialize(json::Value::object(), offered);
        const auto* capabilities = result.find("capabilities");
        REQUIRE(capabilities);
        CHECK(capabilities->string_field("positionEncoding") == expected);
        CHECK(capabilities->find("textDocumentSync")->bool_field("openClose") == true);
        CHECK(result.find("serverInfo")->string_field("name") == "yugo-lsp");
    }
}
TEST_CASE("the language server follows the initialize and shutdown lifecycle", "[lsp][protocol]") {
    Client belgrade;
    bool error = false;
    auto early =
        belgrade.request("yugo/unitInfo", belgrade.text_document("file:///x.yugo"), &error);
    CHECK(error);
    CHECK(early.integer_field("code") == -32002);
    CHECK(early.string_field("message")->starts_with("L0002"));
    belgrade.open("file:///x.yugo", "func main() {}");
    CHECK(belgrade.all().empty());
    belgrade.initialize();
    auto again = belgrade.request("initialize", json::Value::object(), &error);
    CHECK(error);
    CHECK(again.integer_field("code") == -32600);
    auto unknown = belgrade.request("textDocument/sarajevo", json::Value::object(), &error);
    CHECK(error);
    CHECK(unknown.integer_field("code") == -32601);
    CHECK(unknown.string_field("message")->starts_with("L0003"));
    belgrade.notify("yugo/unknownNotification", json::Value::object());
    CHECK(belgrade.all().empty());
    auto down = belgrade.request("shutdown", nullptr, &error);
    CHECK_FALSE(error);
    CHECK(down.is_null());
    auto late = belgrade.request("yugo/unitInfo", belgrade.text_document("file:///x.yugo"), &error);
    CHECK(error);
    CHECK(late.integer_field("code") == -32600);
    CHECK(late.string_field("message")->starts_with("L0002"));
    CHECK_FALSE(belgrade.send(object({{"jsonrpc", "2.0"}, {"method", "exit"}})));
    CHECK(belgrade.server().exit_code() == 0);
    CHECK_FALSE(belgrade.raw(rpc::frame("{}")));

    Client nis;
    nis.initialize();
    CHECK_FALSE(nis.send(object({{"jsonrpc", "2.0"}, {"method", "exit"}})));
    CHECK(nis.server().exit_code() == 1);
    Client kragujevac;
    CHECK(kragujevac.server().exit_code() == 1);
}
TEST_CASE("malformed messages get protocol errors without stopping the server", "[lsp][protocol]") {
    Client zemun;
    zemun.initialize();
    CHECK(zemun.raw(rpc::frame("{\"jsonrpc\":")));
    auto messages = zemun.all();
    REQUIRE(messages.size() == 1);
    CHECK(error_of(messages[0]).integer_field("code") == -32700);
    CHECK(messages[0].find("id")->is_null());
    CHECK(error_of(messages[0]).string_field("message")->starts_with("L0001"));
    CHECK(zemun.raw(rpc::frame("[67]")));
    messages = zemun.all();
    REQUIRE(messages.size() == 1);
    CHECK(error_of(messages[0]).integer_field("code") == -32600);
    CHECK(zemun.raw(rpc::frame(R"({"jsonrpc":"2.0","id":6.7,"method":"shutdown"})")));
    messages = zemun.all();
    REQUIRE(messages.size() == 1);
    CHECK(error_of(messages[0]).integer_field("code") == -32600);
    CHECK(zemun.raw(rpc::frame(R"({"jsonrpc":"2.0","id":67,"result":null})")));
    zemun.notify("textDocument/didOpen", object({{"textDocument", object({{"uri", 67}})}}));
    zemun.notify("textDocument/didChange", json::Value::object());
    CHECK(zemun.all().empty());
    auto answered = zemun.send(
        object({{"jsonrpc", "2.0"}, {"id", "pancevo-67"}, {"method", "textDocument/unknown"}}));
    CHECK(answered);
    messages = zemun.all();
    REQUIRE(messages.size() == 1);
    CHECK(messages[0].string_field("id") == "pancevo-67");
    CHECK_FALSE(zemun.raw("Content-Length: nope\r\n\r\n{}"));
    CHECK(zemun.server().exit_code() == 1);
    CHECK(zemun.malformed() == 0);

    Client large;
    large.initialize();
    CHECK_FALSE(large.raw("Content-Length: 40000000\r\n\r\n"));
    auto rejected = large.all();
    REQUIRE(rejected.size() == 1);
    CHECK(error_of(rejected[0]).string_field("message")->find("exceeds") != std::string::npos);
}
TEST_CASE("diagnostics are published for each document version", "[lsp][protocol]") {
    TempDirectory directory;
    auto path = directory.path() / "mostar.yugo";
    auto document = uri(path);
    Client mostar;
    mostar.initialize(object({{"docsBase", "https://yugo.example/reference/"}}));
    mostar.open(document, "func main() {\n    let bridge = 67\n    bridge = 68\n}\n");
    auto published = mostar.diagnostics(document);
    REQUIRE(published);
    CHECK(published->integer_field("version") == 1);
    REQUIRE(codes(*published) == std::vector<std::string>{"E0206"});
    const auto& assignment = published->find("diagnostics")->items()[0];
    CHECK(start_of(assignment) == LineCharacter{2, 4});
    CHECK(assignment.integer_field("severity") == 1);
    CHECK(assignment.string_field("source") == "yugo");
    CHECK(assignment.find("codeDescription")->string_field("href") ==
          "https://yugo.example/reference/#e0206");
    const auto* related = assignment.find("relatedInformation");
    REQUIRE(related);
    REQUIRE(related->size() == 1);
    CHECK(related->items()[0].find("location")->string_field("uri") == document);
    CHECK(start_of(*related->items()[0].find("location")) == LineCharacter{1, 4});

    mostar.change(document, "func main() { let n = 67 let m = 7 }", 2);
    published = mostar.diagnostics(document);
    REQUIRE(published);
    CHECK(published->integer_field("version") == 2);
    REQUIRE(codes(*published) == std::vector<std::string>{"E0101"});
    const auto* data = published->find("diagnostics")->items()[0].find("data");
    REQUIRE(data);
    const auto& fix = data->find("fixes")->items().at(0);
    CHECK(fix.bool_field("machineApplicable") == true);
    CHECK(fix.integer_field("group") == 0);
    const auto& edit = fix.find("edits")->items().at(0);
    CHECK(edit.string_field("uri") == document);
    CHECK_FALSE(edit.string_field("newText")->empty());

    mostar.change(document, "func main() { print(67) }", 3);
    published = mostar.diagnostics(document);
    REQUIRE(published);
    CHECK(published->integer_field("version") == 3);
    CHECK(codes(*published).empty());
    mostar.close(document);
    published = mostar.diagnostics(document);
    REQUIRE(published);
    CHECK(codes(*published).empty());
    CHECK(mostar.malformed() == 0);
}
TEST_CASE("diagnostic ranges use the negotiated position encoding", "[lsp][protocol]") {
    const std::string text = "func main() { let s = \"🇹🇷é\"; let n = 67; n = 68 }";
    auto offset = static_cast<uint32_t>(text.rfind("n = 68"));
    auto lines = line_starts(text);
    for (auto encoding :
         {PositionEncoding::Utf8, PositionEncoding::Utf16, PositionEncoding::Utf32}) {
        std::string name(encoding == PositionEncoding::Utf8    ? "utf-8"
                         : encoding == PositionEncoding::Utf16 ? "utf-16"
                                                               : "utf-32");
        INFO(name);
        Client izmir;
        izmir.initialize(json::Value::object(), {name});
        izmir.open("untitled:izmir", text);
        auto published = izmir.diagnostics("untitled:izmir");
        REQUIRE(published);
        REQUIRE(codes(*published) == std::vector<std::string>{"E0206"});
        CHECK_FALSE(published->find("diagnostics")->items()[0].find("codeDescription"));
        CHECK(start_of(published->find("diagnostics")->items()[0]) ==
              line_character(text, lines, offset, encoding));
    }
    CHECK(line_character(text, lines, offset, PositionEncoding::Utf8).character !=
          line_character(text, lines, offset, PositionEncoding::Utf16).character);
    CHECK(line_character(text, lines, offset, PositionEncoding::Utf16).character !=
          line_character(text, lines, offset, PositionEncoding::Utf32).character);
}
TEST_CASE("incremental edits apply in the negotiated encoding", "[lsp][protocol]") {
    Client bursa;
    bursa.initialize(json::Value::object(), {"utf-16"});
    const std::string document = "untitled:bursa";
    bursa.open(document, "func main() { let s = \"🙂\"; print(67) }");
    CHECK(error_codes(*bursa.diagnostics(document)).empty());
    auto range = object({{"start", object({{"line", 0}, {"character", 34}})},
                         {"end", object({{"line", 0}, {"character", 36}})}});
    bursa.notify("textDocument/didChange",
                 object({{"textDocument", object({{"uri", document}, {"version", 2}})},
                         {"contentChanges", array({object({{"range", range}, {"text", "zz"}})})}}));
    auto published = bursa.diagnostics(document);
    REQUIRE(published);
    CHECK(published->integer_field("version") == 2);
    REQUIRE(codes(*published) == std::vector<std::string>{"E0201"});
    const std::string edited = "func main() { let s = \"🙂\"; print(zz) }";
    CHECK(start_of(published->find("diagnostics")->items()[0]) ==
          line_character(edited, line_starts(edited), static_cast<uint32_t>(edited.find("zz")),
                         PositionEncoding::Utf16));
}
TEST_CASE("unsaved module edits reach the documents that import them", "[lsp][protocol]") {
    TempDirectory directory;
    auto library = directory.path() / "lib";
    std::filesystem::create_directories(library / "Kotor");
    auto bay_path = library / "Kotor" / "bay.yugo";
    std::string error;
    REQUIRE(write_file(bay_path, "public func depth() -> Int { return 67 }\n", error));
    auto main_path = directory.path() / "main.yugo";
    const std::string main_text = "import Kotor\nfunc main() { print(Kotor.depth()) }\n";
    REQUIRE(write_file(main_path, main_text, error));
    auto program = uri(main_path), bay = uri(bay_path);

    Client kotor;
    kotor.initialize(object({{"modulePaths", array({"lib"})},
                             {"docsBase", "https://yugolang.org/lang-ref.html"}}),
                     {"utf-16"}, directory.path().string());
    kotor.open(program, main_text);
    auto published = kotor.diagnostics(program);
    REQUIRE(published);
    CHECK(codes(*published).empty());
    kotor.open(bay, text_of(bay_path));
    CHECK(codes(*kotor.diagnostics(bay)).empty());
    auto info = kotor.request("yugo/unitInfo", kotor.text_document(bay));
    CHECK(info.find("unit")->string_field("kind") == "module");
    CHECK(info.find("unit")->string_field("name") == "Kotor");
    info = kotor.request("yugo/unitInfo", kotor.text_document(program));
    CHECK(info.find("unit")->string_field("kind") == "program");

    kotor.change(bay, "public func depth(_ sea: Int) -> Int { return sea }\n", 2);
    published = kotor.diagnostics(program);
    REQUIRE(published);
    CHECK_FALSE(codes(*published).empty());
    CHECK(codes(*kotor.diagnostics(bay)).empty());

    kotor.change(bay, "public func depth() -> Int { return missing }\n", 3);
    published = kotor.diagnostics(program);
    REQUIRE(published);
    REQUIRE(codes(*published) == std::vector<std::string>{"L0100"});
    const auto& summary = published->find("diagnostics")->items()[0];
    CHECK(start_of(summary) == LineCharacter{0, 7});
    REQUIRE(summary.find("codeDescription"));
    CHECK(summary.find("codeDescription")->string_field("href") ==
          "https://yugolang.org/lang-ref.html#l0100");
    CHECK(summary.string_field("message")->find("module 'Kotor' has 1 error") != std::string::npos);
    const auto* related = summary.find("relatedInformation");
    REQUIRE(related);
    CHECK(related->items()[0].find("location")->string_field("uri") == bay);
    CHECK_FALSE(codes(*kotor.diagnostics(bay)).empty());

    kotor.close(bay);
    published = kotor.diagnostics(program);
    REQUIRE(published);
    CHECK(codes(*published).empty());
}
TEST_CASE("standard library files are analyzed as their module", "[lsp][protocol]") {
    auto span = std::filesystem::path(YUGO_TEST_STDLIB) / "core" / "span.yugo";
    auto document = uri(span);
    Client sofia;
    sofia.initialize();
    sofia.open(document, text_of(span));
    auto published = sofia.diagnostics(document);
    REQUIRE(published);
    CHECK(codes(*published).empty());
    auto info = sofia.request("yugo/unitInfo", sofia.text_document(document));
    CHECK(info.find("unit")->string_field("kind") == "module");
    CHECK(info.find("unit")->string_field("name") == "core");
    CHECK(info.find("files")->size() > 10);
}
TEST_CASE("queued requests can be cancelled and unknown documents are rejected",
          "[lsp][protocol]") {
    Client skopje;
    skopje.initialize();
    skopje.open("untitled:skopje", "func main() { print(67) }");
    auto request = object({{"jsonrpc", "2.0"},
                           {"id", 67},
                           {"method", "yugo/unitInfo"},
                           {"params", skopje.text_document("untitled:skopje")}});
    auto cancel = object(
        {{"jsonrpc", "2.0"}, {"method", "$/cancelRequest"}, {"params", object({{"id", 67}})}});
    CHECK(skopje.raw(rpc::frame(request.dump()) + rpc::frame(cancel.dump())));
    auto answered = skopje.take_response(67);
    REQUIRE(answered);
    CHECK(error_of(*answered).integer_field("code") == -32800);
    CHECK(error_of(*answered).string_field("message")->starts_with("L0006"));
    bool error = false;
    auto missing =
        skopje.request("yugo/unitInfo", skopje.text_document("file:///nowhere/ohrid.yugo"), &error);
    CHECK(error);
    CHECK(missing.integer_field("code") == -32602);
    CHECK(missing.string_field("message")->starts_with("L0004"));
}
TEST_CASE("files for another target are reported as inactive", "[lsp][protocol]") {
    TempDirectory directory;
    auto document = uri(directory.path() / "trabzon.windows.yugo");
    Client trabzon;
    trabzon.initialize();
    trabzon.open(document, "func main() { let x: Int = true }");
    auto published = trabzon.diagnostics(document);
    REQUIRE(published);
    REQUIRE(codes(*published) == std::vector<std::string>{"L0101"});
    CHECK(published->find("diagnostics")->items()[0].integer_field("severity") == 3);
}
TEST_CASE("invalid settings are reported and keep their defaults", "[lsp][protocol]") {
    Client pristina;
    pristina.initialize(object({{"maxErrors", 0}, {"check", "sometimes"}, {"modulePaths", 67}}));
    auto shown = pristina.take("window/showMessage");
    REQUIRE(shown.size() == 3);
    for (const auto& message : shown) {
        CHECK(message.find("params")->string_field("message")->starts_with("L0008"));
    }
    pristina.notify("workspace/didChangeConfiguration",
                    object({{"settings", object({{"yugo", object({{"check", "types"}})}})}}));
    pristina.open("untitled:pristina", "func main() { let x: Int = true }");
    auto published = pristina.diagnostics("untitled:pristina");
    REQUIRE(published);
    CHECK(codes(*published) == std::vector<std::string>{"E0203"});
    auto info = pristina.request("yugo/unitInfo", pristina.text_document("untitled:pristina"));
    for (const auto& timing : info.find("timings")->items()) {
        CHECK(timing.string_field("phase") != "borrow-check");
    }
}
TEST_CASE("the threaded server debounces edits and publishes versions in order",
          "[lsp][protocol]") {
    Client ankara(options({}, true));
    ankara.initialize(object({{"diagnosticsDelay", 20}}));
    const std::string document = "untitled:ankara";
    ankara.open(document, "func main() { print(67) }");
    for (int64_t version = 2; version <= 40; ++version) {
        auto text = version % 2 ? "func main() { let x: Int = true }" : "func main() { print(67) }";
        ankara.send(object(
            {{"jsonrpc", "2.0"},
             {"method", "textDocument/didChange"},
             {"params", object({{"textDocument", object({{"uri", document}, {"version", version}})},
                                {"contentChanges", array({object({{"text", text}})})}})}}));
    }
    ankara.settle();
    auto published = ankara.take("textDocument/publishDiagnostics");
    REQUIRE_FALSE(published.empty());
    int64_t previous = 0;
    for (const auto& message : published) {
        auto version = *message.find("params")->integer_field("version");
        CHECK(version > previous);
        previous = version;
    }
    CHECK(previous == 40);
    CHECK(codes(*published.back().find("params")).empty());
    auto info = ankara.request("yugo/unitInfo", ankara.text_document(document));
    CHECK(info.integer_field("diagnostics") == 0);
    CHECK(ankara.malformed() == 0);
}
