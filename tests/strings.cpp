#include "concurrency_support.h"
#include "lsp_support.h"
#include "yugo/format.h"
#include "yugo/system_host.h"
#include "yugo/token.h"

using namespace yugo;
namespace {
struct Lexed {
    Sources sources;
    Atoms atoms;
    Diagnostics diagnostics{100};
    std::vector<Token> tokens;
};
std::unique_ptr<Lexed> lexed(const std::string& text) {
    auto result = std::make_unique<Lexed>();
    auto file = result->sources.add("strings.yugo", text);
    result->tokens = lex(file, result->sources, result->atoms, result->diagnostics);
    return result;
}
std::pair<TokenKind, std::string> literal(const std::string& text) {
    auto l = lexed(text);
    INFO(text);
    INFO(l->diagnostics.render_text(l->sources));
    CHECK(l->diagnostics.all().empty());
    for (const auto& token : l->tokens) {
        if (token.kind == TokenKind::String || token.kind == TokenKind::Bytes ||
            token.kind == TokenKind::StringHead) {
            return {token.kind, std::string(l->atoms.get(token.atom))};
        }
    }
    FAIL("no literal");
    return {};
}
void execute_io(const std::string& source, uint64_t exit, const std::string& output) {
    using namespace concurrency_test;
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            mir::VirtualSystem system({});
            mir::InterpretOptions options;
            options.system = &system;
            auto result = mir::interpret(c->module, options);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == exit);
            CHECK(result.output == output);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = native(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == static_cast<int>(exit));
                CHECK(run.out == output);
            }
#endif
        }
    }
}
}

TEST_CASE("multiline and raw literals decode as specified", "[text][strings]") {
    using enum TokenKind;
    using Decoded = std::pair<std::string, std::pair<TokenKind, std::string>>;
    const std::vector<Decoded> cases = {
        {"\"\"\"\n    Sarajevo\n      Mostar\n    \"\"\"", {String, "Sarajevo\n  Mostar"}},
        {"\"\"\"\n\"\"\"", {String, ""}},
        {"\"\"\"\n    one\n\n    two\n    \"\"\"", {String, "one\n\ntwo"}},
        {"\"\"\"\n    a\n  \n      \n    b\n    \"\"\"", {String, "a\n\n  \nb"}},
        {"\"\"\"\n    a\n\n    \"\"\"", {String, "a\n"}},
        {"\"\"\"\n    Tuzla \\\n    Bihac\n    \"\"\"", {String, "Tuzla Bihac"}},
        {"\"\"\"\n    \\\"\"\"\\n\\t\"x\"\n    \"\"\"", {String, "\"\"\"\n\t\"x\""}},
        {"\"\"\"\r\n    a\r\n    b\r\n    \"\"\"", {String, "a\nb"}},
        {"\"\"\"   \n  tab\tkept  \n  \"\"\"", {String, "tab\tkept  "}},
        {"#\"\\d+ \\(not) \\n\"#", {String, "\\d+ \\(not) \\n"}},
        {"#\"a\"b\"#", {String, "a\"b"}},
        {"##\"x\"#y\"##", {String, "x\"#y"}},
        {"#\"\\#n\\#t\\#\\\"#", {String, "\n\t\\"}},
        {"#\"\"\"\n  a\\b \"\"\" \\#t|\n  \"\"\"#", {String, "a\\b \"\"\" \t|"}},
        {"b\"\"\"\n  AB\n  \"\"\"", {Bytes, "AB"}},
        {"b#\"\\x41\"#", {Bytes, "\\x41"}},
        {"b#\"\\#x41\\(\"#", {Bytes, "A\\("}},
        {"\"caf\\u{E9} \\u{1F600}\"", {String, "caf\u00E9 \U0001F600"}},
        {"\"\"\"\n    \\u{41}\\u{10FFFF}\n    \"\"\"", {String, "A\U0010FFFF"}},
        {"#\"\\u{41} \\#u{41}\"#", {String, "\\u{41} A"}},
        {"\"\"\"\n    Izmir \\(n)\n    \"\"\"", {StringHead, "Izmir "}},
        {"#\"Izmir \\#(n)\"#", {StringHead, "Izmir "}},
    };
    for (const auto& [text, expected] : cases) {
        CHECK(literal(text) == expected);
    }
    auto l = lexed("\"\"\"\n    Izmir \\(n) and \\(m)\n      done\n    \"\"\"\n67");
    REQUIRE(l->diagnostics.all().empty());
    std::vector<std::pair<TokenKind, std::string>> segments;
    for (const auto& token : l->tokens) {
        if (token.kind == StringHead || token.kind == StringMiddle || token.kind == StringTail) {
            segments.push_back({token.kind, std::string(l->atoms.get(token.atom))});
        }
    }
    CHECK(segments == std::vector<std::pair<TokenKind, std::string>>{
                          {StringHead, "Izmir "}, {StringMiddle, " and "}, {StringTail, "\n  done"}});
    CHECK(l->tokens[l->tokens.size() - 2].kind == Integer);
}

TEST_CASE("string literal diagnostics are precise and recover", "[text][strings][diagnostics]") {
    struct Bad {
        std::string text, code, range;
        std::string related = {};
    };
    for (const auto& test : std::vector<Bad>{
             {"\"\"\"\n        ok\n      bad\n        \"\"\"", "E0111", "      ", "\"\"\""},
             {"\"\"\"\n    text\"\"\"", "E0111", "\"\"\""},
             {"\"\"\" text\n    \"\"\"", "E0111", " text"},
             {"\"\"\"\n    never closed\n", "E0103", "\"\"\"\n    never closed\n\nlet later = 67"},
             {"#\"open\n", "E0103", "#\"open"},
             {"##\"x\"#\n", "E0103", "##\"x\"#"},
             {"#\"\\#q\"#", "E0104", "\\#q"},
             {"\"\\u{D800}\"", "E0104", "\\u{D800}"},
             {"\"\\u{}\"", "E0104", "\\u{}"},
             {"\"\\u{1234567}\"", "E0104", "\\u{1234567}"},
             {"b\"\\u{41}\"", "E0104", "\\u{41}"},
             {"b#\"é\"#", "E0104", "é"},
             {"\"\"\"\n    \\(1 +\n    2)\n    \"\"\"", "E0103", "\\(1 +\n"},
         }) {
        INFO(test.text);
        auto l = lexed("let s = " + test.text + "\nlet later = 67");
        INFO(l->diagnostics.render_text(l->sources));
        REQUIRE(!l->diagnostics.all().empty());
        const auto& d = l->diagnostics.all()[0];
        CHECK(d.code == test.code);
        if (test.code == "E0103" && test.text.starts_with("\"\"\"\n    \\(")) {
            CHECK(d.message == "unterminated string interpolation");
        } else {
            CHECK(l->sources.text(d.span) == test.range);
        }
        if (!test.related.empty()) {
            REQUIRE(d.labels.size() == 1);
            CHECK(l->sources.text(d.labels[0].span) == test.related);
        }
        if (test.code != "E0103") {
            CHECK(l->tokens[l->tokens.size() - 2].kind == TokenKind::Integer);
        }
    }
    auto l = lexed("let b = #case_index(of: x)\nlet c = b#ok");
    std::vector<TokenKind> kinds;
    for (const auto& token : l->tokens) {
        kinds.push_back(token.kind);
    }
    CHECK(std::count(kinds.begin(), kinds.end(), TokenKind::Hash) == 2);
    CHECK(std::count(kinds.begin(), kinds.end(), TokenKind::String) == 0);
}

TEST_CASE("multiline and raw literals run and format verbatim", "[text][strings][native]") {
    execute_io(R"yugo(import core
import io
func main() -> Int {
    let n = 67
    print("""
        yugo: compile Sarajevo sources
          --check   only check \(n)
        joined \
        line
        """)
    print(#"\d+ \(n) \#(n)"#)
    let raw = #"""
      a\b "" """ |
      """#
    print(raw)
    let bytes = b"""
        AB
        """
    return n + core.static_bytes(bytes).count - 2
}
)yugo",
               67,
               "yugo: compile Sarajevo sources\n  --check   only check 67\n"
               "joined line\n\\d+ \\(n) 67\na\\b \"\" \"\"\" |\n");

    const std::string source = "func main() {\r\n  let a = \"\"\"\r\n      x   \r\n    y\r\n"
                               "    \"\"\"\r\n    print(a)\r\n}\r\n";
    auto result = format::format_source("strings.yugo", source);
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    CHECK(result->text == "func main() {\n    let a = \"\"\"\r\n      x   \r\n    y\r\n"
                          "    \"\"\"\n    print(a)\n}\n");
    auto again = format::format_source("strings.yugo", result->text);
    REQUIRE(again->ok());
    CHECK(again->text == result->text);
}

TEST_CASE("the language server splits multiline literal tokens per line", "[text][strings]") {
    using namespace lsp_test;
    Client ohrid;
    ohrid.initialize(json::Value::object(), {"utf-16"});
    const std::string document = "untitled:ohrid";
    const std::string text = "func main() {\n    let s = \"\"\"\n        lake\n        \"\"\"\n"
                             "    print(s)\n}\n";
    ohrid.open(document, text);
    REQUIRE(error_codes(*ohrid.diagnostics(document)).empty());
    auto result = ohrid.request("textDocument/semanticTokens/full", ohrid.text_document(document));
    const auto& data = result.find("data")->items();
    uint32_t line = 0;
    std::vector<uint32_t> string_lines;
    auto lines = line_starts(text);
    for (size_t i = 0; i < data.size(); i += 5) {
        line += static_cast<uint32_t>(*data[i].integer());
        auto length = static_cast<uint32_t>(*data[i + 2].integer());
        auto begin = lines.at(line);
        auto end = line + 1 < lines.size() ? lines[line + 1] : static_cast<uint32_t>(text.size());
        CHECK(length <= end - begin);
        if (*data[i + 3].integer() == 14) {
            string_lines.push_back(line);
        }
    }
    CHECK(string_lines == std::vector<uint32_t>{1, 2, 3});
}
