#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;
TEST_CASE("diagnostic corpus distinguishes source mistakes from compiler defects",
          "[diagnostics]") {
    struct Case {
        std::string source, code, primary;
        bool related = false;
    };
    const std::vector<Case> cases = {
        {"func main() { $ }", "E0100", "$"},
        {"func main() { print(\"unfinished", "E0103", "\"unfinished"},
        {"func main() { print(\"\\q\") }", "E0104", "\\q"},
        {"/* unfinished", "E0105", "/* unfinished"},
        {std::string("// ") + '\xff', "E0106", std::string(1, '\xff')},
        {"func main() { let n = 67 let m = 7 }", "E0101", "let"},
        {"class Unsupported {}", "E0102", "class"},
        {"let value = 67", "E0290", "="},
        {"var value: Int = 67\nfunc f() { print(value) }", "E0210", "value", true},
        {"let value: Int = 67\nfunc f() { value = 0 }", "E0206", "value", true},
        {"let value: Int = 67\nfunc f() { drop(value) }", "E0220", "value", true},
        {"let value: Int = 67\nlet value: Int = 7", "E0202", "let value: Int = 7", true},
        {"func main() { let n = 67; n = 68 }", "E0206", "n", true},
        {"func main() { let n: i8 = 128 }", "E0204", "128"},
        {"func main() { let values = [print(67)] }", "E0203", "print(67)"},
        {"func bad<T>(_ value: T) -> T { return value }", "E0220", "value", true},
        {"func bad<T>(_ value: T) { let moved = consume value; let again = consume value }",
         "E0221", "consume value", true},
        {"func bad<T>(_ value: inout T, _ other: T) { let r = borrow value; "
         "value = consume other; print(r.pointee) }",
         "E0203", "r.pointee"},
        {"func main() { var n = 67; let r = borrow n; n = 68; print(r.pointee) }", "E0211",
         "n = 68", true},
        {"func bad(_ n: borrowing Int) -> Ref<Int> from n { let x = 67; return borrow x }", "E0218",
         "return borrow x", true},
        {"enum Boka { case open(Int), shut }\nfunc tivat(_ b: Boka) -> Int {\n"
         "    consume switch b { case .open(let n): return n case .shut: return 0 }\n}",
         "E0220", "switch"},
        {"import builtin\nfunc main() { for i in 0..<builtin.trap(\"ohrid\") { print(i) } }",
         "E0203", "builtin.trap(\"ohrid\")"},
        {"struct Most { var k: Int\n    deinit { self = Most(k: self.k + 1) }\n}", "E0285", "self"},
    };
    for (const auto& test : cases) {
        INFO(test.source);
        auto c = compile_for_host({{"corpus.yugo", test.source}});
        REQUIRE_FALSE(c->ok());
        REQUIRE(!c->diagnostics.all().empty());
        const auto& diagnostic = c->diagnostics.all().front();
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(diagnostic.code == test.code);
        CHECK(c->sources.text(diagnostic.span) == test.primary);
        if (test.related) {
            REQUIRE(!diagnostic.labels.empty());
            CHECK(diagnostic.labels.front().span.file == diagnostic.span.file);
            CHECK(diagnostic.labels.front().span.begin < diagnostic.span.end);
            CHECK_FALSE(diagnostic.labels.front().message.empty());
        }
        for (const auto& error : c->diagnostics.all()) {
            CHECK(error.code != "E0901");
        }
        auto json = c->diagnostics.render_json(c->sources);
        CHECK(json.starts_with("{\"schemaVersion\":1,\"diagnostics\":["));
        CHECK(json.ends_with("],\"truncated\":false}\n"));
        CHECK(json.find("\"code\":" + json_quote(test.code)) != std::string::npos);
    }
}
TEST_CASE("diagnostic ranges remain byte exact across tabs Unicode and CRLF", "[diagnostics]") {
    const std::string source = "func main() {\r\n\t/* é🙂 */ let x = 67 let y = 7\r\n}\r\n";
    auto c = compile_for_host({{"unicode.yugo", source}});
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all().front();
    CHECK(diagnostic.code == "E0101");
    CHECK(diagnostic.span.begin == source.find("let y"));
    CHECK(diagnostic.span.end == source.find("let y") + 3);
    CHECK(c->sources.position(diagnostic.span).line == 2);
    CHECK(c->sources.position(diagnostic.span).column == 22);
    REQUIRE(diagnostic.fixes.size() == 1);
    const auto& fix = diagnostic.fixes[0];
    REQUIRE(fix.machine_applicable);
    CHECK(fix.span.begin == diagnostic.span.begin);
    CHECK(fix.span.end == fix.span.begin);
    auto repaired = source;
    repaired.replace(fix.span.begin, fix.span.end - fix.span.begin, fix.replacement);
    CHECK(compile_for_host({{"unicode.yugo", repaired}})->ok());
    auto text = c->diagnostics.render_text(c->sources);
    CHECK(text.find("    /* é🙂 */ let x = 67 let y = 7") != std::string::npos);
    CHECK(text.find(std::string(26, ' ') + "^~~") != std::string::npos);
}
TEST_CASE("JSON diagnostics preserve their schema and edit applicability", "[diagnostics]") {
    Sources sources;
    auto file = sources.add("quote\".yugo", "67\n");
    Diagnostics diagnostics;
    diagnostics.emit({Severity::Error,
                      "E0203",
                      "a \"quoted\" message",
                      {file, 0, 2},
                      {{{file, 0, 1}, "related"}},
                      {"a\tnote"},
                      {{{file, 0, 0}, "let ", true}, {{file, 2, 2}, ";", false}}});
    CHECK(diagnostics.render_json(sources) ==
          "{\"schemaVersion\":1,\"diagnostics\":[{\"severity\":\"error\",\"code\":\"E0203\","
          "\"message\":\"a \\\"quoted\\\" message\",\"range\":{\"file\":\"quote\\\".yugo\","
          "\"begin\":0,\"end\":2,\"line\":1,\"column\":1},\"labels\":[{\"range\":{"
          "\"file\":\"quote\\\".yugo\",\"begin\":0,\"end\":1,\"line\":1,\"column\":1},"
          "\"message\":\"related\"}],\"notes\":[\"a\\u0009note\"],\"fixIts\":[{\"range\":{"
          "\"file\":\"quote\\\".yugo\",\"begin\":0,\"end\":0,\"line\":1,\"column\":1},"
          "\"replacement\":\"let \",\"applicability\":\"machine-applicable\"},{\"range\":{"
          "\"file\":\"quote\\\".yugo\",\"begin\":2,\"end\":2,\"line\":1,\"column\":3},"
          "\"replacement\":\";\",\"applicability\":\"suggested\"}]}],\"truncated\":false}\n");
    CHECK(diagnostics.render_text(sources).find("help: suggested replacement") !=
          std::string::npos);
}
TEST_CASE("alternative fix-it groups are rendered and emitted only when present", "[diagnostics]") {
    auto c = compile_for_host({{"kotor.yugo", "struct Kotor { let x: Int\n deinit {} }\n"
                                              "enum Boka { case open(Kotor), shut }\n"
                                              "func main() { let bay = Boka.open(Kotor(x: 67))\n"
                                              "switch bay { case .open(let k): drop(k)\n"
                                              "case .shut: print(67) } }"}});
    REQUIRE_FALSE(c->ok());
    const auto& alternatives = c->diagnostics.all().front();
    CHECK(alternatives.code == "E0220");
    REQUIRE(alternatives.fixes.size() == 2);
    CHECK(alternatives.fixes[0].group == 0);
    CHECK(alternatives.fixes[1].group == 1);
    CHECK(alternatives.fixes[0].replacement == "borrow ");
    CHECK(alternatives.fixes[1].replacement == "consume ");
    auto json = c->diagnostics.render_json(c->sources);
    CHECK(json.find("\"replacement\":\"consume \",\"applicability\":\"suggested\","
                    "\"group\":1}") != std::string::npos);
    CHECK(json.find("\"replacement\":\"borrow \",\"applicability\":\"suggested\"}") !=
          std::string::npos);
    auto text = c->diagnostics.render_text(c->sources);
    CHECK(text.find("help: suggested replacement \"borrow \"") != std::string::npos);
    CHECK(text.find("help: alternatively, suggested replacement \"consume \"") !=
          std::string::npos);
}
TEST_CASE("large diagnostics are bounded without changing source ranges or partial fixes",
          "[diagnostics][robustness]") {
    const std::string name(200000, 'x');
    auto c = compile_for_host({{"large.yugo", "func main() { print(" + name + ") }"}});
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    CHECK(c->sources.text(diagnostic.span) == name);
    CHECK(diagnostic.message.size() <= 4096);
    CHECK(c->diagnostics.truncated());
    CHECK(c->diagnostics.render_text(c->sources).size() < 5000);
    CHECK(c->diagnostics.render_json(c->sources).size() < 5000);
    CHECK(c->diagnostics.render_json(c->sources).ends_with("\"truncated\":true}\n"));

    Diagnostics bounded;
    Diagnostic oversized{Severity::Error, "E0101", "too many details", diagnostic.span, {}, {}, {}};
    for (size_t i = 0; i < 100; ++i) {
        oversized.labels.push_back({diagnostic.span, name});
        oversized.notes.push_back(name);
    }
    oversized.fixes = {{diagnostic.span, name, true}, {diagnostic.span, "small", true}};
    bounded.emit(std::move(oversized));
    CHECK(bounded.all()[0].labels.size() == 16);
    CHECK(bounded.all()[0].notes.size() == 16);
    CHECK(bounded.all()[0].fixes.empty());
    CHECK(bounded.truncated());
}
TEST_CASE("text diagnostics escape invalid bytes and control characters", "[diagnostics]") {
    Sources sources;
    auto file = sources.add("bad\x1b.yugo", std::string("\t") + '\x1b' + '\x80' + "x\n");
    Diagnostics errors;
    errors.error("E0106", {file, 2, 3}, "invalid\x1b byte");
    const auto text = errors.render_text(sources);
    CHECK(text.find('\x1b') == std::string::npos);
    CHECK(text.find('\x80') == std::string::npos);
    CHECK(text.find("\\x1b\\x80x") != std::string::npos);
    CHECK(text.find(std::string(10, ' ') + "^~~~") != std::string::npos);
    CHECK(sources.position({file, 3, 4}).column == 4);
    CHECK(errors.render_json(sources).find("\\u001b") != std::string::npos);
}
TEST_CASE("driver and lexer have distinct diagnostic code families", "[diagnostics][driver]") {
    std::ostringstream out, error;
    std::vector<std::string> arguments{"--diagnostics=json", "--bad-option"};
    REQUIRE(run_driver(arguments, out, error) == 1);
    CHECK(out.str().empty());
    CHECK(error.str().find("\"code\":\"E0001\"") != std::string::npos);
    auto c = compile_for_host({{"bad-character.yugo", "$"}});
    CHECK(c->diagnostics.all()[0].code == "E0100");
    for (std::string input : {std::string(YUGO_TEST_STDLIB), std::string("/dev/zero")}) {
        std::ostringstream quiet, report;
        std::vector<std::string> check{"--check", input};
        CHECK(run_driver(check, quiet, report) == 1);
        CHECK(report.str().find("E0002") != std::string::npos);
    }
}
TEST_CASE("opaque Void pointers and references have source-level pointee errors",
          "[diagnostics][hardening]") {
    for (auto name : {"Ref", "MutRef", "UnsafePointer", "UnsafeMutablePointer"}) {
        const auto signature = "func unused(_ value: " + std::string(name) + "<Void>)";
        auto c = compile_for_host({{"opaque.yugo", signature + " {}"}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        c = compile_for_host({{"opaque.yugo", signature + " { print(value.pointee) }"}});
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0203");
        CHECK(c->sources.text(c->diagnostics.all()[0].span) == "value.pointee");
    }
}
