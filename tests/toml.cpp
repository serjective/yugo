#include "yugo/toml.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

namespace {
struct Parsed {
    Sources sources;
    Diagnostics diagnostics{100};
    toml::Document document;
    FileId file;
    std::string text_of(SourceSpan span) const {
        return std::string(sources.text(span));
    }
    std::string string_at(toml::ValueId table, std::string_view key) const {
        auto value = document.get(table, key, toml::Kind::String);
        REQUIRE(value);
        return value->string;
    }
    int64_t integer_at(toml::ValueId table, std::string_view key) const {
        auto value = document.get(table, key, toml::Kind::Integer);
        REQUIRE(value);
        return value->integer;
    }
    const toml::Value& at(toml::ValueId id) const {
        return document[id];
    }
};
std::unique_ptr<Parsed> parse(std::string text, toml::Limits limits = {}) {
    auto parsed = std::make_unique<Parsed>();
    parsed->file = parsed->sources.add("yugo.toml", std::move(text));
    parsed->document = toml::parse(parsed->sources, parsed->file, parsed->diagnostics, limits);
    return parsed;
}
std::unique_ptr<Parsed> accepted(std::string text) {
    auto parsed = parse(std::move(text));
    INFO(parsed->diagnostics.render_text(parsed->sources));
    REQUIRE_FALSE(parsed->diagnostics.has_errors());
    return parsed;
}
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(std::string text, toml::Limits limits = {}) {
    auto parsed = parse(std::move(text), limits);
    Codes codes;
    for (const auto& diagnostic : parsed->diagnostics.all()) {
        codes.emplace_back(diagnostic.code, parsed->text_of(diagnostic.span));
    }
    return codes;
}
const Diagnostic& only(const Parsed& parsed) {
    INFO(parsed.diagnostics.render_text(parsed.sources));
    REQUIRE(parsed.diagnostics.all().size() == 1);
    return parsed.diagnostics.all().front();
}
}

TEST_CASE("TOML documents keep their meaning", "[toml]") {
    auto p = accepted(R"(# Sarajevo package
name = "sarajevo_json"   # trailing comment
"quoted key" = 'C:\Users\ayse'
escapes = "tab\tquote\"slash\\ \u00e7evap \U0001F600"
count = 1_067
negative = -67
plus = +67
zero = 0
yes = true
no = false
empty = ""
nested = [[1, 2], ["a"], [], [ { x = 1 } ]]
multiline = [
    "beograd",   # comment inside
    "skopje",

]
inline = { git = "https://example.org/tarih", version = "1.4", a.b = 2 }
site.owner.name = "Mehmet"
site.owner.city = "Izmir"

[package]
version = "0.3.1"

[profile.release]
optimization = 2

[profile]
debug = true

[[bin]]
name = "kotor"
[bin.extra]
level = 1

[[bin]]
name = "ohrid"
)");
    auto root = p->document.root();
    CHECK(p->string_at(root, "name") == "sarajevo_json");
    CHECK(p->string_at(root, "quoted key") == "C:\\Users\\ayse");
    CHECK(p->string_at(root, "escapes") == "tab\tquote\"slash\\ \xC3\xA7"
                                           "evap \xF0\x9F\x98\x80");
    CHECK(p->integer_at(root, "count") == 1067);
    CHECK(p->integer_at(root, "negative") == -67);
    CHECK(p->integer_at(root, "plus") == 67);
    CHECK(p->integer_at(root, "zero") == 0);
    CHECK(p->document.get(root, "yes", toml::Kind::Boolean)->boolean);
    CHECK_FALSE(p->document.get(root, "no", toml::Kind::Boolean)->boolean);
    CHECK(p->string_at(root, "empty").empty());
    auto nested = p->document.get(root, "nested", toml::Kind::Array);
    REQUIRE(nested);
    REQUIRE(nested->items.size() == 4);
    CHECK(p->at(nested->items[0]).items.size() == 2);
    CHECK(p->at(nested->items[2]).items.empty());
    CHECK(p->at(p->at(nested->items[3]).items[0]).kind == toml::Kind::Table);
    auto multiline = p->document.get(root, "multiline", toml::Kind::Array);
    REQUIRE(multiline->items.size() == 2);
    CHECK(p->at(multiline->items[1]).string == "skopje");
    auto inline_table = p->document.find(root, "inline")->value;
    CHECK(p->at(inline_table).origin == toml::Origin::Inline);
    CHECK(p->string_at(inline_table, "version") == "1.4");
    CHECK(p->integer_at(p->document.find(inline_table, "a")->value, "b") == 2);
    CHECK(p->string_at(p->document.table({"site", "owner"}), "city") == "Izmir");
    CHECK(p->string_at(p->document.table({"package"}), "version") == "0.3.1");
    CHECK(p->integer_at(p->document.table({"profile", "release"}), "optimization") == 2);
    CHECK(p->document.get(p->document.table({"profile"}), "debug", toml::Kind::Boolean));
    auto bins = p->document.get(root, "bin", toml::Kind::Array);
    REQUIRE(bins);
    CHECK(bins->array_of_tables);
    REQUIRE(bins->items.size() == 2);
    CHECK(p->string_at(bins->items[0], "name") == "kotor");
    CHECK(p->integer_at(p->document.find(bins->items[0], "extra")->value, "level") == 1);
    CHECK(p->string_at(bins->items[1], "name") == "ohrid");
    CHECK(p->at(root).entries.front().key == "name");
    CHECK(p->at(root).entries[1].key == "quoted key");
}

TEST_CASE("TOML values and keys carry their source ranges", "[toml]") {
    auto p = accepted("[dependencies]\ntarih = { git = \"https://x/tarih\", version = \"1.4\" }\n"
                      "\"zeytin.yag\" = { path = '../zeytin' }\n");
    auto dependencies = p->document.table({"dependencies"});
    REQUIRE(dependencies);
    CHECK(p->text_of(p->at(dependencies).span) == "[dependencies]");
    auto tarih = p->document.find(dependencies, "tarih");
    CHECK(p->text_of(tarih->key_span) == "tarih");
    CHECK(p->text_of(p->at(tarih->value).span) ==
          "{ git = \"https://x/tarih\", version = \"1.4\" }");
    auto version = p->document.find(tarih->value, "version");
    CHECK(p->text_of(version->key_span) == "version");
    CHECK(p->text_of(p->at(version->value).span) == "\"1.4\"");
    auto zeytin = p->document.find(dependencies, "zeytin.yag");
    REQUIRE(zeytin);
    CHECK(p->text_of(zeytin->key_span) == "\"zeytin.yag\"");
    CHECK(p->text_of(p->at(p->document.find(zeytin->value, "path")->value).span) == "'../zeytin'");
}

TEST_CASE("TOML accepts CRLF, a byte order mark and large tables", "[toml]") {
    auto p = accepted("\xEF\xBB\xBF[package]\r\nname = \"edirne\"\r\n# done\r\n");
    CHECK(p->string_at(p->document.table({"package"}), "name") == "edirne");
    std::string many = "[table]\n";
    for (int i = 0; i < 67; ++i) {
        many += "key" + std::to_string(i) + " = " + std::to_string(i) + "\n";
    }
    auto large = accepted(many);
    auto table = large->document.table({"table"});
    CHECK(large->integer_at(table, "key0") == 0);
    CHECK(large->integer_at(table, "key66") == 66);
    CHECK_FALSE(large->document.find(table, "key67"));
    auto duplicate = parse(many + "key40 = 1\n");
    CHECK(only(*duplicate).code == "E0502");
}

TEST_CASE("TOML features outside the subset are rejected", "[toml][diagnostics]") {
    CHECK(errors("version = 1.4\n") == Codes{{"E0501", "1.4"}});
    auto floating = parse("version = 1.4\n");
    CHECK(only(*floating).message == "floating-point values are not supported in yugo.toml");
    CHECK(only(*floating).notes ==
          std::vector<std::string>{"versions are strings: write \"1.4\", not 1.4"});
    CHECK(errors("x = 6.7e1\ny = inf\nz = -nan\n") ==
          Codes{{"E0501", "6.7e1"}, {"E0501", "inf"}, {"E0501", "-nan"}});
    CHECK(errors("released = 1979-05-27\nat = 07:32:00\n") ==
          Codes{{"E0501", "1979-05-27"}, {"E0501", "07:32:00"}});
    CHECK(errors("released = 1979-05-27T07:32:00Z\n") == Codes{{"E0501", "1979-05-27T07:32:00Z"}});
    CHECK(errors("text = \"\"\"\nsimit\n\"\"\"\n").front() ==
          std::pair<std::string, std::string>{"E0501", "\"\"\""});
    CHECK(errors("text = '''x'''\n") == Codes{{"E0501", "'''"}});
    CHECK(errors("mask = 0x43\nmode = 0o755\nbits = 0b1\n") ==
          Codes{{"E0501", "0x43"}, {"E0501", "0o755"}, {"E0501", "0b1"}});
}

TEST_CASE("TOML redefinitions follow the defined-table rules", "[toml][diagnostics]") {
    auto duplicate = parse("name = \"a\"\nname = \"b\"\n");
    const auto& first = only(*duplicate);
    CHECK(first.code == "E0502");
    CHECK(first.message == "duplicate key 'name'");
    CHECK(duplicate->text_of(first.span) == "name");
    CHECK(duplicate->sources.position(first.span).line == 2);
    REQUIRE(first.labels.size() == 1);
    CHECK(duplicate->sources.position(first.labels[0].span).line == 1);
    CHECK(first.labels[0].message == "first defined here");

    auto tables = parse("[package]\nname = \"a\"\n\n[package]\nversion = \"1\"\n");
    CHECK(only(*tables).message == "table [package] is defined more than once");
    CHECK(tables->text_of(only(*tables).span) == "[package]");
    CHECK(tables->sources.position(only(*tables).labels[0].span).line == 1);

    CHECK(errors("a.b = 1\n[a]\n") == Codes{{"E0502", "[a]"}});
    CHECK(errors("a = { b = 1 }\na.c = 2\n") == Codes{{"E0502", "a"}});
    CHECK(errors("a = { b = 1 }\n[a.c]\n") == Codes{{"E0502", "[a.c]"}});
    CHECK(errors("a = [1]\n[[a]]\n") == Codes{{"E0502", "[[a]]"}});
    CHECK(errors("[[a]]\n[a]\n") == Codes{{"E0502", "[a]"}});
    CHECK(errors("a = 1\n[a.b]\n") == Codes{{"E0502", "[a.b]"}});
    CHECK(errors("a = 1\na.b = 2\n") == Codes{{"E0502", "a"}});
    CHECK(errors("[a.b]\nx = 1\n[a]\nb.y = 2\n") == Codes{{"E0502", "b"}});
    CHECK(errors("a = { b.c = 1, b = 2 }\n") == Codes{{"E0502", "b"}});
    accepted("[a.b]\n[a]\nx = 1\n");
    accepted("[fruit]\napple.color = \"red\"\n[fruit.apple.texture]\nsmooth = true\n");
    accepted("[[a]]\n[a.b]\n[[a]]\n[a.b]\n");
}

TEST_CASE("TOML strings report bad escapes and control characters", "[toml][diagnostics]") {
    CHECK(errors("x = \"bad \\q escape\"\n") == Codes{{"E0503", "\\q"}});
    CHECK(errors("x = \"\\uD800\"\n") == Codes{{"E0503", "\\uD800"}});
    CHECK(errors("x = \"\\u12\"\n") == Codes{{"E0503", "\\u12"}});
    CHECK(errors("x = \"open\ny = 1\n") == Codes{{"E0503", "\"open"}});
    CHECK(errors("x = 'open\n") == Codes{{"E0503", "'open"}});
    CHECK(errors("x = \"a\x01"
                 "b\"\n") == Codes{{"E0503", "\x01"}});
    CHECK(errors("x = 'a\x7F'\n") == Codes{{"E0503", "\x7F"}});
    CHECK(errors("x = \"\xC3\x28\"\n") == Codes{{"E0503", "\xC3"}});
}

TEST_CASE("TOML syntax errors have precise ranges", "[toml][diagnostics]") {
    CHECK(errors("name \"x\"\n") == Codes{{"E0500", "\""}});
    CHECK(errors("name =\n") == Codes{{"E0500", "\n"}});
    CHECK(errors("name = bogus\n") == Codes{{"E0500", "bogus"}});
    CHECK(errors("na%me = 1\n") == Codes{{"E0500", "%"}});
    CHECK(errors("count = 067\n") == Codes{{"E0500", "067"}});
    CHECK(errors("count = 1__0\nother = _1\n") == Codes{{"E0500", "1__0"}, {"E0500", "_1"}});
    CHECK(errors("count = 9223372036854775807\n").empty());
    CHECK(errors("count = -9223372036854775808\n").empty());
    CHECK(errors("count = 9223372036854775808\n") == Codes{{"E0500", "9223372036854775808"}});
    CHECK(errors("t = { a = 1, }\n") == Codes{{"E0500", "}"}});
    CHECK(errors("t = { a = 1,\n b = 2 }\n") == Codes{{"E0500", "\n"}});
    CHECK(errors("name = \"x\" extra\n") == Codes{{"E0500", "e"}});
    CHECK(errors("[package\n") == Codes{{"E0500", "\n"}});
    CHECK(errors("[[bin]\n") == Codes{{"E0500", "]"}});
    CHECK(errors("a = 1\rb = 2\n").front().first == "E0500");
    CHECK(errors("# bell \x07\n") == Codes{{"E0500", "\x07"}});
    CHECK(errors("list = [1, 2\n") == Codes{{"E0500", "["}});
    auto missing = parse("name = \n");
    CHECK(only(*missing).message == "expected a value, found the end of the line");
}

TEST_CASE("TOML errors recover per line without cascades", "[toml][diagnostics]") {
    auto p = parse(R"([package]
name = "ok"
version = 1.0
license = 'MIT
list = [
    "beograd"
    "skopje",
    "sofia",
]
after = true
after = false
)");
    Codes codes;
    for (const auto& diagnostic : p->diagnostics.all()) {
        codes.emplace_back(diagnostic.code, p->text_of(diagnostic.span));
    }
    CHECK(codes == Codes{{"E0501", "1.0"}, {"E0503", "'MIT"}, {"E0500", "\""}, {"E0502", "after"}});
}

TEST_CASE("TOML limits bound size, nesting and values", "[toml][diagnostics]") {
    toml::Limits small;
    small.bytes = 16;
    CHECK(errors("name = \"sarajevo-bascarsija\"\n", small).front().first == "E0504");
    std::string deep = "x = " + std::string(40, '[') + std::string(40, ']') + "\n";
    CHECK(errors(deep).front().first == "E0504");
    toml::Limits few;
    few.values = 4;
    CHECK(errors("a = 1\nb = 2\nc = 3\nd = 4\n", few) == Codes{{"E0504", "4"}});
    std::string long_key = "a";
    for (int i = 0; i < 40; ++i) {
        long_key += ".a";
    }
    CHECK(errors(long_key + " = 1\n").front().first == "E0504");
}

TEST_CASE("the TOML writer produces documents that parse back", "[toml]") {
    toml::Writer writer;
    writer.comment("generated by yugoc");
    writer.integer("version", 1);
    writer.header({"package"});
    writer.string("name", "kotor \"stari grad\"\n\x01");
    writer.boolean("published", false);
    writer.strings("authors", {"Ayşe", "Marko"});
    writer.array_header({"package", "dependency list"});
    writer.inline_strings("tarih", {{"git", "https://x/tarih"}, {"version", "1.4"}});
    writer.inline_strings("empty", {});
    CHECK(writer.text() ==
          "# generated by yugoc\nversion = 1\n\n[package]\n"
          "name = \"kotor \\\"stari grad\\\"\\n\\u0001\"\npublished = false\n"
          "authors = [\"Ayşe\", \"Marko\"]\n\n[[package.\"dependency list\"]]\n"
          "tarih = { git = \"https://x/tarih\", version = \"1.4\" }\nempty = {}\n");
    auto p = accepted(writer.text());
    CHECK(p->string_at(p->document.table({"package"}), "name") == "kotor \"stari grad\"\n\x01");
    CHECK(toml::key_text("bare-key_67") == "bare-key_67");
    CHECK(toml::key_text("needs.quote") == "\"needs.quote\"");
    CHECK(toml::key_text("") == "\"\"");
}

TEST_CASE("TOML edits keep the rest of the file byte for byte", "[toml]") {
    std::string text = R"(# Mostar project
[package]
name = "mostar"   # the bridge
version = "0.1.0"

# dependencies follow
[dependencies]
tarih = { git = "https://x/tarih", version = "1.4" }  # history
zeytin = {}

[dev-dependencies.bench]
path = "../bench"
)";
    auto p = accepted(text);
    auto dependencies = p->document.table({"dependencies"});
    auto tarih = p->document.find(dependencies, "tarih")->value;
    auto version = p->document.find(tarih, "version")->value;
    std::string error;
    std::vector<toml::TextEdit> edits{toml::replace_value(p->document, version, "\"1.7\"")};
    edits.push_back(*toml::add_entry(p->document, text, {"dependencies"}, "baklava",
                                     "{ path = \"../baklava\" }", error));
    edits.push_back(*toml::add_entry(p->document, text, {"dependencies", "zeytin"}, "path",
                                     "\"../zeytin\"", error));
    edits.push_back(
        *toml::add_entry(p->document, text, {"dependencies", "tarih"}, "rev", "\"abc\"", error));
    edits.push_back(*toml::add_entry(p->document, text, {}, "edition", "\"2026\"", error));
    edits.push_back(
        *toml::add_entry(p->document, text, {"constraints"}, "https://x/y", "\"1.2\"", error));
    edits.push_back(*toml::add_entry(p->document, text, {"dev-dependencies"}, "kit",
                                     "{ path = \"../kit\" }", error));
    auto edited = toml::apply_edits(text, edits);
    REQUIRE(edited);
    CHECK(*edited == R"(edition = "2026"
# Mostar project
[package]
name = "mostar"   # the bridge
version = "0.1.0"

# dependencies follow
[dependencies]
tarih = { git = "https://x/tarih", version = "1.7", rev = "abc" }  # history
zeytin = { path = "../zeytin" }
baklava = { path = "../baklava" }

[dev-dependencies.bench]
path = "../bench"

[constraints]
"https://x/y" = "1.2"

[dev-dependencies]
kit = { path = "../kit" }
)");
    accepted(*edited);
    CHECK_FALSE(toml::add_entry(p->document, text, {"dependencies"}, "tarih", "{}", error));
    CHECK(error == "'tarih' is already defined in [dependencies]");
    auto dotted = accepted("site.owner = \"x\"\n");
    CHECK_FALSE(toml::add_entry(dotted->document, "site.owner = \"x\"\n", {"site"}, "city", "\"y\"",
                                error));
    CHECK(error.find("dotted keys") != std::string::npos);
    auto bare = accepted("[package]\nname = \"x\"");
    auto added = toml::add_entry(bare->document, "[package]\nname = \"x\"", {"package"}, "version",
                                 "\"1.0.0\"", error);
    CHECK(toml::apply_edits("[package]\nname = \"x\"", {*added}) ==
          "[package]\nname = \"x\"\nversion = \"1.0.0\"\n");
    CHECK_FALSE(toml::apply_edits("abcdef", {{1, 3, "x"}, {2, 4, "y"}}));
}
