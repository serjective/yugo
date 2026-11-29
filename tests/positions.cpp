#include "lsp_support.h"
#include "yugo/support.h"

using namespace yugo;
namespace {
std::vector<uint32_t> scalar_boundaries(std::string_view text) {
    std::vector<uint32_t> result;
    for (uint32_t at = 0; at <= text.size();) {
        bool crlf_middle = at > 0 && at < text.size() && text[at - 1] == '\r' && text[at] == '\n';
        if (!crlf_middle) {
            result.push_back(at);
        }
        if (at == text.size()) {
            break;
        }
        at += std::max(1u, utf8_length(text, at));
    }
    return result;
}
}

TEST_CASE("positions convert between byte offsets and every code-unit encoding",
          "[ide][positions]") {
    const std::string trabzon = "let a = \"é🙂\"\r\n\tb\rc\n\xff"
                                "d🙂\n";
    auto lines = line_starts(trabzon);
    REQUIRE(lines.size() == 5);
    CHECK(lines[1] == trabzon.find("\tb"));
    CHECK(lines[2] == trabzon.find("c\n"));
    auto smile = static_cast<uint32_t>(trabzon.find("🙂"));
    auto quote = smile + 4;
    CHECK(line_character(trabzon, lines, smile, PositionEncoding::Utf8) == LineCharacter{0, smile});
    CHECK(line_character(trabzon, lines, smile, PositionEncoding::Utf16) == LineCharacter{0, 10});
    CHECK(line_character(trabzon, lines, smile, PositionEncoding::Utf32) == LineCharacter{0, 10});
    CHECK(line_character(trabzon, lines, quote, PositionEncoding::Utf16) == LineCharacter{0, 12});
    CHECK(line_character(trabzon, lines, quote, PositionEncoding::Utf32) == LineCharacter{0, 11});
    CHECK(line_character(trabzon, lines, smile + 2, PositionEncoding::Utf16) ==
          LineCharacter{0, 10});
    CHECK(offset_at(trabzon, lines, {0, 11}, PositionEncoding::Utf16) == smile);
    CHECK(offset_at(trabzon, lines, {0, 12}, PositionEncoding::Utf16) == quote);
    auto crlf = static_cast<uint32_t>(trabzon.find("\r\n"));
    CHECK(offset_at(trabzon, lines, {0, 67}, PositionEncoding::Utf8) == crlf);
    CHECK(offset_at(trabzon, lines, {2, 67}, PositionEncoding::Utf32) == lines[2] + 1);
    CHECK(offset_at(trabzon, lines, {4, 0}, PositionEncoding::Utf16) == trabzon.size());
    CHECK_FALSE(offset_at(trabzon, lines, {5, 0}, PositionEncoding::Utf16));
    auto invalid = static_cast<uint32_t>(trabzon.find('\xff'));
    for (auto encoding :
         {PositionEncoding::Utf8, PositionEncoding::Utf16, PositionEncoding::Utf32}) {
        CHECK(line_character(trabzon, lines, invalid + 1, encoding) == LineCharacter{3, 1});
        CHECK(offset_at(trabzon, lines, {3, 1}, encoding) == invalid + 1);
    }
    CHECK(line_character(trabzon, lines, 1000, PositionEncoding::Utf8) == LineCharacter{4, 0});
}
TEST_CASE("position conversion round-trips at every scalar boundary", "[ide][positions]") {
    const std::vector<std::string> corpus = {
        "",
        "67",
        "\n",
        "\r\n\r\n",
        "\r\r\n\n",
        "func izmir() {\n    let kofte = \"🇹🇷🇧🇦\" // flags\r\n}",
        std::string("a\xc3") + "\xe2\x82" + "b\xf0\x9f\x99\n\xed\xa0\x80z",
        "no final newline 🙂",
    };
    for (const auto& text : corpus) {
        INFO(text);
        auto lines = line_starts(text);
        Sources sources;
        auto file = sources.add("samsun.yugo", text);
        CHECK(sources.file(file).lines == lines);
        for (auto encoding :
             {PositionEncoding::Utf8, PositionEncoding::Utf16, PositionEncoding::Utf32}) {
            LineCharacter previous;
            for (auto offset : scalar_boundaries(text)) {
                auto position = line_character(text, lines, offset, encoding);
                CHECK(sources.line_character(file, offset, encoding) == position);
                CHECK(offset_at(text, lines, position, encoding) == offset);
                CHECK(sources.offset_at(file, position, encoding) == offset);
                CHECK(previous <= position);
                previous = position;
                if (encoding == PositionEncoding::Utf32) {
                    auto classic = sources.position({file, offset, offset});
                    CHECK(classic.line == position.line + 1);
                    CHECK(classic.column == position.character + 1);
                }
            }
        }
    }
}

TEST_CASE("source positions count scalars on every kind of line", "[ide][positions]") {
    std::string long_line = "let kars = [";
    for (int i = 0; i < 2000; ++i) {
        long_line += "67, ";
    }
    long_line += "67]";
    const std::string text = long_line + "\r\nlet é = \"🙂\" + x\n\xff" + "b\n";
    Sources sources;
    auto file = sources.add("izmir.yugo", text);
    auto at = [&](size_t offset) {
        return sources.position(
            {file, static_cast<uint32_t>(offset), static_cast<uint32_t>(offset)});
    };
    auto last = long_line.rfind("67");
    CHECK(at(last).line == 1);
    CHECK(at(last).column == last + 1);
    auto x = text.find(" x\n") + 1;
    CHECK(x - (long_line.size() + 2) == 18);
    CHECK(at(x).line == 2);
    CHECK(at(x).column == 15);
    auto b = text.find("b\n");
    CHECK(at(b).line == 3);
    CHECK(at(b).column == 2);
}
