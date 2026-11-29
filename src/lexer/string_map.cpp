#include "yugo/token.h"
#include <algorithm>

namespace yugo {
uint32_t StringLiteralMap::source_offset(uint32_t decoded_offset) const {
    auto after = std::upper_bound(
        breakpoints.begin(), breakpoints.end(), decoded_offset,
        [](uint32_t offset, const std::pair<uint32_t, uint32_t>& point) { return offset < point.first; });
    if (after == breakpoints.begin()) {
        return breakpoints.empty() ? 0 : breakpoints.front().second;
    }
    --after;
    return after->second + (decoded_offset - after->first);
}
std::optional<StringLiteralMap> map_string_literal(std::string_view literal, uint32_t base) {
    StringLiteralMap map;
    size_t pos = 0, hashes = 0;
    while (pos < literal.size() && literal[pos] == '#') {
        ++hashes;
        ++pos;
    }
    bool multiline = literal.substr(pos, 3) == "\"\"\"";
    if (!multiline && (pos >= literal.size() || literal[pos] != '"')) {
        return std::nullopt;
    }
    pos += multiline ? 3 : 1;
    size_t delimiter = (multiline ? 3 : 1) + hashes;
    if (literal.size() < pos + delimiter) {
        return std::nullopt;
    }
    size_t end = literal.size() - delimiter;
    auto newline = [&](size_t at) -> size_t {
        if (at >= end) {
            return 0;
        }
        if (literal[at] == '\n') {
            return 1;
        }
        return literal[at] == '\r' ? (at + 1 < end && literal[at + 1] == '\n' ? 2 : 1) : 0;
    };
    auto add = [&](char byte, size_t at) {
        auto decoded = static_cast<uint32_t>(map.decoded.size());
        auto source = static_cast<uint32_t>(base + at);
        if (map.breakpoints.empty() ||
            map.breakpoints.back().second + (decoded - map.breakpoints.back().first) != source) {
            map.breakpoints.push_back({decoded, source});
        }
        map.decoded += byte;
    };
    std::string_view indentation;
    if (multiline) {
        auto opening = newline(pos);
        if (!opening && pos != end) {
            return std::nullopt;
        }
        pos += opening;
        auto line = literal.find_last_of("\r\n", end == 0 ? 0 : end - 1);
        line = line == std::string_view::npos || line < pos ? pos : line + 1;
        indentation = literal.substr(line, end - line);
        if (indentation.find_first_not_of(" \t") != std::string_view::npos) {
            return std::nullopt;
        }
    }
    auto closing_line = [&](size_t at) {
        return literal.substr(at, end - at).find_first_not_of(" \t") == std::string_view::npos;
    };
    bool line_start = multiline;
    while (pos < end) {
        if (line_start) {
            line_start = false;
            if (literal.substr(pos, indentation.size()) == indentation) {
                pos += indentation.size();
            } else {
                while (pos < end && (literal[pos] == ' ' || literal[pos] == '\t')) {
                    ++pos;
                }
            }
            continue;
        }
        if (auto length = newline(pos)) {
            if (!multiline) {
                return std::nullopt;
            }
            auto at = pos;
            pos += length;
            if (closing_line(pos)) {
                break; // The newline before the closing line is not part of the value.
            }
            add('\n', at);
            line_start = true;
            continue;
        }
        bool escape = literal[pos] == '\\' && literal.substr(pos + 1, hashes).find_first_not_of('#') ==
                                                  std::string_view::npos &&
                      pos + 1 + hashes <= end;
        if (!escape) {
            add(literal[pos], pos);
            ++pos;
            continue;
        }
        auto at = pos;
        pos += 1 + hashes;
        if (pos >= end) {
            return std::nullopt;
        }
        if (multiline && newline(pos)) {
            pos += newline(pos);
            line_start = true;
            continue;
        }
        char byte;
        switch (literal[pos++]) {
        case 'n':
            byte = '\n';
            break;
        case 't':
            byte = '\t';
            break;
        case 'r':
            byte = '\r';
            break;
        case '0':
            byte = '\0';
            break;
        case 'b':
            byte = '\b';
            break;
        case 'f':
            byte = '\f';
            break;
        case '\\':
            byte = '\\';
            break;
        case '"':
            byte = '"';
            break;
        default:
            return std::nullopt; // Unicode escapes and interpolations are not mapped.
        }
        add(byte, at);
    }
    return map;
}
}
