#include "yugo/json.h"
#include "yugo/support.h"
#include <charconv>
#include <cmath>
#include <cstdio>
#include <limits>

namespace yugo::json {
void Value::set_signed(int64_t value) {
    kind_ = Kind::Number;
    integral_ = true;
    integer_ = value;
    number_ = static_cast<double>(value);
}
void Value::set_unsigned(uint64_t value) {
    if (value <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
        set_signed(static_cast<int64_t>(value));
        return;
    }
    // Keep the exact decimal spelling; the value cannot round-trip as int64.
    kind_ = Kind::Number;
    unsigned_ = true;
    number_ = static_cast<double>(value);
    text_ = std::to_string(value);
}
std::optional<int64_t> Value::integer() const {
    if (kind_ != Kind::Number) {
        return {};
    }
    if (integral_) {
        return integer_;
    }
    if (unsigned_ || !std::isfinite(number_) || std::trunc(number_) != number_ ||
        number_ < -9223372036854775808.0 || number_ >= 9223372036854775808.0) {
        return {};
    }
    return static_cast<int64_t>(number_);
}
const Value* Value::find(std::string_view key) const {
    if (kind_ != Kind::Object) {
        return nullptr;
    }
    for (const auto& member : members_) {
        if (member.first == key) {
            return &member.second;
        }
    }
    return nullptr;
}
std::optional<std::string_view> Value::string_field(std::string_view key) const {
    auto value = find(key);
    if (!value || !value->is_string()) {
        return {};
    }
    return std::string_view(value->string());
}
std::optional<int64_t> Value::integer_field(std::string_view key) const {
    auto value = find(key);
    return value ? value->integer() : std::nullopt;
}
std::optional<bool> Value::bool_field(std::string_view key) const {
    auto value = find(key);
    if (!value || !value->is_bool()) {
        return {};
    }
    return value->boolean();
}
Value& Value::set(std::string key, Value value) {
    if (kind_ != Kind::Object) {
        *this = object();
    }
    for (auto& member : members_) {
        if (member.first == key) {
            member.second = std::move(value);
            return member.second;
        }
    }
    members_.emplace_back(std::move(key), std::move(value));
    return members_.back().second;
}
Value& Value::push(Value value) {
    if (kind_ != Kind::Array) {
        *this = array();
    }
    items_.push_back(std::move(value));
    return items_.back();
}
std::string Value::dump() const {
    std::string out;
    dump(out);
    return out;
}
void Value::dump(std::string& out) const {
    switch (kind_) {
    case Kind::Null:
        out += "null";
        return;
    case Kind::Bool:
        out += boolean_ ? "true" : "false";
        return;
    case Kind::Number: {
        if (unsigned_) {
            out += text_;
        } else if (integral_) {
            out += std::to_string(integer_);
        } else if (!std::isfinite(number_)) {
            out += "null"; // JSON has no spelling for infinities or NaN.
        } else {
            char buffer[32];
            auto written = std::to_chars(buffer, buffer + sizeof buffer, number_);
            out.append(buffer, written.ptr);
        }
        return;
    }
    case Kind::String:
        out += json_quote(text_);
        return;
    case Kind::Array:
        out += '[';
        for (size_t i = 0; i < items_.size(); ++i) {
            if (i) {
                out += ',';
            }
            items_[i].dump(out);
        }
        out += ']';
        return;
    case Kind::Object:
        out += '{';
        for (size_t i = 0; i < members_.size(); ++i) {
            if (i) {
                out += ',';
            }
            out += json_quote(members_[i].first);
            out += ':';
            members_[i].second.dump(out);
        }
        out += '}';
        return;
    }
}

namespace {
class Parser {
    std::string_view text_;
    const ParseLimits& limits_;
    size_t at_ = 0;
    std::string error_;
    size_t error_offset_ = 0;

    bool fail(std::string message) {
        if (error_.empty()) {
            error_ = std::move(message);
            error_offset_ = at_;
        }
        return false;
    }
    void whitespace() {
        while (at_ < text_.size() && (text_[at_] == ' ' || text_[at_] == '\t' ||
                                      text_[at_] == '\n' || text_[at_] == '\r')) {
            ++at_;
        }
    }
    bool literal(std::string_view word) {
        if (text_.substr(at_, word.size()) != word) {
            return fail("invalid literal");
        }
        at_ += word.size();
        return true;
    }
    static void append_scalar(std::string& out, uint32_t scalar) {
        if (scalar < 0x80) {
            out += static_cast<char>(scalar);
        } else if (scalar < 0x800) {
            out += static_cast<char>(0xc0 | (scalar >> 6));
            out += static_cast<char>(0x80 | (scalar & 0x3f));
        } else if (scalar < 0x10000) {
            out += static_cast<char>(0xe0 | (scalar >> 12));
            out += static_cast<char>(0x80 | ((scalar >> 6) & 0x3f));
            out += static_cast<char>(0x80 | (scalar & 0x3f));
        } else {
            out += static_cast<char>(0xf0 | (scalar >> 18));
            out += static_cast<char>(0x80 | ((scalar >> 12) & 0x3f));
            out += static_cast<char>(0x80 | ((scalar >> 6) & 0x3f));
            out += static_cast<char>(0x80 | (scalar & 0x3f));
        }
    }
    std::optional<uint32_t> hex4() {
        if (at_ + 4 > text_.size()) {
            fail("truncated unicode escape");
            return {};
        }
        uint32_t result = 0;
        for (int i = 0; i < 4; ++i) {
            char c = text_[at_++];
            result <<= 4;
            if (c >= '0' && c <= '9') {
                result |= c - '0';
            } else if (c >= 'a' && c <= 'f') {
                result |= c - 'a' + 10;
            } else if (c >= 'A' && c <= 'F') {
                result |= c - 'A' + 10;
            } else {
                fail("invalid unicode escape");
                return {};
            }
        }
        return result;
    }
    bool string(std::string& out) {
        ++at_;
        while (at_ < text_.size()) {
            unsigned char c = text_[at_];
            if (c == '"') {
                ++at_;
                return true;
            }
            if (c < 0x20) {
                return fail("control character in string");
            }
            if (c == '\\') {
                if (++at_ >= text_.size()) {
                    break;
                }
                char escape = text_[at_++];
                switch (escape) {
                case '"':
                case '\\':
                case '/':
                    out += escape;
                    break;
                case 'b':
                    out += '\b';
                    break;
                case 'f':
                    out += '\f';
                    break;
                case 'n':
                    out += '\n';
                    break;
                case 'r':
                    out += '\r';
                    break;
                case 't':
                    out += '\t';
                    break;
                case 'u': {
                    auto first = hex4();
                    if (!first) {
                        return false;
                    }
                    uint32_t scalar = *first;
                    if (scalar >= 0xd800 && scalar <= 0xdbff) {
                        if (text_.substr(at_, 2) != "\\u") {
                            return fail("unpaired surrogate escape");
                        }
                        at_ += 2;
                        auto second = hex4();
                        if (!second) {
                            return false;
                        }
                        if (*second < 0xdc00 || *second > 0xdfff) {
                            return fail("unpaired surrogate escape");
                        }
                        scalar = 0x10000 + ((scalar - 0xd800) << 10) + (*second - 0xdc00);
                    } else if (scalar >= 0xdc00 && scalar <= 0xdfff) {
                        return fail("unpaired surrogate escape");
                    }
                    append_scalar(out, scalar);
                    break;
                }
                default:
                    return fail("invalid escape");
                }
                continue;
            }
            auto length = utf8_length(text_, at_);
            if (!length) {
                return fail("invalid UTF-8 in string");
            }
            out.append(text_.substr(at_, length));
            at_ += length;
        }
        return fail("unterminated string");
    }
    bool number(Value& out) {
        auto start = at_;
        if (at_ < text_.size() && text_[at_] == '-') {
            ++at_;
        }
        auto digits = [&] {
            auto first = at_;
            while (at_ < text_.size() && text_[at_] >= '0' && text_[at_] <= '9') {
                ++at_;
            }
            return at_ - first;
        };
        auto integer_start = at_;
        if (!digits()) {
            return fail("invalid number");
        }
        if (text_[integer_start] == '0' && at_ - integer_start > 1) {
            return fail("leading zero in number");
        }
        bool integral = true;
        if (at_ < text_.size() && text_[at_] == '.') {
            ++at_;
            integral = false;
            if (!digits()) {
                return fail("invalid number fraction");
            }
        }
        if (at_ < text_.size() && (text_[at_] == 'e' || text_[at_] == 'E')) {
            ++at_;
            integral = false;
            if (at_ < text_.size() && (text_[at_] == '+' || text_[at_] == '-')) {
                ++at_;
            }
            if (!digits()) {
                return fail("invalid number exponent");
            }
        }
        auto spelling = text_.substr(start, at_ - start);
        if (integral) {
            int64_t value = 0;
            auto parsed =
                std::from_chars(spelling.data(), spelling.data() + spelling.size(), value);
            if (parsed.ec == std::errc{} && parsed.ptr == spelling.data() + spelling.size()) {
                out = Value(value);
                return true;
            }
            uint64_t large = 0;
            parsed = std::from_chars(spelling.data(), spelling.data() + spelling.size(), large);
            if (parsed.ec == std::errc{} && parsed.ptr == spelling.data() + spelling.size()) {
                out = Value(large);
                return true;
            }
        }
        double value = 0;
        auto parsed = std::from_chars(spelling.data(), spelling.data() + spelling.size(), value);
        if (parsed.ec != std::errc{} || parsed.ptr != spelling.data() + spelling.size()) {
            return fail("number out of range");
        }
        out = Value(value);
        return true;
    }
    bool value(Value& out, unsigned depth) {
        if (depth > limits_.depth) {
            return fail("nesting exceeds " + std::to_string(limits_.depth) + " levels");
        }
        whitespace();
        if (at_ >= text_.size()) {
            return fail("unexpected end of input");
        }
        char c = text_[at_];
        if (c == '{') {
            ++at_;
            out = Value::object();
            whitespace();
            if (at_ < text_.size() && text_[at_] == '}') {
                ++at_;
                return true;
            }
            while (true) {
                whitespace();
                if (at_ >= text_.size() || text_[at_] != '"') {
                    return fail("expected member name");
                }
                std::string key;
                if (!string(key)) {
                    return false;
                }
                whitespace();
                if (at_ >= text_.size() || text_[at_] != ':') {
                    return fail("expected ':'");
                }
                ++at_;
                Value member;
                if (!value(member, depth + 1)) {
                    return false;
                }
                out.set(std::move(key), std::move(member));
                whitespace();
                if (at_ < text_.size() && text_[at_] == ',') {
                    ++at_;
                    continue;
                }
                if (at_ < text_.size() && text_[at_] == '}') {
                    ++at_;
                    return true;
                }
                return fail("expected ',' or '}'");
            }
        }
        if (c == '[') {
            ++at_;
            out = Value::array();
            whitespace();
            if (at_ < text_.size() && text_[at_] == ']') {
                ++at_;
                return true;
            }
            while (true) {
                Value item;
                if (!value(item, depth + 1)) {
                    return false;
                }
                out.push(std::move(item));
                whitespace();
                if (at_ < text_.size() && text_[at_] == ',') {
                    ++at_;
                    continue;
                }
                if (at_ < text_.size() && text_[at_] == ']') {
                    ++at_;
                    return true;
                }
                return fail("expected ',' or ']'");
            }
        }
        if (c == '"') {
            std::string text;
            if (!string(text)) {
                return false;
            }
            out = Value(std::move(text));
            return true;
        }
        if (c == 't') {
            out = Value(true);
            return literal("true");
        }
        if (c == 'f') {
            out = Value(false);
            return literal("false");
        }
        if (c == 'n') {
            out = Value();
            return literal("null");
        }
        if (c == '-' || (c >= '0' && c <= '9')) {
            return number(out);
        }
        return fail("unexpected character");
    }

  public:
    Parser(std::string_view text, const ParseLimits& limits) : text_(text), limits_(limits) {}
    ParseResult run() {
        ParseResult result;
        if (text_.size() > limits_.bytes) {
            result.error = "document exceeds " + std::to_string(limits_.bytes) + " bytes";
            return result;
        }
        Value document;
        if (value(document, 1)) {
            whitespace();
            if (at_ == text_.size()) {
                result.value = std::move(document);
                return result;
            }
            fail("trailing characters after document");
        }
        result.error = error_;
        result.offset = error_offset_;
        return result;
    }
};
}
ParseResult parse(std::string_view text, const ParseLimits& limits) {
    return Parser(text, limits).run();
}
}
