#include "yugo/toml.h"

#include <algorithm>
#include <limits>

namespace yugo::toml {
namespace {
bool bare_key_char(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' ||
           c == '-';
}
bool digit(char c) {
    return c >= '0' && c <= '9';
}
struct LineError {};
struct Stop {};
struct KeyPart {
    std::string text;
    uint32_t begin = 0, end = 0;
};
void encode_utf8(uint32_t scalar, std::string& out) {
    if (scalar < 0x80) {
        out += char(scalar);
    } else if (scalar < 0x800) {
        out += char(0xC0 | (scalar >> 6));
        out += char(0x80 | (scalar & 0x3F));
    } else if (scalar < 0x10000) {
        out += char(0xE0 | (scalar >> 12));
        out += char(0x80 | ((scalar >> 6) & 0x3F));
        out += char(0x80 | (scalar & 0x3F));
    } else {
        out += char(0xF0 | (scalar >> 18));
        out += char(0x80 | ((scalar >> 12) & 0x3F));
        out += char(0x80 | ((scalar >> 6) & 0x3F));
        out += char(0x80 | (scalar & 0x3F));
    }
}
}

const Entry* Document::find(ValueId table, std::string_view key) const {
    const auto& value = values_[table.value];
    if (auto index = index_of_[table.value]) {
        const auto& map = indexes_[index - 1];
        auto found = map.find(std::string(key));
        return found == map.end() ? nullptr : &value.entries[found->second];
    }
    for (const auto& entry : value.entries) {
        if (entry.key == key) {
            return &entry;
        }
    }
    return nullptr;
}
const Value* Document::get(ValueId table, std::string_view key, Kind kind) const {
    auto entry = find(table, key);
    if (!entry || values_[entry->value.value].kind != kind) {
        return nullptr;
    }
    return &values_[entry->value.value];
}
ValueId Document::table(std::initializer_list<std::string_view> path) const {
    auto current = root();
    for (auto key : path) {
        auto entry = find(current, key);
        if (!entry || values_[entry->value.value].kind != Kind::Table) {
            return {};
        }
        current = entry->value;
    }
    return current;
}
ValueId Document::add(Value value) {
    values_.push_back(std::move(value));
    index_of_.push_back(0);
    return ValueId{static_cast<uint32_t>(values_.size() - 1)};
}
void Document::insert(ValueId table, Entry entry) {
    auto& entries = values_[table.value].entries;
    entries.push_back(std::move(entry));
    auto& index = index_of_[table.value];
    if (!index && entries.size() > 16) {
        indexes_.emplace_back();
        index = static_cast<uint32_t>(indexes_.size());
        for (uint32_t i = 0; i + 1 < entries.size(); ++i) {
            indexes_.back().emplace(entries[i].key, i);
        }
    }
    if (index) {
        indexes_[index - 1].emplace(entries.back().key, uint32_t(entries.size() - 1));
    }
}

class Parser {
  public:
    Parser(const Sources& sources, FileId file, Diagnostics& diagnostics, const Limits& limits,
           Document& document)
        : text_(sources.file(file).text), file_(file), diagnostics_(diagnostics), limits_(limits),
          document_(document) {}

    void run() {
        document_.file_ = file_;
        Value root;
        root.origin = Origin::Root;
        root.span = {file_, 0, 0};
        current_ = document_.add(std::move(root));
        try {
            if (text_.size() > limits_.bytes) {
                fail("E0504", 0, 0,
                     "the file is larger than " + std::to_string(limits_.bytes) + " bytes");
            }
            validate_utf8();
            if (text_.starts_with("\xEF\xBB\xBF")) {
                position_ = 3;
            }
            while (position_ < text_.size() && !diagnostics_.full()) {
                line();
            }
        } catch (const Stop&) {
        }
    }

  private:
    void report(std::string code, uint32_t begin, uint32_t end, std::string message,
                std::vector<Label> labels = {}, std::vector<std::string> notes = {}) {
        diagnostics_.emit({Severity::Error,
                           std::move(code),
                           std::move(message),
                           {file_, begin, std::max(end, begin)},
                           std::move(labels),
                           std::move(notes),
                           {}});
    }
    [[noreturn]] void error(std::string code, uint32_t begin, uint32_t end, std::string message,
                            std::vector<Label> labels = {}, std::vector<std::string> notes = {}) {
        report(std::move(code), begin, end, std::move(message), std::move(labels),
               std::move(notes));
        throw LineError{};
    }
    [[noreturn]] void fail(std::string code, uint32_t begin, uint32_t end, std::string message) {
        report(std::move(code), begin, end, std::move(message));
        throw Stop{};
    }
    uint32_t here_end() const {
        return position_ < text_.size()
                   ? uint32_t(position_ + std::max(1u, utf8_length(text_, position_)))
                   : uint32_t(position_);
    }
    std::string describe_here() const {
        if (position_ >= text_.size()) {
            return "the end of the file";
        }
        char c = text_[position_];
        if (c == '\n' || c == '\r') {
            return "the end of the line";
        }
        return "'" + std::string(text_.substr(position_, here_end() - position_)) + "'";
    }

    void validate_utf8() {
        for (size_t at = 0; at < text_.size();) {
            auto length = utf8_length(text_, at);
            if (!length) {
                fail("E0503", uint32_t(at), uint32_t(at + 1), "the file is not valid UTF-8");
            }
            at += length;
        }
    }

    char peek(size_t ahead = 0) const {
        return position_ + ahead < text_.size() ? text_[position_ + ahead] : '\0';
    }
    bool at_end() const {
        return position_ >= text_.size();
    }
    void skip_spaces() {
        while (peek() == ' ' || peek() == '\t') {
            ++position_;
        }
    }
    bool at_newline() const {
        return peek() == '\n' || (peek() == '\r' && peek(1) == '\n');
    }
    void comment() {
        while (!at_end() && peek() != '\n') {
            auto c = static_cast<unsigned char>(peek());
            if (c == '\r' && peek(1) == '\n') {
                break;
            }
            if ((c < 0x20 && c != '\t') || c == 0x7F) {
                error("E0500", uint32_t(position_), uint32_t(position_ + 1),
                      "control characters are not allowed in comments");
            }
            ++position_;
        }
    }
    void end_of_line(std::string_view after) {
        skip_spaces();
        if (peek() == '#') {
            comment();
        }
        if (at_end()) {
            return;
        }
        if (peek() == '\n') {
            ++position_;
            return;
        }
        if (peek() == '\r' && peek(1) == '\n') {
            position_ += 2;
            return;
        }
        error("E0500", uint32_t(position_), here_end(),
              "expected the end of the line after " + std::string(after) + ", found " +
                  describe_here());
    }
    void skip_blank() {
        while (true) {
            skip_spaces();
            if (peek() == '#') {
                comment();
            } else if (at_newline()) {
                position_ += peek() == '\r' ? 2 : 1;
            } else {
                return;
            }
        }
    }
    void recover() {
        // Brackets opened before the error count, so a mistake inside a multi-line array
        // skips the rest of the array.
        int depth = int(nesting_);
        nesting_ = 0;
        while (!at_end()) {
            char c = peek();
            if (c == '"' || c == '\'') {
                ++position_;
                while (!at_end() && peek() != c && peek() != '\n') {
                    position_ += c == '"' && peek() == '\\' && peek(1) != '\n' ? 2 : 1;
                }
                if (peek() == c) {
                    ++position_;
                }
                continue;
            }
            if (c == '#') {
                while (!at_end() && peek() != '\n') {
                    ++position_;
                }
                continue;
            }
            if (c == '[' || c == '{') {
                ++depth;
            } else if ((c == ']' || c == '}') && depth > 0) {
                --depth;
            } else if (c == '\n' && depth <= 0) {
                ++position_;
                return;
            }
            ++position_;
        }
    }

    void line() {
        skip_spaces();
        if (peek() == '#') {
            try {
                comment();
            } catch (const LineError&) {
                recover();
                return;
            }
        }
        if (at_end()) {
            return;
        }
        if (peek() == '\n') {
            ++position_;
            return;
        }
        if (peek() == '\r') {
            if (peek(1) == '\n') {
                position_ += 2;
                return;
            }
            report("E0500", uint32_t(position_), uint32_t(position_ + 1),
                   "a carriage return must be followed by a newline");
            ++position_;
            return;
        }
        try {
            if (peek() == '[') {
                header();
            } else {
                key_value();
            }
        } catch (const LineError&) {
            recover();
        }
    }

    std::vector<KeyPart> key() {
        std::vector<KeyPart> parts;
        while (true) {
            skip_spaces();
            parts.push_back(simple_key());
            if (parts.size() > limits_.depth) {
                fail("E0504", parts.back().begin, parts.back().end,
                     "a key has more than " + std::to_string(limits_.depth) + " segments");
            }
            skip_spaces();
            if (peek() != '.') {
                return parts;
            }
            ++position_;
        }
    }
    KeyPart simple_key() {
        KeyPart part;
        part.begin = uint32_t(position_);
        if (peek() == '"' || peek() == '\'') {
            if (peek(1) == peek() && peek(2) == peek()) {
                error("E0500", uint32_t(position_), uint32_t(position_ + 3),
                      "a key cannot be a multi-line string");
            }
            part.text = peek() == '"' ? basic_string() : literal_string();
        } else if (bare_key_char(peek())) {
            while (bare_key_char(peek())) {
                ++position_;
            }
            part.text = std::string(text_.substr(part.begin, position_ - part.begin));
        } else {
            error("E0500", uint32_t(position_), here_end(),
                  "expected a key, found " + describe_here(), {},
                  {"bare keys use letters, digits, '_' and '-'; quote other keys"});
        }
        part.end = uint32_t(position_);
        return part;
    }

    void header() {
        auto start = uint32_t(position_);
        ++position_;
        bool array = peek() == '[';
        if (array) {
            ++position_;
        }
        auto parts = key();
        if (peek() != ']' || (array && peek(1) != ']')) {
            error("E0500", uint32_t(position_), here_end(),
                  std::string("expected '") + (array ? "]]" : "]") +
                      "' to close the header, found " + describe_here());
        }
        position_ += array ? 2 : 1;
        auto span_end = uint32_t(position_);
        SourceSpan span{file_, start, span_end};
        auto table = document_.root();
        std::string path;
        for (size_t i = 0; i + 1 < parts.size(); ++i) {
            table = descend_for_header(table, parts[i], span, path);
        }
        const auto& last = parts.back();
        path += (path.empty() ? "" : ".") + key_text(last.text);
        auto entry = document_.find(table, last.text);
        ValueId defined;
        if (array) {
            if (!entry) {
                Value list;
                list.kind = Kind::Array;
                list.array_of_tables = true;
                list.span = span;
                auto id = add(std::move(list));
                document_.insert(table, {last.text, {file_, last.begin, last.end}, id});
                entry = document_.find(table, last.text);
            }
            auto& list = value(entry->value);
            if (list.kind != Kind::Array || !list.array_of_tables) {
                redefinition(entry, span, "[[" + path + "]]", path);
            }
            Value element;
            element.origin = Origin::Header;
            element.span = span;
            defined = add(std::move(element));
            value(entry->value).items.push_back(defined);
        } else if (!entry) {
            Value created;
            created.origin = Origin::Header;
            created.span = span;
            defined = add(std::move(created));
            document_.insert(table, {last.text, {file_, last.begin, last.end}, defined});
        } else {
            auto& existing = value(entry->value);
            if (existing.kind != Kind::Table || existing.origin != Origin::Implicit) {
                redefinition(entry, span, "[" + path + "]", path);
            }
            existing.origin = Origin::Header;
            existing.span = span;
            defined = entry->value;
        }
        current_ = defined;
        ++section_;
        end_of_line("a table header");
        value(current_).end = uint32_t(position_);
    }
    ValueId descend_for_header(ValueId table, const KeyPart& part, SourceSpan header,
                               std::string& path) {
        path += (path.empty() ? "" : ".") + key_text(part.text);
        auto entry = document_.find(table, part.text);
        if (!entry) {
            Value created;
            created.origin = Origin::Implicit;
            created.span = {file_, part.begin, part.end};
            auto id = add(std::move(created));
            document_.insert(table, {part.text, {file_, part.begin, part.end}, id});
            return id;
        }
        const auto& existing = value(entry->value);
        if (existing.kind == Kind::Table && existing.origin != Origin::Inline) {
            return entry->value;
        }
        if (existing.kind == Kind::Array && existing.array_of_tables) {
            return existing.items.back();
        }
        Label first{entry->key_span, "'" + path + "' is defined here"};
        if (existing.kind == Kind::Table) {
            error("E0502", header.begin, header.end,
                  "cannot add to '" + path + "': it is an inline table", {first},
                  {"an inline table is complete where it is written; move its keys into a [" +
                   path + "] section instead"});
        }
        error("E0502", header.begin, header.end,
              "cannot add to '" + path + "': it is " + kind_name(existing) + ", not a table",
              {first});
    }
    [[noreturn]] void redefinition(const Entry* entry, SourceSpan header, std::string written,
                                   const std::string& path) {
        const auto& existing = value(entry->value);
        Label first{existing.kind == Kind::Table && existing.origin == Origin::Header
                        ? existing.span
                        : entry->key_span,
                    "first defined here"};
        std::string message;
        std::vector<std::string> notes;
        if (existing.kind == Kind::Array && existing.array_of_tables) {
            message = "'" + path + "' is an array of tables";
            notes.push_back("add another element with [[" + path + "]]");
        } else if (existing.kind == Kind::Table && existing.origin == Origin::Header) {
            message = "table " + written + " is defined more than once";
            notes.push_back("put all of its keys in one section");
        } else if (existing.kind == Kind::Table && existing.origin == Origin::Dotted) {
            message = "table " + written + " was already defined with dotted keys";
            notes.push_back("use either a [" + path + "] section or dotted keys, not both");
        } else if (existing.kind == Kind::Table && existing.origin == Origin::Inline) {
            message = "table " + written + " was already defined as an inline table";
        } else {
            message = "'" + path + "' already has a value";
        }
        error("E0502", header.begin, header.end, message, {first}, notes);
    }

    void key_value() {
        auto parts = key();
        if (peek() != '=') {
            error("E0500", uint32_t(position_), here_end(),
                  "expected '=' after the key, found " + describe_here());
        }
        ++position_;
        skip_spaces();
        auto id = parse_value(1);
        assign(current_, parts, id, section_);
        end_of_line("a value");
        auto& table = value(current_);
        if (table.origin == Origin::Header || table.origin == Origin::Root) {
            table.end = uint32_t(position_);
        }
    }
    void assign(ValueId table, const std::vector<KeyPart>& parts, ValueId id, uint32_t section) {
        std::string path;
        for (size_t i = 0; i + 1 < parts.size(); ++i) {
            const auto& part = parts[i];
            path += (path.empty() ? "" : ".") + key_text(part.text);
            auto entry = document_.find(table, part.text);
            if (!entry) {
                Value created;
                created.origin = Origin::Dotted;
                created.section = section;
                created.span = {file_, part.begin, part.end};
                auto created_id = add(std::move(created));
                document_.insert(table, {part.text, {file_, part.begin, part.end}, created_id});
                table = created_id;
                continue;
            }
            const auto& existing = value(entry->value);
            if (existing.kind == Kind::Table && existing.origin == Origin::Dotted &&
                existing.section == section) {
                table = entry->value;
                continue;
            }
            Label first{existing.kind == Kind::Table && existing.origin == Origin::Header
                            ? existing.span
                            : entry->key_span,
                        "'" + path + "' is defined here"};
            if (existing.kind != Kind::Table) {
                error("E0502", part.begin, part.end,
                      "'" + path + "' already has a value and cannot hold keys", {first});
            }
            std::string how = existing.origin == Origin::Inline   ? "an inline table"
                              : existing.origin == Origin::Dotted ? "dotted keys in another section"
                                                                  : "a [header]";
            error("E0502", part.begin, part.end,
                  "cannot add keys to '" + path + "' with dotted keys: it is defined by " + how,
                  {first}, {"write the key in the section that defines '" + path + "'"});
        }
        const auto& last = parts.back();
        path += (path.empty() ? "" : ".") + key_text(last.text);
        if (auto entry = document_.find(table, last.text)) {
            error("E0502", last.begin, last.end, "duplicate key '" + path + "'",
                  {{entry->key_span, "first defined here"}});
        }
        document_.insert(table, {last.text, {file_, last.begin, last.end}, id});
    }

    ValueId parse_value(unsigned depth) {
        auto start = uint32_t(position_);
        char c = peek();
        if (c == '"' || c == '\'') {
            if (peek(1) == c && peek(2) == c) {
                error("E0501", start, start + 3,
                      "multi-line strings are not supported in yugo.toml", {},
                      {"write the string on one line, using \\n for line breaks"});
            }
            Value string;
            string.kind = Kind::String;
            string.string = c == '"' ? basic_string() : literal_string();
            string.span = {file_, start, uint32_t(position_)};
            return add(std::move(string));
        }
        if (c == '[') {
            return array(depth);
        }
        if (c == '{') {
            return inline_table(depth);
        }
        auto token_end = position_;
        while (token_end < text_.size() &&
               std::string_view(" \t\r\n,]}#").find(text_[token_end]) == std::string_view::npos) {
            ++token_end;
        }
        auto token = text_.substr(position_, token_end - position_);
        if (token == "true" || token == "false") {
            Value boolean;
            boolean.kind = Kind::Boolean;
            boolean.boolean = token == "true";
            boolean.span = {file_, start, uint32_t(token_end)};
            position_ = token_end;
            return add(std::move(boolean));
        }
        if (token.empty() ||
            !(digit(c) || c == '+' || c == '-' || token == "inf" || token == "nan")) {
            error("E0500", start, token.empty() ? here_end() : uint32_t(token_end),
                  "expected a value, found " +
                      (token.empty() ? describe_here() : "'" + std::string(token) + "'"),
                  {},
                  {"values are strings (\"...\"), integers, true/false, arrays ([...]) and "
                   "inline tables ({...})"});
        }
        return integer(token, start);
    }

    ValueId integer(std::string_view token, uint32_t start) {
        auto end = uint32_t(start + token.size());
        auto unsigned_part = token;
        bool negative = false;
        if (!unsigned_part.empty() && (unsigned_part[0] == '+' || unsigned_part[0] == '-')) {
            negative = unsigned_part[0] == '-';
            unsigned_part.remove_prefix(1);
        }
        bool date = token.size() >= 5 && digit(token[0]) && digit(token[1]) && digit(token[2]) &&
                    digit(token[3]) && token[4] == '-';
        if (date || token.find(':') != std::string_view::npos) {
            error("E0501", start, end, "dates and times are not supported in yugo.toml", {},
                  {"write the date as a string"});
        }
        if (unsigned_part.starts_with("0x") || unsigned_part.starts_with("0o") ||
            unsigned_part.starts_with("0b")) {
            error("E0501", start, end,
                  "hexadecimal, octal and binary integers are not supported in yugo.toml", {},
                  {"write the integer in decimal"});
        }
        if (unsigned_part == "inf" || unsigned_part == "nan" ||
            token.find_first_of(".eE") != std::string_view::npos) {
            error("E0501", start, end, "floating-point values are not supported in yugo.toml", {},
                  {"versions are strings: write \"1.4\", not 1.4"});
        }
        uint64_t magnitude = 0;
        bool previous_digit = false;
        for (size_t i = 0; i < unsigned_part.size(); ++i) {
            char c = unsigned_part[i];
            if (c == '_' && previous_digit && i + 1 < unsigned_part.size() &&
                digit(unsigned_part[i + 1])) {
                previous_digit = false;
                continue;
            }
            if (!digit(c)) {
                error("E0500", start, end, "'" + std::string(token) + "' is not a valid integer");
            }
            previous_digit = true;
            uint64_t limit = negative ? uint64_t(std::numeric_limits<int64_t>::max()) + 1
                                      : uint64_t(std::numeric_limits<int64_t>::max());
            if (magnitude > (limit - uint64_t(c - '0')) / 10) {
                error("E0500", start, end,
                      "integer '" + std::string(token) + "' does not fit in 64 bits");
            }
            magnitude = magnitude * 10 + uint64_t(c - '0');
        }
        if (unsigned_part.empty()) {
            error("E0500", start, end, "'" + std::string(token) + "' is not a valid integer");
        }
        if (unsigned_part.size() > 1 && unsigned_part[0] == '0') {
            error("E0500", start, end, "leading zeros are not allowed in integers");
        }
        Value number;
        number.kind = Kind::Integer;
        number.integer = negative ? int64_t(0 - magnitude) : int64_t(magnitude);
        number.span = {file_, start, end};
        position_ = start + token.size();
        return add(std::move(number));
    }

    std::string basic_string() {
        auto start = uint32_t(position_);
        ++position_;
        std::string result;
        while (true) {
            if (at_end() || at_newline() || peek() == '\r') {
                error("E0503", start, uint32_t(position_), "unterminated string", {},
                      {"strings end on the line where they start"});
            }
            auto c = static_cast<unsigned char>(peek());
            if (c == '"') {
                ++position_;
                return result;
            }
            if (c == '\\') {
                escape(result);
                continue;
            }
            if ((c < 0x20 && c != '\t') || c == 0x7F) {
                error("E0503", uint32_t(position_), uint32_t(position_ + 1),
                      "control characters must be escaped in strings");
            }
            result += char(c);
            ++position_;
        }
    }
    void escape(std::string& out) {
        auto start = uint32_t(position_);
        char kind = peek(1);
        position_ += 2;
        switch (kind) {
        case 'b':
            out += '\b';
            return;
        case 't':
            out += '\t';
            return;
        case 'n':
            out += '\n';
            return;
        case 'f':
            out += '\f';
            return;
        case 'r':
            out += '\r';
            return;
        case '"':
            out += '"';
            return;
        case '\\':
            out += '\\';
            return;
        case 'u':
        case 'U': {
            size_t digits = kind == 'u' ? 4 : 8;
            uint32_t scalar = 0;
            for (size_t i = 0; i < digits; ++i) {
                char h = peek();
                int nibble = digit(h)                 ? h - '0'
                             : (h >= 'a' && h <= 'f') ? h - 'a' + 10
                             : (h >= 'A' && h <= 'F') ? h - 'A' + 10
                                                      : -1;
                if (nibble < 0) {
                    error("E0503", start, uint32_t(position_),
                          std::string("\\") + kind + " needs " + std::to_string(digits) +
                              " hexadecimal digits");
                }
                scalar = scalar * 16 + uint32_t(nibble);
                ++position_;
            }
            if (scalar > 0x10FFFF || (scalar >= 0xD800 && scalar <= 0xDFFF)) {
                error("E0503", start, uint32_t(position_), "escape is not a Unicode scalar value");
            }
            encode_utf8(scalar, out);
            return;
        }
        default:
            position_ = start + 1;
            error("E0503", start, here_end(), "unknown escape sequence", {},
                  {"TOML strings support \\b \\t \\n \\f \\r \\\" \\\\ \\uXXXX and \\UXXXXXXXX; "
                   "use a literal string ('...') to keep backslashes"});
        }
    }
    std::string literal_string() {
        auto start = uint32_t(position_);
        ++position_;
        auto begin = position_;
        while (true) {
            if (at_end() || at_newline() || peek() == '\r') {
                error("E0503", start, uint32_t(position_), "unterminated string", {},
                      {"strings end on the line where they start"});
            }
            auto c = static_cast<unsigned char>(peek());
            if (c == '\'') {
                auto result = std::string(text_.substr(begin, position_ - begin));
                ++position_;
                return result;
            }
            if ((c < 0x20 && c != '\t') || c == 0x7F) {
                error("E0503", uint32_t(position_), uint32_t(position_ + 1),
                      "control characters are not allowed in literal strings");
            }
            ++position_;
        }
    }

    ValueId array(unsigned depth) {
        auto start = uint32_t(position_);
        nest(depth, start);
        ++position_;
        ++nesting_;
        std::vector<ValueId> items;
        while (true) {
            skip_blank();
            if (peek() == ']') {
                break;
            }
            if (at_end()) {
                error("E0500", start, start + 1, "unterminated array");
            }
            items.push_back(parse_value(depth + 1));
            skip_blank();
            if (at_end()) {
                error("E0500", start, start + 1, "unterminated array");
            }
            if (peek() == ',') {
                ++position_;
                continue;
            }
            if (peek() != ']') {
                error("E0500", uint32_t(position_), here_end(),
                      "expected ',' or ']' in the array, found " + describe_here());
            }
        }
        ++position_;
        --nesting_;
        Value list;
        list.kind = Kind::Array;
        list.items = std::move(items);
        list.span = {file_, start, uint32_t(position_)};
        return add(std::move(list));
    }

    ValueId inline_table(unsigned depth) {
        auto start = uint32_t(position_);
        nest(depth, start);
        ++position_;
        ++nesting_;
        Value created;
        created.origin = Origin::Dotted;
        auto section = ++inline_sections_;
        created.section = section;
        auto table = add(std::move(created));
        auto newline = [&] {
            if (at_newline() || peek() == '\r') {
                error("E0500", uint32_t(position_), here_end(),
                      "inline tables must be written on one line", {},
                      {"use a [section] for longer tables"});
            }
        };
        skip_spaces();
        newline();
        if (peek() == '}') {
            ++position_;
        } else {
            while (true) {
                auto parts = key();
                if (peek() != '=') {
                    error("E0500", uint32_t(position_), here_end(),
                          "expected '=' after the key, found " + describe_here());
                }
                ++position_;
                skip_spaces();
                auto id = parse_value(depth + 1);
                assign(table, parts, id, section);
                skip_spaces();
                newline();
                if (peek() == ',') {
                    ++position_;
                    skip_spaces();
                    newline();
                    if (peek() == '}') {
                        error("E0500", uint32_t(position_), here_end(),
                              "trailing commas are not allowed in inline tables");
                    }
                    continue;
                }
                if (peek() == '}') {
                    ++position_;
                    break;
                }
                error("E0500", uint32_t(position_), here_end(),
                      "expected ',' or '}' in the inline table, found " + describe_here());
            }
        }
        --nesting_;
        auto& result = value(table);
        result.origin = Origin::Inline;
        result.span = {file_, start, uint32_t(position_)};
        return table;
    }
    void nest(unsigned depth, uint32_t at) {
        if (depth > limits_.depth) {
            fail("E0504", at, at + 1,
                 "values are nested more than " + std::to_string(limits_.depth) + " levels deep");
        }
    }

    ValueId add(Value value) {
        if (document_.size() >= limits_.values) {
            fail("E0504", value.span.begin, value.span.end,
                 "the file has more than " + std::to_string(limits_.values) + " values");
        }
        return document_.add(std::move(value));
    }
    Value& value(ValueId id) {
        return document_.values_[id.value];
    }
    static std::string kind_name(const Value& value) {
        switch (value.kind) {
        case Kind::String:
            return "a string";
        case Kind::Integer:
            return "an integer";
        case Kind::Boolean:
            return "a boolean";
        case Kind::Array:
            return "an array";
        case Kind::Table:
            return "a table";
        }
        return "a value";
    }

    std::string_view text_;
    FileId file_;
    Diagnostics& diagnostics_;
    const Limits& limits_;
    Document& document_;
    size_t position_ = 0;
    unsigned nesting_ = 0;
    ValueId current_;
    uint32_t section_ = 1;
    // Inline tables get section numbers far from header sections, so their dotted keys
    // only extend their own tables.
    uint32_t inline_sections_ = 1u << 31;
};

Document parse(const Sources& sources, FileId file, Diagnostics& diagnostics,
               const Limits& limits) {
    Document document;
    Parser(sources, file, diagnostics, limits, document).run();
    return document;
}

std::string quoted(std::string_view text) {
    std::string result = "\"";
    for (size_t i = 0; i < text.size(); ++i) {
        auto c = static_cast<unsigned char>(text[i]);
        switch (c) {
        case '"':
            result += "\\\"";
            break;
        case '\\':
            result += "\\\\";
            break;
        case '\n':
            result += "\\n";
            break;
        case '\t':
            result += "\\t";
            break;
        case '\r':
            result += "\\r";
            break;
        default:
            if (c < 0x20 || c == 0x7F) {
                constexpr char hex[] = "0123456789ABCDEF";
                result += "\\u00";
                result += hex[c >> 4];
                result += hex[c & 15];
            } else {
                result += char(c);
            }
        }
    }
    return result + "\"";
}
std::string key_text(std::string_view key) {
    if (!key.empty() && std::all_of(key.begin(), key.end(), bare_key_char)) {
        return std::string(key);
    }
    return toml::quoted(key);
}
void Writer::comment(std::string_view text) {
    text_ += "# ";
    text_ += text;
    text_ += '\n';
}
void Writer::open_header(std::string_view open, std::initializer_list<std::string_view> path,
                         std::string_view close) {
    if (!text_.empty() && !text_.ends_with("\n\n")) {
        text_ += '\n';
    }
    text_ += open;
    bool first = true;
    for (auto part : path) {
        if (!first) {
            text_ += '.';
        }
        first = false;
        text_ += key_text(part);
    }
    text_ += close;
    text_ += '\n';
}
void Writer::header(std::initializer_list<std::string_view> path) {
    open_header("[", path, "]");
}
void Writer::array_header(std::initializer_list<std::string_view> path) {
    open_header("[[", path, "]]");
}
void Writer::raw(std::string_view key, std::string_view value_text) {
    text_ += key_text(key);
    text_ += " = ";
    text_ += value_text;
    text_ += '\n';
}
void Writer::string(std::string_view key, std::string_view value) {
    raw(key, toml::quoted(value));
}
void Writer::integer(std::string_view key, int64_t value) {
    raw(key, std::to_string(value));
}
void Writer::boolean(std::string_view key, bool value) {
    raw(key, value ? "true" : "false");
}
void Writer::strings(std::string_view key, const std::vector<std::string>& values) {
    std::string text = "[";
    for (size_t i = 0; i < values.size(); ++i) {
        text += (i ? ", " : "") + toml::quoted(values[i]);
    }
    raw(key, text + "]");
}
void Writer::inline_strings(std::string_view key,
                            const std::vector<std::pair<std::string, std::string>>& values) {
    std::string text = "{";
    for (size_t i = 0; i < values.size(); ++i) {
        text +=
            (i ? ", " : " ") + key_text(values[i].first) + " = " + toml::quoted(values[i].second);
    }
    raw(key, text + (values.empty() ? "}" : " }"));
}

std::optional<std::string> apply_edits(std::string_view text, std::vector<TextEdit> edits) {
    std::sort(edits.begin(), edits.end(), [](const TextEdit& a, const TextEdit& b) {
        return a.begin != b.begin ? a.begin < b.begin : a.end < b.end;
    });
    std::string result;
    size_t at = 0;
    for (const auto& edit : edits) {
        if (edit.begin < at || edit.end < edit.begin || edit.end > text.size()) {
            return std::nullopt;
        }
        result.append(text.substr(at, edit.begin - at));
        result += edit.replacement;
        at = edit.end;
    }
    result.append(text.substr(at));
    return result;
}
TextEdit replace_value(const Document& document, ValueId value, std::string value_text) {
    const auto& span = document[value].span;
    return {span.begin, span.end, std::move(value_text)};
}
std::optional<TextEdit> add_entry(const Document& document, std::string_view text,
                                  const std::vector<std::string>& path, std::string_view key,
                                  std::string_view value_text, std::string& error) {
    auto table = document.root();
    std::string written;
    for (const auto& part : path) {
        written += (written.empty() ? "" : ".") + key_text(part);
        auto entry = document.find(table, part);
        if (!entry) {
            table = {};
            break;
        }
        if (document[entry->value].kind != Kind::Table) {
            error = "'" + written + "' is not a table";
            return std::nullopt;
        }
        table = entry->value;
    }
    auto line = key_text(key) + " = " + std::string(value_text);
    auto at_end_of_file = [&] {
        std::string prefix;
        if (!text.empty() && !text.ends_with('\n')) {
            prefix += '\n';
        }
        if (!text.empty()) {
            prefix += '\n';
        }
        return TextEdit{uint32_t(text.size()), uint32_t(text.size()),
                        prefix + "[" + written + "]\n" + line + "\n"};
    };
    if (!table || document[table].origin == Origin::Implicit) {
        if (path.empty()) {
            error = "the root table cannot be missing";
            return std::nullopt;
        }
        return at_end_of_file();
    }
    if (document.find(table, key)) {
        error = "'" + key_text(key) + "' is already defined in [" + written + "]";
        return std::nullopt;
    }
    const auto& value = document[table];
    switch (value.origin) {
    case Origin::Root:
    case Origin::Header: {
        auto at = value.end;
        std::string prefix = at > 0 && at == text.size() && !text.ends_with('\n') ? "\n" : "";
        return TextEdit{at, at, prefix + line + "\n"};
    }
    case Origin::Inline: {
        auto close = value.span.end - 1;
        bool empty = value.entries.empty();
        auto before = close;
        while (before > value.span.begin + 1 && text[before - 1] == ' ') {
            --before;
        }
        return TextEdit{before, close, std::string(empty ? " " : ", ") + line + " "};
    }
    default:
        error = "'" + written + "' is written with dotted keys; edit it by hand";
        return std::nullopt;
    }
}
}
