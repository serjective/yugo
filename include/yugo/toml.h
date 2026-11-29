#ifndef YUGO_TOML_H
#define YUGO_TOML_H

#include "yugo/support.h"
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace yugo::toml {
using ValueId = Id<struct ValueTag>;
enum class Kind : uint8_t { String, Integer, Boolean, Array, Table };
enum class Origin : uint8_t { Root, Implicit, Header, Dotted, Inline };
struct Entry {
    std::string key;
    SourceSpan key_span;
    ValueId value;
};
struct Value {
    Kind kind = Kind::Table;
    // A scalar's literal; an array's or inline table's brackets; a header table's header
    // (the first one for an array of tables); an implicit or dotted table's first key.
    SourceSpan span;
    std::string string;
    int64_t integer = 0;
    bool boolean = false;
    std::vector<ValueId> items;
    std::vector<Entry> entries; // Tables, in insertion order.
    Origin origin = Origin::Implicit;
    bool array_of_tables = false;
    uint32_t section = 0;
    uint32_t end = 0;
};
struct Limits {
    size_t bytes = 1 << 20;
    unsigned depth = 32;
    size_t values = 65536;
};
class Document {
  public:
    ValueId root() const {
        return ValueId{1};
    }
    const Value& operator[](ValueId id) const {
        return values_[id.value];
    }
    FileId file() const {
        return file_;
    }
    const Entry* find(ValueId table, std::string_view key) const;
    const Value* get(ValueId table, std::string_view key, Kind kind) const;
    ValueId table(std::initializer_list<std::string_view> path) const;
    size_t size() const {
        return values_.size() - 1;
    }

  private:
    friend class Parser;
    ValueId add(Value value);
    void insert(ValueId table, Entry entry);
    FileId file_;
    std::vector<Value> values_{Value{}};
    // Key indexes for tables past 16 entries (index_of_[table] - 1 into indexes_).
    std::vector<uint32_t> index_of_{0};
    std::vector<std::unordered_map<std::string, uint32_t>> indexes_;
};
Document parse(const Sources& sources, FileId file, Diagnostics& diagnostics,
               const Limits& limits = {});

std::string quoted(std::string_view text);
std::string key_text(std::string_view key);
class Writer {
  public:
    void comment(std::string_view text);
    void header(std::initializer_list<std::string_view> path);
    void array_header(std::initializer_list<std::string_view> path);
    void string(std::string_view key, std::string_view value);
    void integer(std::string_view key, int64_t value);
    void boolean(std::string_view key, bool value);
    void strings(std::string_view key, const std::vector<std::string>& values);
    void inline_strings(std::string_view key,
                        const std::vector<std::pair<std::string, std::string>>& values);
    // A raw `key = <value text>` line (the value must already be TOML).
    void raw(std::string_view key, std::string_view value_text);
    const std::string& text() const {
        return text_;
    }

  private:
    void open_header(std::string_view brackets_open, std::initializer_list<std::string_view> path,
                     std::string_view brackets_close);
    std::string text_;
};

struct TextEdit {
    uint32_t begin = 0, end = 0;
    std::string replacement;
};
std::optional<std::string> apply_edits(std::string_view text, std::vector<TextEdit> edits);
TextEdit replace_value(const Document& document, ValueId value, std::string value_text);
std::optional<TextEdit> add_entry(const Document& document, std::string_view text,
                                  const std::vector<std::string>& path, std::string_view key,
                                  std::string_view value_text, std::string& error);
}
#endif
