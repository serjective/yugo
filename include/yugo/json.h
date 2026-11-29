#ifndef YUGO_JSON_H
#define YUGO_JSON_H
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

namespace yugo::json {
class Value {
  public:
    enum class Kind { Null, Bool, Number, String, Array, Object };
    using Member = std::pair<std::string, Value>;
    Value() = default;
    Value(std::nullptr_t) {}
    Value(bool value) : kind_(Kind::Bool), boolean_(value) {}
    // Integers of every width are exact. Unsigned values above INT64_MAX are emitted
    // exactly but read back only as (rounded) numbers.
    template <class T>
        requires(std::is_integral_v<T> && !std::is_same_v<T, bool>)
    Value(T value) {
        if constexpr (std::is_signed_v<T>) {
            set_signed(static_cast<int64_t>(value));
        } else {
            set_unsigned(static_cast<uint64_t>(value));
        }
    }
    Value(double value) : kind_(Kind::Number), number_(value) {}
    Value(const char* value) : Value(std::string(value)) {}
    Value(std::string_view value) : Value(std::string(value)) {}
    Value(std::string value) : kind_(Kind::String), text_(std::move(value)) {}
    static Value array() {
        Value result;
        result.kind_ = Kind::Array;
        return result;
    }
    static Value object() {
        Value result;
        result.kind_ = Kind::Object;
        return result;
    }
    Kind kind() const {
        return kind_;
    }
    bool is_null() const {
        return kind_ == Kind::Null;
    }
    bool is_bool() const {
        return kind_ == Kind::Bool;
    }
    bool is_number() const {
        return kind_ == Kind::Number;
    }
    bool is_string() const {
        return kind_ == Kind::String;
    }
    bool is_array() const {
        return kind_ == Kind::Array;
    }
    bool is_object() const {
        return kind_ == Kind::Object;
    }
    bool boolean() const {
        return boolean_;
    }
    double number() const {
        return number_;
    }
    // An exactly representable integer, including integral numbers written with
    // fractions or exponents such as 67.0.
    std::optional<int64_t> integer() const;
    const std::string& string() const {
        return text_;
    }
    const std::vector<Value>& items() const {
        return items_;
    }
    const std::vector<Member>& members() const {
        return members_;
    }
    const Value* find(std::string_view key) const;
    std::optional<std::string_view> string_field(std::string_view key) const;
    std::optional<int64_t> integer_field(std::string_view key) const;
    std::optional<bool> bool_field(std::string_view key) const;
    Value& set(std::string key, Value value);
    Value& push(Value value);
    size_t size() const {
        return kind_ == Kind::Array ? items_.size() : members_.size();
    }
    std::string dump() const;
    void dump(std::string& out) const;

  private:
    void set_signed(int64_t value);
    void set_unsigned(uint64_t value);
    Kind kind_ = Kind::Null;
    bool boolean_ = false, integral_ = false, unsigned_ = false;
    int64_t integer_ = 0;
    double number_ = 0;
    std::string text_;
    std::vector<Value> items_;
    std::vector<Member> members_;
};
struct ParseLimits {
    size_t bytes = 1 << 20;
    unsigned depth = 64;
};
struct ParseResult {
    std::optional<Value> value;
    std::string error;
    size_t offset = 0;
};
ParseResult parse(std::string_view text, const ParseLimits& limits = {});
}
#endif
