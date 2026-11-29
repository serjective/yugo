#include "collect.h"
#include <algorithm>
#include <cstdio>
#include <functional>
#include <map>
#include <optional>

namespace yugo::detail {
namespace {
using Value = __int128;
struct Pat {
    enum class Kind : uint8_t { Wild, Constructor, Range };
    Kind kind = Kind::Wild;
    uint32_t constructor = 0;
    Value low = 0, high = 0; // inclusive, for Range
    std::vector<Pat> fields;
};
using Row = std::vector<Pat>;
using Types = std::vector<sem::TypeId>;
struct Interval {
    Value low, high;
};
struct Exhausted {};

class Coverage {
  public:
    explicit Coverage(sem::Types& types,
                      const std::unordered_map<uint32_t, std::vector<bool>>& mentioned)
        : types_(types), mentioned_(mentioned) {}
    std::optional<Row> useful(const std::vector<Row>& rows, const Row& row, const Types& columns) {
        if (++steps_ > limit) {
            throw Exhausted{};
        }
        if (row.empty()) {
            return rows.empty() ? std::optional<Row>{Row{}} : std::nullopt;
        }
        auto type = columns[0];
        Types rest(columns.begin() + 1, columns.end());
        const auto& head = row[0];
        if (head.kind == Pat::Kind::Constructor) {
            return through(rows, row, columns, head.constructor);
        }
        if (head.kind == Pat::Kind::Range || interval_type(type)) {
            auto low = head.kind == Pat::Kind::Range ? head.low : Value{};
            auto high = head.kind == Pat::Kind::Range ? head.high : Value{};
            bool wild = head.kind == Pat::Kind::Wild;
            auto segments = partition(rows, type, head);
            bool complete = true;
            for (auto segment : segments) {
                if (!wild && (segment.high < low || segment.low > high)) {
                    continue;
                }
                bool covered = false;
                std::vector<Row> specialized;
                for (const auto& candidate : rows) {
                    const auto& first = candidate[0];
                    if (first.kind == Pat::Kind::Wild ||
                        (first.kind == Pat::Kind::Range && first.low <= segment.low &&
                         segment.high <= first.high)) {
                        covered = covered || first.kind == Pat::Kind::Range;
                        specialized.emplace_back(candidate.begin() + 1, candidate.end());
                    }
                }
                complete = complete && covered;
                if (wild && !covered) {
                    continue;
                }
                if (auto witness = useful(specialized, Row(row.begin() + 1, row.end()), rest)) {
                    Pat value{Pat::Kind::Range, 0, segment.low, segment.low, {}};
                    witness->insert(witness->begin(), value);
                    return witness;
                }
            }
            if (wild && !complete) {
                for (auto segment : segments) {
                    bool covered = std::any_of(rows.begin(), rows.end(), [&](const Row& r) {
                        return r[0].kind == Pat::Kind::Range && r[0].low <= segment.low &&
                               segment.high <= r[0].high;
                    });
                    if (covered) {
                        continue;
                    }
                    if (auto witness =
                            useful(defaults(rows), Row(row.begin() + 1, row.end()), rest)) {
                        witness->insert(witness->begin(),
                                        Pat{Pat::Kind::Range, 0, segment.low, segment.low, {}});
                        return witness;
                    }
                    break;
                }
            }
            return std::nullopt;
        }
        std::vector<uint32_t> present;
        for (const auto& candidate : rows) {
            if (candidate[0].kind == Pat::Kind::Constructor &&
                std::find(present.begin(), present.end(), candidate[0].constructor) ==
                    present.end()) {
                present.push_back(candidate[0].constructor);
            }
        }
        auto total = constructor_count(type);
        if (total && present.size() == *total) {
            for (uint32_t c = 0; c < *total; ++c) {
                if (auto witness = through(rows, row, columns, c)) {
                    return witness;
                }
            }
            return std::nullopt;
        }
        auto witness = useful(defaults(rows), Row(row.begin() + 1, row.end()), rest);
        if (!witness) {
            return std::nullopt;
        }
        Pat missing;
        if (total) {
            for (uint32_t c = 0; c < *total; ++c) {
                if (std::find(present.begin(), present.end(), c) == present.end()) {
                    missing = {Pat::Kind::Constructor, c, 0, 0, Row(arity(type, c))};
                    break;
                }
            }
        }
        witness->insert(witness->begin(), std::move(missing));
        return witness;
    }
    std::string render(const Pat& pat, sem::TypeId type) const {
        if (pat.kind == Pat::Kind::Wild) {
            return "_";
        }
        auto kind = types_[type].kind;
        if (pat.kind == Pat::Kind::Range) {
            if (kind == sem::TypeKind::Char) {
                auto scalar = static_cast<uint32_t>(pat.low);
                if (scalar >= 0x20 && scalar < 0x7F && scalar != '\'' && scalar != '\\') {
                    return "'" + std::string(1, static_cast<char>(scalar)) + "'";
                }
                char buffer[16];
                std::snprintf(buffer, sizeof buffer, "'\\u{%X}'", scalar);
                return buffer;
            }
            auto value = pat.low;
            bool negative = value < 0;
            unsigned __int128 magnitude = negative ? -static_cast<unsigned __int128>(value)
                                                   : static_cast<unsigned __int128>(value);
            std::string digits;
            do {
                digits.insert(digits.begin(), static_cast<char>('0' + magnitude % 10));
                magnitude /= 10;
            } while (magnitude);
            return (negative ? "-" : "") + digits;
        }
        if (kind == sem::TypeKind::Bool) {
            return pat.constructor ? "true" : "false";
        }
        std::string text;
        std::vector<sem::TypeId> fields;
        if (kind == sem::TypeKind::Enum) {
            const auto& variant = types_.enumeration(type).variants[pat.constructor];
            text = "." + variant.name;
            for (const auto& field : types_.record(variant.payload).fields) {
                fields.push_back(field.type);
            }
            if (fields.empty()) {
                return text;
            }
        } else if (kind == sem::TypeKind::Tuple || kind == sem::TypeKind::Record) {
            for (const auto& field : types_.record(type).fields) {
                fields.push_back(field.type);
            }
        }
        if (kind == sem::TypeKind::Record) {
            text = types_[type].name;
        }
        text += "(";
        bool written = false, omitted = false;
        for (size_t i = 0; i < pat.fields.size() && i < fields.size(); ++i) {
            if (kind == sem::TypeKind::Record) {
                auto found = mentioned_.find(type.value);
                if (found == mentioned_.end() || i >= found->second.size() || !found->second[i]) {
                    omitted = true;
                    continue;
                }
            }
            text += written ? ", " : "";
            written = true;
            if (kind == sem::TypeKind::Record) {
                text += types_.record(type).fields[i].name + ": ";
            } else if (kind == sem::TypeKind::Enum) {
                const auto& labels =
                    types_.enumeration(type).variants[pat.constructor].payload_labels;
                if (!labels.empty()) {
                    text += labels[i] + ": ";
                }
            }
            text += render(pat.fields[i], fields[i]);
        }
        if (omitted) {
            text += written ? ", ..." : "...";
        }
        return text + ")";
    }
    std::vector<sem::TypeId> field_types(sem::TypeId type, uint32_t constructor) const {
        std::vector<sem::TypeId> result;
        auto kind = types_[type].kind;
        if (kind == sem::TypeKind::Enum) {
            auto payload = types_.enumeration(type).variants.at(constructor).payload;
            for (const auto& field : types_.record(payload).fields) {
                result.push_back(field.type);
            }
        } else if (kind == sem::TypeKind::Tuple || kind == sem::TypeKind::Record) {
            for (const auto& field : types_.record(type).fields) {
                result.push_back(field.type);
            }
        }
        return result;
    }
    static constexpr size_t limit = 200000;

  private:
    sem::Types& types_;
    // Only fields named by already-checked patterns may appear in witnesses. This
    // keeps private omitted fields private without granting coverage extra access.
    const std::unordered_map<uint32_t, std::vector<bool>>& mentioned_;
    size_t steps_ = 0;

    bool interval_type(sem::TypeId type) const {
        return types_.integer(type) || types_[type].kind == sem::TypeKind::Char;
    }
    size_t arity(sem::TypeId type, uint32_t constructor) const {
        return field_types(type, constructor).size();
    }
    std::optional<uint32_t> constructor_count(sem::TypeId type) const {
        switch (types_[type].kind) {
        case sem::TypeKind::Enum:
            return static_cast<uint32_t>(types_.enumeration(type).variants.size());
        case sem::TypeKind::Bool:
            return 2;
        case sem::TypeKind::Tuple:
        case sem::TypeKind::Record:
            return 1;
        default:
            return std::nullopt;
        }
    }
    std::optional<Row> through(const std::vector<Row>& rows, const Row& row, const Types& columns,
                               uint32_t constructor) {
        auto fields = field_types(columns[0], constructor);
        std::vector<Row> specialized;
        for (const auto& candidate : rows) {
            const auto& first = candidate[0];
            if (first.kind == Pat::Kind::Constructor && first.constructor != constructor) {
                continue;
            }
            Row expanded = first.kind == Pat::Kind::Constructor ? first.fields : Row(fields.size());
            expanded.insert(expanded.end(), candidate.begin() + 1, candidate.end());
            specialized.push_back(std::move(expanded));
        }
        Row query = row[0].kind == Pat::Kind::Constructor ? row[0].fields : Row(fields.size());
        query.insert(query.end(), row.begin() + 1, row.end());
        Types inner = fields;
        inner.insert(inner.end(), columns.begin() + 1, columns.end());
        auto witness = useful(specialized, query, inner);
        if (!witness) {
            return std::nullopt;
        }
        Pat head{Pat::Kind::Constructor, constructor, 0, 0,
                 Row(witness->begin(), witness->begin() + fields.size())};
        Row result{std::move(head)};
        result.insert(result.end(), witness->begin() + fields.size(), witness->end());
        return result;
    }
    static std::vector<Row> defaults(const std::vector<Row>& rows) {
        std::vector<Row> result;
        for (const auto& candidate : rows) {
            if (candidate[0].kind == Pat::Kind::Wild) {
                result.emplace_back(candidate.begin() + 1, candidate.end());
            }
        }
        return result;
    }
    std::vector<Interval> domain(sem::TypeId type) const {
        if (types_[type].kind == sem::TypeKind::Char) {
            return {{0, 0xD7FF}, {0xE000, 0x10FFFF}};
        }
        auto scalar = types_.numeric(type);
        if (scalar.is_signed) {
            Value half = Value{1} << (scalar.bits - 1);
            return {{-half, half - 1}};
        }
        return {{0, (Value{1} << scalar.bits) - 1}};
    }
    std::vector<Interval> partition(const std::vector<Row>& rows, sem::TypeId type,
                                    const Pat& query) const {
        std::vector<Value> cuts;
        if (query.kind == Pat::Kind::Range) {
            cuts.push_back(query.low);
            cuts.push_back(query.high + 1);
        }
        for (const auto& candidate : rows) {
            if (candidate[0].kind == Pat::Kind::Range) {
                cuts.push_back(candidate[0].low);
                cuts.push_back(candidate[0].high + 1);
            }
        }
        std::sort(cuts.begin(), cuts.end());
        cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
        std::vector<Interval> result;
        for (auto part : domain(type)) {
            auto start = part.low;
            for (auto cut : cuts) {
                if (cut > start && cut <= part.high) {
                    result.push_back({start, cut - 1});
                    start = cut;
                }
            }
            result.push_back({start, part.high});
        }
        return result;
    }
};
}

bool Collector::check_coverage(NodeId id, sem::TypeId type, const std::vector<PatternRow>& rows,
                               bool has_default) {
    std::map<std::string, uint32_t> strings;
    std::unordered_map<uint32_t, std::vector<bool>> mentioned;
    std::function<Pat(NodeId)> convert = [&](NodeId pattern) -> Pat {
        const auto& syntax = node(pattern);
        auto value = [&](NodeId literal) -> Value {
            auto t = info(literal).type;
            auto raw = info(literal).integer;
            if (sem_.types.integer(t) && sem_.types.numeric(t).is_signed) {
                return static_cast<int64_t>(raw);
            }
            return raw;
        };
        switch (syntax.kind) {
        case NodeKind::PatternLiteral: {
            auto literal = syntax.operand();
            auto t = info(pattern).type;
            if (sem_.types[t].kind == sem::TypeKind::Bool) {
                return {Pat::Kind::Constructor,
                        static_cast<uint32_t>(info(literal).integer != 0),
                        0,
                        0,
                        {}};
            }
            if (node(literal).kind == NodeKind::String) {
                auto text = std::string(c_.atoms.get(node(literal).name));
                auto index = strings.try_emplace(text, strings.size()).first->second;
                return {Pat::Kind::Constructor, index, 0, 0, {}};
            }
            auto v = value(literal);
            return {Pat::Kind::Range, 0, v, v, {}};
        }
        case NodeKind::PatternRange: {
            auto low = value(syntax.lhs()), high = value(syntax.rhs());
            return {
                Pat::Kind::Range, 0, low, syntax.op == TokenKind::RangeOpen ? high - 1 : high, {}};
        }
        case NodeKind::PatternConstructor: {
            const bool record = sem_.types[info(pattern).type].kind == sem::TypeKind::Record;
            Pat result{Pat::Kind::Constructor, record ? 0 : info(pattern).target, 0, 0, {}};
            const auto parts = sem_.patterns.at(pattern.value).fields;
            if (record) {
                auto& used = mentioned[info(pattern).type.value];
                used.resize(parts.size());
                for (size_t i = 0; i < parts.size(); ++i) {
                    used[i] = used[i] || bool(parts[i]);
                }
            }
            for (auto part : parts) {
                result.fields.push_back(part ? convert(part) : Pat{});
            }
            return result;
        }
        case NodeKind::PatternTuple: {
            Pat result{Pat::Kind::Constructor, 0, 0, 0, {}};
            for (auto part : c_.ast.children(pattern)) {
                result.fields.push_back(convert(part));
            }
            return result;
        }
        default:
            return {};
        }
    };
    Coverage coverage(sem_.types, mentioned);
    std::vector<Row> covered;
    // Keep integer coverage as merged disjoint intervals. Repartitioning the entire
    // domain for every arm is quadratic; use general Coverage only for other patterns.
    const bool intervals = sem_.types.integer(type) || sem_.types[type].kind == sem::TypeKind::Char;
    std::map<Value, Value> unioned;
    bool everything = false;
    auto holds = [&](Value low, Value high) {
        if (everything) {
            return true;
        }
        auto after = unioned.upper_bound(low);
        return after != unioned.begin() && std::prev(after)->second >= high;
    };
    auto unite = [&](Value low, Value high) {
        auto next = unioned.upper_bound(low);
        if (next != unioned.begin() && std::prev(next)->second + 1 >= low) {
            auto previous = std::prev(next);
            low = previous->first;
            high = std::max(high, previous->second);
            next = unioned.erase(previous);
        }
        while (next != unioned.end() && next->first <= high + 1) {
            high = std::max(high, next->second);
            next = unioned.erase(next);
        }
        unioned[low] = high;
    };
    try {
        for (const auto& row : rows) {
            Row query{convert(row.pattern)};
            const auto head = query[0];
            bool redundant = intervals && head.kind == Pat::Kind::Range
                                 ? holds(head.low, head.high)
                                 : !coverage.useful(covered, query, {type});
            if (intervals && !row.guarded) {
                if (head.kind == Pat::Kind::Range) {
                    unite(head.low, head.high);
                } else if (head.kind == Pat::Kind::Wild) {
                    everything = true;
                }
            }
            if (redundant) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0223",
                                     "this pattern is already covered by earlier arms",
                                     node(row.pattern).span,
                                     {},
                                     {"remove the pattern or reorder the arms"},
                                     {}});
            }
            if (!row.guarded) {
                covered.push_back(std::move(query));
            }
        }
        if (has_default) {
            return true;
        }
        std::vector<std::string> missing;
        if (sem_.types[type].kind == sem::TypeKind::Enum) {
            auto count = static_cast<uint32_t>(sem_.types.enumeration(type).variants.size());
            for (uint32_t c = 0; c < count && missing.size() < 8; ++c) {
                auto fields = coverage.field_types(type, c);
                Row query{Pat{Pat::Kind::Constructor, c, 0, 0, Row(fields.size())}};
                if (auto witness = coverage.useful(covered, query, {type})) {
                    missing.push_back(coverage.render((*witness)[0], type));
                }
            }
        } else if (auto witness = coverage.useful(covered, Row{Pat{}}, {type})) {
            missing.push_back(coverage.render((*witness)[0], type));
        }
        if (missing.empty()) {
            return true;
        }
        std::string list;
        for (const auto& text : missing) {
            list += (list.empty() ? "" : ", ") + text;
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0223",
                             "non-exhaustive switch; missing cases: " + list,
                             node(id).span,
                             {},
                             {"add arms for the missing cases or a 'default' arm"},
                             {}});
        return false;
    } catch (const Exhausted&) {
        c_.diagnostics.error("E0900", node(id).span,
                             "pattern coverage analysis exceeded its work limit");
        return false;
    }
}
}
