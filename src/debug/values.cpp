#include "yugo/debug.h"
#include "yugo/unicode.h"
#include <charconv>
#include <cmath>
#include <set>

namespace yugo::debug {
namespace {
using mir::TypeKind;
class Scalar final : public ValueSource {
    mir::TypeId type_;
    uint64_t bits_;

  public:
    Scalar(mir::TypeId type, uint64_t bits) : type_(type), bits_(bits) {}
    mir::TypeId type() const override {
        return type_;
    }
    std::optional<uint64_t> bits() const override {
        return bits_;
    }
    std::optional<double> number() const override {
        return {};
    }
    std::optional<std::string> text(size_t, uint64_t&) const override {
        return {};
    }
    std::optional<uint32_t> tag() const override {
        return {};
    }
    std::optional<uint64_t> count() const override {
        return {};
    }
    std::unique_ptr<ValueSource> child(uint64_t) const override {
        return {};
    }
    std::unique_ptr<ValueSource> target() const override {
        return {};
    }
    OwnerState owner() const override {
        return {};
    }
    std::optional<FrameState> frame() const override {
        return {};
    }
    std::optional<uint64_t> identity() const override {
        return {};
    }
    std::string problem() const override {
        return {};
    }
};
class Unavailable final : public ValueSource {
    mir::TypeId type_;
    std::string problem_;

  public:
    Unavailable(mir::TypeId type, std::string problem)
        : type_(type), problem_(std::move(problem)) {}
    mir::TypeId type() const override {
        return type_;
    }
    std::optional<uint64_t> bits() const override {
        return {};
    }
    std::optional<double> number() const override {
        return {};
    }
    std::optional<std::string> text(size_t, uint64_t&) const override {
        return {};
    }
    std::optional<uint32_t> tag() const override {
        return {};
    }
    std::optional<uint64_t> count() const override {
        return {};
    }
    std::unique_ptr<ValueSource> child(uint64_t) const override {
        return {};
    }
    std::unique_ptr<ValueSource> target() const override {
        return {};
    }
    OwnerState owner() const override {
        return {};
    }
    std::optional<FrameState> frame() const override {
        return {};
    }
    std::optional<uint64_t> identity() const override {
        return {};
    }
    std::string problem() const override {
        return problem_;
    }
};
bool follows(const mir::Types& types, mir::TypeId type) {
    auto kind = types[type].kind;
    return kind == TypeKind::Reference || kind == TypeKind::Pointer || kind == TypeKind::Guard ||
           (kind == TypeKind::Owner && types.owner(type).kind != mir::OwnerKind::Storage);
}
std::string quoted(std::string_view text, size_t limit, bool bytes) {
    std::string out = bytes ? "b\"" : "\"";
    static constexpr char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < text.size(); ++i) {
        if (out.size() >= limit) {
            out += "...";
            break;
        }
        auto c = static_cast<unsigned char>(text[i]);
        if (c == '"' || c == '\\') {
            out += '\\';
            out += static_cast<char>(c);
        } else if (c == '\n') {
            out += "\\n";
        } else if (c == '\t') {
            out += "\\t";
        } else if (c < 0x20 || c == 0x7f || (bytes && c >= 0x80)) {
            out += "\\x";
            out += hex[c >> 4];
            out += hex[c & 15];
        } else {
            out += static_cast<char>(c);
        }
    }
    return out + '"';
}
std::string character(uint32_t scalar) {
    if (scalar == '\'') {
        return "'\\''";
    }
    if (scalar < 0x20 || scalar == 0x7f) {
        char buffer[16];
        auto written = std::to_chars(buffer, buffer + sizeof buffer, scalar, 16);
        return "'\\u{" + std::string(buffer, written.ptr) + "}'";
    }
    char bytes[4];
    auto size = encode_utf8_scalar(scalar, bytes);
    return "'" + std::string(bytes, size) + "'";
}
std::string number_text(double value) {
    if (std::isnan(value)) {
        return "nan";
    }
    if (std::isinf(value)) {
        return value < 0 ? "-inf" : "inf";
    }
    char buffer[64];
    auto written = std::to_chars(buffer, buffer + sizeof buffer, value);
    std::string text(buffer, written.ptr);
    if (text.find_first_of(".eEn") == std::string::npos) {
        text += ".0";
    }
    return text;
}
std::string integer_text(const mir::Types& types, mir::TypeId type, uint64_t bits) {
    auto scalar = types.numeric(type);
    if (scalar.is_signed) {
        auto shift = 64 - scalar.bits;
        return std::to_string(static_cast<int64_t>(bits << shift) >> shift);
    }
    return std::to_string(bits);
}
class Renderer {
    const mir::Module& module_;
    const RenderLimits& limits_;
    size_t budget_;
    std::set<uint64_t> active_;

    const mir::Types& types() const {
        return module_.types;
    }
    std::string type_name(mir::TypeId type) const {
        return types().valid(type) ? types()[type].name : "<unknown>";
    }
    std::string kind_name(const ValueSource& source) const {
        auto type = source.type();
        if (!types().valid(type)) {
            return "unknown";
        }
        switch (types()[type].kind) {
        case TypeKind::Bool:
        case TypeKind::Integer:
        case TypeKind::Float:
        case TypeKind::Char:
            return "scalar";
        case TypeKind::String:
            return "text";
        case TypeKind::Record:
            return types().record(type).closure ? "closure" : "record";
        case TypeKind::Tuple:
            return "tuple";
        case TypeKind::Enum:
            return "enum";
        case TypeKind::Array:
            return "array";
        case TypeKind::Span:
            return "span";
        case TypeKind::Reference:
            return "reference";
        case TypeKind::Pointer:
            return "pointer";
        case TypeKind::Function:
            return "function";
        case TypeKind::Owner:
            return "owner";
        case TypeKind::Guard:
            return "guard";
        case TypeKind::Coroutine:
            return types().coroutine(type).kind == cfg::CoroutineKind::Future ? "future"
                   : types().coroutine(type).kind == cfg::CoroutineKind::Generator
                       ? "generator"
                       : "yielding frame";
        case TypeKind::Cell:
            return "cell";
        case TypeKind::ManualStorage:
            return "manual";
        default:
            return "value";
        }
    }

  public:
    Renderer(const mir::Module& module, const RenderLimits& limits)
        : module_(module), limits_(limits), budget_(limits.response) {}
    std::vector<std::pair<std::string, std::unique_ptr<ValueSource>>>
    children(const ValueSource& source) {
        std::vector<std::pair<std::string, std::unique_ptr<ValueSource>>> result;
        auto type = source.type();
        if (!source.problem().empty() || !types().valid(type)) {
            return result;
        }
        auto kind = types()[type].kind;
        auto push = [&](std::string name, std::unique_ptr<ValueSource> child) {
            if (child && result.size() < limits_.children) {
                result.emplace_back(std::move(name), std::move(child));
            }
        };
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& record = types().record(type);
            if (record.union_layout) {
                return result;
            }
            for (size_t i = 0; i < record.fields.size(); ++i) {
                push(record.fields[i].name, source.child(i));
            }
        } else if (kind == TypeKind::Enum || kind == TypeKind::Cell) {
            for (uint64_t i = 0; i < limits_.children; ++i) {
                auto child = source.child(i);
                if (!child) {
                    break;
                }
                push("[" + std::to_string(i) + "]", std::move(child));
            }
        } else if (kind == TypeKind::Array || kind == TypeKind::Span ||
                   (kind == TypeKind::Owner &&
                    types().owner(type).kind == mir::OwnerKind::Storage)) {
            auto count = std::min<uint64_t>(source.count().value_or(0), limits_.children);
            for (uint64_t i = 0; i < count; ++i) {
                push("[" + std::to_string(i) + "]", source.child(i));
            }
        } else if (kind == TypeKind::Owner || kind == TypeKind::Guard) {
            auto state = source.owner();
            auto u64 = mir::builtin(mir::Builtin::U64);
            if (state.strong) {
                push("strong", std::make_unique<Scalar>(u64, *state.strong));
                push("weak", std::make_unique<Scalar>(u64, *state.weak));
            }
            if (state.borrows) {
                push("borrows", std::make_unique<Scalar>(mir::builtin(mir::Builtin::I64),
                                                         static_cast<uint64_t>(*state.borrows)));
            }
            push("value", source.target());
        } else if (kind == TypeKind::Reference || kind == TypeKind::Pointer) {
            push("*", source.target());
        }
        return result;
    }
    std::string summary(const ValueSource& source, unsigned depth) {
        if (auto problem = source.problem(); !problem.empty()) {
            return "<" + problem + ">";
        }
        auto type = source.type();
        if (!types().valid(type)) {
            return "<unknown type>";
        }
        const auto& info = types()[type];
        auto limit = limits_.summary;
        switch (info.kind) {
        case TypeKind::Bool:
            return source.bits().value_or(0) ? "true" : "false";
        case TypeKind::Integer:
            return integer_text(types(), type, source.bits().value_or(0));
        case TypeKind::Char:
            return character(static_cast<uint32_t>(source.bits().value_or(0)));
        case TypeKind::Float:
            return number_text(source.number().value_or(0));
        case TypeKind::String: {
            uint64_t size = 0;
            auto text = source.text(std::min(limits_.text, limit), size).value_or("");
            auto result = quoted(text, limit, type == mir::builtin(mir::Builtin::Bytes));
            return size > text.size() ? result + " (" + std::to_string(size) + " bytes)" : result;
        }
        case TypeKind::Function: {
            auto id = source.bits().value_or(0);
            return id && id < module_.functions.size() ? "func " + module_.functions[id].name
                                                       : "func <null>";
        }
        case TypeKind::Coroutine: {
            auto kind = types().coroutine(type).kind;
            std::string noun = kind == cfg::CoroutineKind::Future      ? "future"
                               : kind == cfg::CoroutineKind::Generator ? "generator"
                                                                       : "yielding frame";
            auto frame = source.frame();
            if (!frame) {
                return noun;
            }
            using Kind = FrameState::Kind;
            switch (frame->kind) {
            case Kind::Unstarted:
                return noun + " (not started)";
            case Kind::Running:
                return noun + " (running)";
            case Kind::Completed:
                return noun + " (completed)";
            case Kind::Suspended:
                return noun + " (suspended)";
            }
            return noun;
        }
        case TypeKind::Enum: {
            auto tag = source.tag();
            const auto& variants = types().enumeration(type).variants;
            if (!tag || *tag >= variants.size()) {
                return "<invalid tag>";
            }
            std::string result = "." + variants[*tag].name;
            auto fields = children(source);
            if (fields.empty()) {
                return result;
            }
            result += "(";
            for (size_t i = 0; i < fields.size(); ++i) {
                result += (i ? ", " : "") + nested(*fields[i].second, depth);
                if (result.size() > limit) {
                    break;
                }
            }
            return clip(result + ")", limit);
        }
        case TypeKind::Record:
        case TypeKind::Tuple: {
            const auto& record = types().record(type);
            if (record.union_layout) {
                return "union " + info.name;
            }
            bool tuple = info.kind == TypeKind::Tuple;
            std::string result = tuple ? "(" : info.name + " { ";
            auto fields = children(source);
            for (size_t i = 0; i < fields.size(); ++i) {
                result += i ? ", " : "";
                if (!tuple) {
                    result += fields[i].first + ": ";
                }
                result += nested(*fields[i].second, depth);
                if (result.size() > limit) {
                    break;
                }
            }
            if (!tuple && fields.empty()) {
                return info.name + " {}";
            }
            return clip(result + (tuple ? (fields.size() == 1 ? ",)" : ")") : " }"), limit);
        }
        case TypeKind::Array:
        case TypeKind::Span: {
            auto count = source.count().value_or(0);
            std::string result = "[";
            for (uint64_t i = 0; i < std::min<uint64_t>(count, 8); ++i) {
                auto element = source.child(i);
                result += (i ? ", " : "") + (element ? nested(*element, depth) : "?");
                if (result.size() > limit) {
                    break;
                }
            }
            if (count > 8) {
                result += ", ... " + std::to_string(count) + " elements";
            }
            return clip(result + "]", limit);
        }
        case TypeKind::Reference:
        case TypeKind::Pointer: {
            auto target = source.target();
            if (!target) {
                return info.kind == TypeKind::Pointer ? "null" : "<unavailable>";
            }
            return clip("-> " + nested(*target, depth), limit);
        }
        case TypeKind::Owner:
        case TypeKind::Guard: {
            auto state = source.owner();
            if (!state.present) {
                return "<null " + info.name + ">";
            }
            auto owner_kind = info.kind == TypeKind::Owner
                                  ? types().owner(type).kind
                                  : cfg::guard_owner(types().guard(type).kind);
            std::string head = info.kind == TypeKind::Guard
                                   ? std::string(cfg::guard_name(types().guard(type).kind))
                                   : std::string(cfg::owner_name(owner_kind));
            if (state.strong) {
                if (cfg::weak_family(owner_kind) && state.expired) {
                    return "Weak(expired)";
                }
                head += "(strong: " + std::to_string(*state.strong) +
                        ", weak: " + std::to_string(*state.weak) + ")";
            } else if (state.borrows && info.kind == TypeKind::Owner) {
                head += *state.borrows < 0    ? "(writing)"
                        : *state.borrows == 0 ? "(unborrowed)"
                                              : "(readers: " + std::to_string(*state.borrows) + ")";
            } else if (owner_kind == mir::OwnerKind::Mutex && info.kind == TypeKind::Owner) {
                head += state.locked
                            ? "(locked by thread " + std::to_string(state.holder.value_or(0)) + ")"
                            : "(unlocked)";
            } else if (state.count) {
                head += "(count: " + std::to_string(*state.count) +
                        ", capacity: " + std::to_string(state.capacity.value_or(0)) + ") ";
                std::string elements = "[";
                for (uint64_t i = 0; i < std::min<uint64_t>(*state.count, 8); ++i) {
                    auto element = source.child(i);
                    elements += (i ? ", " : "") + (element ? nested(*element, depth) : "?");
                }
                if (*state.count > 8) {
                    elements += ", ...";
                }
                return clip(head + elements + "]", limit);
            }
            auto target = source.target();
            return clip(target ? head + " " + nested(*target, depth) : head, limit);
        }
        case TypeKind::Cell: {
            auto element = source.child(0);
            return clip(info.name + "(" + (element ? nested(*element, depth) : "?") + ")", limit);
        }
        case TypeKind::ManualStorage:
            return "<" + info.name + ">";
        default:
            return info.name;
        }
    }
    std::string nested(const ValueSource& source, unsigned depth) {
        if (depth >= 3) {
            auto kind =
                types().valid(source.type()) ? types()[source.type()].kind : TypeKind::Error;
            if (kind == TypeKind::Record || kind == TypeKind::Tuple || kind == TypeKind::Enum ||
                kind == TypeKind::Array || kind == TypeKind::Span || kind == TypeKind::Owner) {
                return "...";
            }
        }
        auto identity = source.identity();
        if (identity && follows(types(), source.type()) && active_.contains(*identity)) {
            return "<cycle>";
        }
        if (identity && follows(types(), source.type())) {
            active_.insert(*identity);
        }
        auto result = summary(source, depth + 1);
        if (identity && follows(types(), source.type())) {
            active_.erase(*identity);
        }
        return result;
    }
    static std::string clip(std::string text, size_t limit) {
        if (text.size() <= limit) {
            return text;
        }
        auto end = limit;
        while (end && (static_cast<unsigned char>(text[end]) & 0xc0) == 0x80) {
            --end;
        }
        return text.substr(0, end) + "...";
    }
    RenderedValue render(const ValueSource& source, std::string name, std::string path,
                         unsigned depth) {
        RenderedValue result;
        result.name = std::move(name);
        result.path = std::move(path);
        result.type = type_name(source.type());
        result.kind = kind_name(source);
        result.problem = source.problem();
        auto identity = source.identity();
        bool heap = identity && follows(types(), source.type());
        if (heap && active_.contains(*identity)) {
            result.value = "<cycle>";
            return result;
        }
        if (heap) {
            active_.insert(*identity);
        }
        result.value = summary(source, 0);
        auto used = result.value.size() + result.name.size() + result.type.size() + 64;
        budget_ = budget_ > used ? budget_ - used : 0;
        auto fields = children(source);
        result.expandable = !fields.empty();
        if (depth > 0 && depth <= limits_.depth) {
            for (auto& [label, child] : fields) {
                if (!budget_) {
                    result.truncated = true;
                    break;
                }
                auto step = label.starts_with("[") ? label : label == "*" ? ".*" : "." + label;
                result.children.push_back(render(*child, label, result.path + step, depth - 1));
            }
            auto count = source.count().value_or(0);
            if (count > limits_.children) {
                result.truncated = true;
            }
        }
        if (heap) {
            active_.erase(*identity);
        }
        return result;
    }
    std::unique_ptr<ValueSource> apply(std::unique_ptr<ValueSource> current, const PathStep& step,
                                       std::string& error) {
        for (unsigned hops = 0; current && hops < 16; ++hops) {
            if (!current->problem().empty()) {
                error = current->problem();
                return {};
            }
            auto type = current->type();
            auto kind = types()[type].kind;
            if (step.kind == PathStep::Kind::Target) {
                auto target = current->target();
                if (!target) {
                    error = "'" + type_name(type) + "' has no referent";
                }
                return target;
            }
            if (step.kind == PathStep::Kind::Field) {
                if ((kind == TypeKind::Record || kind == TypeKind::Tuple) &&
                    !types().record(type).union_layout) {
                    const auto& fields = types().record(type).fields;
                    for (size_t i = 0; i < fields.size(); ++i) {
                        if (fields[i].name == step.field) {
                            return current->child(i);
                        }
                    }
                } else if (kind == TypeKind::Owner || kind == TypeKind::Guard) {
                    auto state = current->owner();
                    auto u64 = mir::builtin(mir::Builtin::U64);
                    if (step.field == "strong" && state.strong) {
                        return std::make_unique<Scalar>(u64, *state.strong);
                    }
                    if (step.field == "weak" && state.weak) {
                        return std::make_unique<Scalar>(u64, *state.weak);
                    }
                    if (step.field == "borrows" && state.borrows) {
                        return std::make_unique<Scalar>(mir::builtin(mir::Builtin::I64),
                                                        static_cast<uint64_t>(*state.borrows));
                    }
                    if (step.field == "value") {
                        return current->target();
                    }
                }
            } else if (kind == TypeKind::Array || kind == TypeKind::Span ||
                       kind == TypeKind::Enum || kind == TypeKind::Cell ||
                       kind == TypeKind::Tuple ||
                       (kind == TypeKind::Owner &&
                        types().owner(type).kind == mir::OwnerKind::Storage)) {
                auto child = current->child(step.index);
                if (!child) {
                    error = "index " + std::to_string(step.index) + " is out of range";
                }
                return child;
            }
            if (!follows(types(), type)) {
                break;
            }
            current = current->target();
        }
        if (error.empty()) {
            error = step.kind == PathStep::Kind::Field ? "no field '" + step.field + "'"
                                                       : "a value of this type cannot be indexed";
        }
        return {};
    }
};
} // namespace

RenderedValue render(const mir::Module& module, const ValueSource& source, std::string name,
                     std::string path, unsigned depth, const RenderLimits& limits) {
    return Renderer(module, limits).render(source, std::move(name), std::move(path), depth);
}
std::string summarize(const mir::Module& module, const ValueSource& source,
                      const RenderLimits& limits) {
    return Renderer(module, limits).nested(source, 0);
}
json::Value to_json(const RenderedValue& value) {
    auto result = json::Value::object();
    result.set("name", value.name);
    result.set("type", value.type);
    result.set("value", value.value);
    result.set("path", value.path);
    result.set("kind", value.kind);
    if (!value.problem.empty()) {
        result.set("problem", value.problem);
    }
    result.set("expandable", value.expandable);
    if (value.truncated) {
        result.set("truncated", true);
    }
    if (!value.children.empty()) {
        auto& children = result.set("children", json::Value::array());
        for (const auto& child : value.children) {
            children.push(to_json(child));
        }
    }
    return result;
}

std::optional<Path> parse_path(std::string_view text, std::string& error) {
    Path path;
    size_t at = 0;
    auto identifier = [&](std::string& out) {
        auto start = at;
        while (at < text.size() && (std::isalnum(static_cast<unsigned char>(text[at])) ||
                                    text[at] == '_' || text[at] == '$')) {
            ++at;
        }
        out = std::string(text.substr(start, at - start));
        return !out.empty();
    };
    while (at < text.size() && text[at] == ' ') {
        ++at;
    }
    if (!identifier(path.root)) {
        error = "expected a variable name";
        return {};
    }
    while (at < text.size()) {
        if (text[at] == ' ') {
            ++at;
            continue;
        }
        if (text[at] == '.') {
            ++at;
            if (at < text.size() && text[at] == '*') {
                ++at;
                path.steps.push_back({PathStep::Kind::Target, {}, 0});
                continue;
            }
            PathStep step;
            if (!identifier(step.field)) {
                error = "expected a field name after '.'";
                return {};
            }
            path.steps.push_back(std::move(step));
        } else if (text[at] == '[') {
            auto close = text.find(']', at);
            if (close == std::string_view::npos) {
                error = "unterminated index";
                return {};
            }
            auto digits = text.substr(at + 1, close - at - 1);
            PathStep step{PathStep::Kind::Index, {}, 0};
            auto parsed = std::from_chars(digits.data(), digits.data() + digits.size(), step.index);
            if (digits.empty() || parsed.ec != std::errc{} ||
                parsed.ptr != digits.data() + digits.size()) {
                error = "index must be a nonnegative integer";
                return {};
            }
            path.steps.push_back(std::move(step));
            at = close + 1;
        } else {
            error = "unexpected '" + std::string(1, text[at]) + "' in path";
            return {};
        }
        if (path.steps.size() > 64) {
            error = "path exceeds 64 steps";
            return {};
        }
    }
    return path;
}
std::string path_text(const Path& path) {
    auto text = path.root;
    for (const auto& step : path.steps) {
        text += step.kind == PathStep::Kind::Field   ? "." + step.field
                : step.kind == PathStep::Kind::Index ? "[" + std::to_string(step.index) + "]"
                                                     : ".*";
    }
    return text;
}
std::unique_ptr<ValueSource> resolve(const mir::Module& module, std::unique_ptr<ValueSource> root,
                                     const std::vector<PathStep>& steps, std::string& error) {
    RenderLimits limits;
    Renderer renderer(module, limits);
    auto current = std::move(root);
    for (const auto& step : steps) {
        if (!current) {
            break;
        }
        current = renderer.apply(std::move(current), step, error);
    }
    return current;
}
std::optional<Condition> parse_condition(std::string_view text, std::string& error) {
    Condition condition;
    while (!text.empty() && text.front() == ' ') {
        text.remove_prefix(1);
    }
    while (!text.empty() && text.back() == ' ') {
        text.remove_suffix(1);
    }
    if (!text.empty() && text.front() == '!') {
        condition.negated = true;
        text.remove_prefix(1);
    }
    static constexpr std::string_view operators[] = {"==", "!=", "<=", ">=", "<", ">"};
    size_t split = std::string_view::npos;
    for (auto op : operators) {
        auto found = text.find(op);
        if (found != std::string_view::npos && (split == std::string_view::npos || found < split)) {
            split = found;
            condition.op = std::string(op);
        }
    }
    auto subject = split == std::string_view::npos ? text : text.substr(0, split);
    auto path = parse_path(subject, error);
    if (!path) {
        return {};
    }
    condition.path = std::move(*path);
    if (split != std::string_view::npos) {
        if (condition.negated) {
            error = "'!' applies only to truth tests";
            return {};
        }
        auto literal = text.substr(split + condition.op.size());
        while (!literal.empty() && literal.front() == ' ') {
            literal.remove_prefix(1);
        }
        if (literal.empty()) {
            error = "expected a literal after '" + condition.op + "'";
            return {};
        }
        condition.literal = std::string(literal);
    }
    return condition;
}
std::string_view stop_reason_name(StopReason reason) {
    switch (reason) {
    case StopReason::Entry:
        return "entry";
    case StopReason::Breakpoint:
        return "breakpoint";
    case StopReason::FunctionBreakpoint:
        return "function breakpoint";
    case StopReason::Step:
        return "step";
    case StopReason::Pause:
        return "pause";
    case StopReason::Trap:
        return "trap";
    case StopReason::DebugBreak:
        return "debug break";
    case StopReason::Watch:
        return "watch";
    case StopReason::Goto:
        return "goto";
    }
    return "unknown";
}
std::unique_ptr<ValueSource> unavailable(mir::TypeId type, std::string problem) {
    return std::make_unique<Unavailable>(type, std::move(problem));
}
} // namespace yugo::debug
