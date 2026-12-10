#include "agreement.h"
#include "asm_dialect.h"
#include <algorithm>
#include <cerrno>
#include <cstdlib>
#include <limits>
#include <optional>
#include <vector>

// Agreement tests are generated as source, from syntax alone: the generated file is parsed
// and collected like any test file, so everything it claims is checked by the compiler.
namespace yugo::detail {
namespace {
struct Scalar {
    std::string_view name;
    unsigned bits;
    bool is_signed;
};
constexpr Scalar scalars[] = {{"u8", 8, false},   {"u16", 16, false},  {"u32", 32, false},
                              {"u64", 64, false}, {"UInt", 64, false}, {"i8", 8, true},
                              {"i16", 16, true},  {"i32", 32, true},   {"i64", 64, true},
                              {"Int", 64, true}};
bool holds_asm_block(const Ast& ast, NodeId id, unsigned depth = 0) {
    if (!id || depth > 256) {
        return false;
    }
    if (ast[id].kind == NodeKind::AsmBlock) {
        return true;
    }
    bool found = false;
    ast.for_each_child(
        id, [&](NodeId child) { found = found || holds_asm_block(ast, child, depth + 1); });
    return found;
}
std::string literal(const Scalar& scalar, uint64_t bits) {
    auto mask = scalar.bits == 64 ? ~uint64_t{0} : (uint64_t{1} << scalar.bits) - 1;
    bits &= mask;
    if (!scalar.is_signed || !((bits >> (scalar.bits - 1)) & 1)) {
        return std::to_string(bits);
    }
    // The most negative value has no positive literal to negate.
    auto magnitude = (~bits & mask) + 1;
    return magnitude == uint64_t{1} << (scalar.bits - 1)
               ? "(-" + std::to_string(magnitude - 1) + " - 1)"
               : "(-" + std::to_string(magnitude) + ")";
}
std::string escaped(std::string_view text) {
    std::string result;
    for (char ch : text) {
        result += ch == '"' || ch == '\\' ? std::string("\\") + ch : std::string(1, ch);
    }
    return result;
}
std::string compact(std::string_view text) {
    std::string result;
    for (char ch : text) {
        if (!std::isspace(static_cast<unsigned char>(ch))) {
            result += ch;
        }
    }
    return result;
}

constexpr unsigned samples = 64;
constexpr unsigned span_capacity = 1024; // Elements a sampled span holds at most.
constexpr unsigned span_guard = 16;      // Compared elements on each side of a span.
constexpr unsigned leaf_limit = 1 << 16;

// What the sampler can build and compare: scalars, and fixed arrays and simd vectors of them.
struct Shape {
    enum class Kind { Bool, Integer, Array, Vector } kind = Kind::Bool;
    const Scalar* scalar = nullptr; // Integer
    unsigned count = 0;             // Array and Vector
    std::vector<Shape> element;     // one entry for Array and Vector
    std::string spelling;           // as the program names the type
    unsigned leaves() const {
        return element.empty() ? 1 : count * element[0].leaves();
    }
};
struct Generator {
    const Compilation& c;
    size_t first_declaration;

    // Aliases are followed by name through the module's own declarations: the test is
    // generated before types exist.
    std::string_view alias(std::string_view name) const {
        for (size_t at = first_declaration; at < c.ast.declarations.size(); ++at) {
            const auto& node = c.ast[c.ast.declarations[at]];
            if (node.kind == NodeKind::AssociatedBinding && !node.generics.count &&
                node.annotation() && c.atoms.get(node.name) == name) {
                return c.sources.text(c.ast[node.annotation()].span);
            }
        }
        return {};
    }
    static std::optional<unsigned> count(std::string_view text) {
        if (text.empty() || text.size() > 6 || !std::all_of(text.begin(), text.end(), [](char ch) {
                return ch >= '0' && ch <= '9';
            })) {
            return std::nullopt;
        }
        unsigned value = static_cast<unsigned>(std::stoul(std::string(text)));
        return value ? std::optional(value) : std::nullopt;
    }
    // The position of `separator` outside any bracket, or npos.
    static size_t top_level(std::string_view text, char separator) {
        int depth = 0;
        for (size_t i = 0; i < text.size(); ++i) {
            char ch = text[i];
            depth += ch == '<' || ch == '[' || ch == '(';
            depth -= ch == '>' || ch == ']' || ch == ')';
            if (ch == separator && depth == 0) {
                return i;
            }
        }
        return std::string_view::npos;
    }
    std::optional<Shape> shape(std::string_view written, unsigned depth = 0) const {
        auto text = compact(written);
        Shape result;
        result.spelling = text;
        if (depth > 8) {
            return std::nullopt;
        }
        if (text == "Bool") {
            return result;
        }
        for (const auto& scalar : scalars) {
            if (text == scalar.name) {
                result.kind = Shape::Kind::Integer;
                result.scalar = &scalar;
                return result;
            }
        }
        std::string_view inner;
        if (text.size() > 2 && text.front() == '[' && text.back() == ']') {
            result.kind = Shape::Kind::Array;
            inner = std::string_view(text).substr(1, text.size() - 2);
        } else if (text.starts_with("simd.Vector<") && text.back() == '>') {
            result.kind = Shape::Kind::Vector;
            inner = std::string_view(text).substr(12, text.size() - 13);
        } else {
            auto target = alias(text);
            auto resolved = target.empty() ? std::nullopt : shape(target, depth + 1);
            if (resolved) {
                resolved->spelling = text;
            }
            return resolved;
        }
        auto split = top_level(inner, result.kind == Shape::Kind::Array ? ';' : ',');
        if (split == std::string_view::npos) {
            return std::nullopt;
        }
        auto element = shape(inner.substr(0, split), depth + 1);
        auto size = count(inner.substr(split + 1));
        if (!element || !size ||
            (result.kind == Shape::Kind::Vector && !element->element.empty())) {
            return std::nullopt;
        }
        result.count = *size;
        result.element.push_back(std::move(*element));
        return result.leaves() <= leaf_limit ? std::optional(std::move(result)) : std::nullopt;
    }
    static std::string zero(const Shape& shape) {
        switch (shape.kind) {
        case Shape::Kind::Bool:
            return "false";
        case Shape::Kind::Integer:
            return std::string(shape.scalar->name) + "(0)";
        case Shape::Kind::Array:
            return "[" + zero(shape.element[0]) + "; " + std::to_string(shape.count) + "]";
        case Shape::Kind::Vector:
            return shape.spelling + "(lanes: [" + zero(shape.element[0]) + "; " +
                   std::to_string(shape.count) + "])";
        }
        return {};
    }
    // `body(place, leaf)` once per scalar of `place`, inside the loops that reach it.
    template <typename Body>
    static std::string each(const Shape& shape, std::string place, unsigned level,
                            std::string indent, const Body& body) {
        if (shape.element.empty()) {
            return indent + body(place, shape) + "\n";
        }
        auto index = "agreement_i" + std::to_string(level);
        place += shape.kind == Shape::Kind::Vector ? ".lanes[" + index + "]" : "[" + index + "]";
        return indent + "for " + index + " in 0..<" + std::to_string(shape.count) + " {\n" +
               each(shape.element[0], place, level + 1, indent + "    ", body) + indent + "}\n";
    }
    static std::string drawn(const Shape& leaf, const std::string& pattern) {
        if (leaf.kind == Shape::Kind::Bool) {
            return "(agreement_morava.element(" + pattern + ", width: 8, signed: false) & 1) == 1";
        }
        return std::string(leaf.scalar->name) + "(truncating: agreement_morava.element(" + pattern +
               ", width: " + std::to_string(leaf.scalar->bits) +
               ", signed: " + (leaf.scalar->is_signed ? "true" : "false") + "))";
    }

    // The source text of an expression. A node's span leaves out the parentheses around its
    // first and last operands, so the text is widened until its parentheses balance.
    std::string text(NodeId id) const {
        auto span = c.ast[id].span;
        std::string_view file = c.sources.file(span.file).text;
        int depth = 0, lowest = 0;
        for (auto at = span.begin; at < span.end; ++at) {
            depth += file[at] == '(';
            depth -= file[at] == ')';
            lowest = std::min(lowest, depth);
        }
        auto skip = [&](uint32_t& at, int step, char wanted) {
            auto next = step < 0 ? at - 1 : at;
            while (next < file.size() && std::isspace(static_cast<unsigned char>(file[next]))) {
                next += step;
            }
            if (next >= file.size() || file[next] != wanted) {
                return false;
            }
            at = step < 0 ? next : next + 1;
            return true;
        };
        for (int open = -lowest; open > 0 && span.begin > 0 && skip(span.begin, -1, '('); --open) {
        }
        for (int close = depth - lowest; close > 0 && skip(span.end, 1, ')'); --close) {
        }
        std::string result(file.substr(span.begin, span.end - span.begin));
        std::replace(result.begin(), result.end(), '\n', ' ');
        return result;
    }
    void conjuncts(NodeId id, std::vector<NodeId>& out, unsigned depth = 0) const {
        const auto& node = c.ast[id];
        if (node.kind == NodeKind::Binary && node.op == TokenKind::AndAnd && depth < 256) {
            conjuncts(node.lhs(), out, depth + 1);
            conjuncts(node.rhs(), out, depth + 1);
        } else {
            out.push_back(id);
        }
    }
    template <typename Visit> void walk(NodeId id, const Visit& visit, unsigned depth = 0) const {
        if (!id || depth > 256) {
            return;
        }
        visit(c.ast[id]);
        c.ast.for_each_child(id, [&](NodeId child) { walk(child, visit, depth + 1); });
    }
    // A `requires` clause states a proof obligation and may use logic that does not run.
    bool runs(NodeId id) const {
        bool result = true;
        walk(id, [&](const Node& node) {
            bool plain = node.kind == NodeKind::Name || node.kind == NodeKind::Integer ||
                         node.kind == NodeKind::Boolean || node.kind == NodeKind::Unary ||
                         node.kind == NodeKind::Member || node.kind == NodeKind::Index ||
                         (node.kind == NodeKind::Binary && node.op != TokenKind::Implies);
            result = result && plain;
        });
        return result;
    }
    std::optional<int64_t> integer(NodeId id) const {
        const auto* node = &c.ast[id];
        bool negative = false;
        if (node->kind == NodeKind::Unary && node->op == TokenKind::Minus) {
            negative = true;
            node = &c.ast[node->operand()];
        }
        if (node->kind != NodeKind::Integer) {
            return std::nullopt;
        }
        std::string digits;
        for (char ch : c.sources.text(node->span)) {
            if (ch != '_') {
                digits += ch;
            }
        }
        int base = digits.starts_with("0x")   ? 16
                   : digits.starts_with("0b") ? 2
                   : digits.starts_with("0o") ? 8
                                              : 10;
        errno = 0;
        char* end = nullptr;
        auto value = std::strtoull(digits.c_str() + (base == 10 ? 0 : 2), &end, base);
        if (errno || *end || value > uint64_t{1} << 62) {
            return std::nullopt;
        }
        return negative ? -static_cast<int64_t>(value) : static_cast<int64_t>(value);
    }

    struct Input {
        enum class Mode { Value, Inout, Read, Write } mode = Mode::Value;
        std::string name, label;
        Shape shape; // of the value, or of one element of a span
        int64_t low = 0, high = 0;
        bool bounded = false; // a 64-bit unsigned type keeps its whole range
        std::string count;    // spans: the expression giving the element count
        bool exact = false;
        bool span() const {
            return mode == Mode::Read || mode == Mode::Write;
        }
    };
    // The test for one pair, or the reason there is none.
    std::string pair(NodeId id, const std::string& name, const std::string& reference, NodeId where,
                     std::string& skip) const {
        const auto& function = c.ast[id];
        std::vector<Input> inputs;
        for (auto parameter_id : c.ast.children(id)) {
            const auto& parameter = c.ast[parameter_id];
            auto type = parameter.annotation()
                            ? compact(c.sources.text(c.ast[parameter.annotation()].span))
                            : std::string();
            Input input;
            input.name = std::string(c.atoms.get(parameter.name));
            auto label = c.atoms.get(parameter.label);
            input.label = label == "_" ? "" : std::string(label) + ": ";
            std::string_view value = type;
            if (parameter.modifiers & Inout) {
                input.mode = Input::Mode::Inout;
            } else if (type.starts_with("ReadSpan<") || type.starts_with("WriteSpan<")) {
                input.mode = type[0] == 'R' ? Input::Mode::Read : Input::Mode::Write;
                value = value.substr(type.find('<') + 1);
                value.remove_suffix(1);
            }
            auto built = parameter.modifiers & (Out | Consuming) ? std::nullopt : shape(value);
            if (!built) {
                skip = "parameter '" + input.name + "' of '" + name + "' has type '" + type +
                       "', which the sampler does not generate; write a @test";
                return {};
            }
            if (input.name == "test" || input.name.starts_with("agreement_")) {
                skip = "parameter '" + input.name + "' of '" + name +
                       "' has a name the generated test uses itself";
                return {};
            }
            input.shape = std::move(*built);
            if (const auto* scalar = input.shape.scalar) {
                input.bounded = scalar->is_signed || scalar->bits < 64;
                input.low = !scalar->is_signed   ? 0
                            : scalar->bits == 64 ? std::numeric_limits<int64_t>::min()
                                                 : -(int64_t{1} << (scalar->bits - 1));
                input.high = scalar->bits == 64
                                 ? std::numeric_limits<int64_t>::max()
                                 : (int64_t{1} << (scalar->bits - scalar->is_signed)) - 1;
                if (!input.bounded) {
                    input.low = std::numeric_limits<int64_t>::min();
                }
            }
            inputs.push_back(std::move(input));
        }
        std::optional<Shape> result;
        if (function.return_type()) {
            result = shape(c.sources.text(c.ast[function.return_type()].span));
            if (!result) {
                skip = "'" + name + "' returns '" +
                       std::string(c.sources.text(c.ast[function.return_type()].span)) +
                       "', which the generated test cannot compare";
                return {};
            }
        }
        auto find = [&](NodeId node) -> Input* {
            if (c.ast[node].kind != NodeKind::Name) {
                return nullptr;
            }
            auto spelled = c.atoms.get(c.ast[node].name);
            auto found = std::find_if(inputs.begin(), inputs.end(),
                                      [&](const Input& input) { return input.name == spelled; });
            return found == inputs.end() ? nullptr : &*found;
        };
        auto mentions_span = [&](NodeId node) {
            bool found = false;
            walk(node, [&](const Node& part) {
                if (part.kind == NodeKind::Name) {
                    auto spelled = c.atoms.get(part.name);
                    for (const auto& input : inputs) {
                        found = found || (input.span() && input.name == spelled);
                    }
                }
            });
            return found;
        };

        // The conditions on the inputs: the `where:` of the attribute, else the contract.
        std::vector<NodeId> conditions;
        if (where) {
            conjuncts(where, conditions);
        } else {
            for (auto clause : c.ast.children(function.contracts)) {
                if (c.atoms.get(c.ast[clause].name) != "requires") {
                    continue;
                }
                for (auto expression : c.ast.children(clause)) {
                    conjuncts(expression, conditions);
                }
            }
            for (auto condition : conditions) {
                if (!runs(condition)) {
                    skip = "the generated test cannot evaluate 'requires " + text(condition) +
                           "' of '" + name + "'; state its test inputs with @reference(" +
                           reference + ", where: ...)";
                    return {};
                }
            }
        }
        std::string plain, spanned;
        for (auto condition : conditions) {
            const auto& node = c.ast[condition];
            bool on_spans = mentions_span(condition);
            auto& joined = on_spans ? spanned : plain;
            joined += (joined.empty() ? "(" : " && (") + text(condition) + ")";
            if (node.kind != NodeKind::Binary) {
                continue;
            }
            for (bool mirrored : {false, true}) {
                auto subject = mirrored ? node.rhs() : node.lhs();
                auto other = mirrored ? node.lhs() : node.rhs();
                auto op = node.op;
                if (mirrored) {
                    op = op == TokenKind::Less           ? TokenKind::Greater
                         : op == TokenKind::LessEqual    ? TokenKind::GreaterEqual
                         : op == TokenKind::Greater      ? TokenKind::Less
                         : op == TokenKind::GreaterEqual ? TokenKind::LessEqual
                                                         : op;
                }
                if (auto* input = find(subject); input && input->shape.scalar && !input->span()) {
                    // A literal bound narrows what is drawn for an integer.
                    auto bound = integer(other);
                    if (!bound || input->mode != Input::Mode::Value) {
                        continue;
                    }
                    auto raise = [&](int64_t low) {
                        if (!input->bounded && low >= 0) {
                            input->bounded = true;
                            input->high = std::numeric_limits<int64_t>::max();
                        }
                        input->low = std::max(input->low, low);
                    };
                    auto lower = [&](int64_t high) {
                        if (!input->bounded) {
                            input->bounded = true;
                            input->low = std::max<int64_t>(input->low, 0);
                        }
                        input->high = std::min(input->high, high);
                    };
                    if (op == TokenKind::GreaterEqual || op == TokenKind::EqualEqual) {
                        raise(*bound);
                    }
                    if (op == TokenKind::Greater) {
                        raise(*bound + 1);
                    }
                    if (op == TokenKind::LessEqual || op == TokenKind::EqualEqual) {
                        lower(*bound);
                    }
                    if (op == TokenKind::Less) {
                        lower(*bound - 1);
                    }
                    continue;
                }
                // `span.count == n`, or the least count a `>=` allows, sizes a span.
                const auto& counted = c.ast[subject];
                auto* input = counted.kind == NodeKind::Member && counted.base() &&
                                      c.atoms.get(counted.name) == "count"
                                  ? find(counted.base())
                                  : nullptr;
                bool equal = op == TokenKind::EqualEqual;
                if (!input || !input->span() || mentions_span(other) || input->exact ||
                    (!equal && op != TokenKind::GreaterEqual && op != TokenKind::Greater) ||
                    (!equal && !input->count.empty())) {
                    continue;
                }
                input->count = "(" + text(other) + ")" + (op == TokenKind::Greater ? " + 1" : "");
                input->exact = equal;
            }
        }
        for (const auto& input : inputs) {
            if (input.span() && input.count.empty()) {
                skip = "nothing sizes the span '" + input.name + "' of '" + name + "': state '" +
                       input.name + ".count == ...' or '" + input.name + ".count >= ...' in " +
                       (where || !function.contracts.count
                            ? "@reference(" + reference + ", where: ...)"
                            : "its requires clauses");
                return {};
            }
            if (input.shape.scalar && !input.span() && input.low > input.high) {
                skip = "the bounds on '" + input.name + "' of '" + name + "' leave it no value";
                return {};
            }
        }

        const std::string in = "        ";
        const auto store = std::to_string(span_capacity + 2 * span_guard);
        const auto guard = std::to_string(span_guard);
        auto pattern = [&](const std::string& indent) {
            return indent + "let agreement_pattern = agreement_morava.pattern()\n";
        };
        auto fill = [&](const Shape& shape, const std::string& place, const std::string& indent) {
            return each(shape, place, 0, indent, [&](const std::string& at, const Shape& leaf) {
                return at + " = " + drawn(leaf, "agreement_pattern");
            });
        };
        std::string body = "@test func agreement_of_" + name +
                           "() {\n"
                           "    var agreement_morava = test.sampler(seed: 67)\n"
                           "    var agreement_checked = 0\n"
                           "    for agreement_sample in 0..<" +
                           std::to_string(samples) + " {\n";
        for (const auto& input : inputs) {
            if (input.span()) {
                continue;
            }
            const auto& shape = input.shape;
            if (shape.kind == Shape::Kind::Bool) {
                body += in + (input.mode == Input::Mode::Inout ? "var " : "let ") + input.name +
                        ": " + shape.spelling + " = agreement_morava.flag()\n";
            } else if (shape.scalar && input.mode == Input::Mode::Value) {
                const Scalar wide{"Int", 64, true};
                body += in + "let " + input.name + ": " + shape.spelling + " = " +
                        std::string(shape.scalar->name) + "(truncating: agreement_morava.between(" +
                        literal(wide, static_cast<uint64_t>(input.low)) + ", " +
                        literal(wide, static_cast<uint64_t>(input.high)) + "))\n";
            } else {
                body += in + "var " + input.name + ": " + shape.spelling + " = " + zero(shape) +
                        "\n" + in + "if true {\n" + pattern(in + "    ") +
                        fill(shape, input.name, in + "    ") + in + "}\n";
            }
            if (input.mode == Input::Mode::Inout) {
                body += in + "var agreement_" + input.name + "_other = " + input.name + "\n";
            }
        }
        if (!plain.empty()) {
            body += in + "if !(" + plain + ") {\n" + in + "    continue\n" + in + "}\n";
        }
        for (const auto& input : inputs) {
            if (!input.span()) {
                continue;
            }
            auto stored = "agreement_" + input.name;
            body += in + "let " + stored + "_count: Int = " + input.count + "\n" + in + "if " +
                    stored + "_count < 0 || " + stored + "_count > " +
                    std::to_string(span_capacity) + " {\n" + in + "    continue\n" + in + "}\n" +
                    in + "var " + stored + " = [" + zero(input.shape) + "; " + store + "]\n" + in +
                    "if true {\n" + pattern(in + "    ") + in + "    for agreement_at in 0..<" +
                    stored + "_count + " + std::to_string(2 * span_guard) + " {\n" +
                    fill(input.shape, stored + "[agreement_at]", in + "        ") + in + "    }\n" +
                    in + "}\n";
            if (input.mode == Input::Mode::Write) {
                body += in + "var " + stored + "_other = " + stored + "\n";
            }
        }
        auto slice = [&](const Input& input, bool other) {
            auto stored = "agreement_" + input.name;
            return stored + (other ? "_other" : "") + "[" + guard + "..<" + guard + " + " + stored +
                   "_count]";
        };
        if (!spanned.empty()) {
            body += in + "var agreement_meets = true\n" + in + "if true {\n";
            for (const auto& input : inputs) {
                if (input.span()) {
                    body += in + "    let " + input.name + " = " + slice(input, false) + "\n" + in +
                            "    let _ = " + input.name + ".count\n";
                }
            }
            body += in + "    agreement_meets = " + spanned + "\n" + in + "}\n" + in +
                    "if !agreement_meets {\n" + in + "    continue\n" + in + "}\n";
        }
        auto call = [&](const std::string& callee, bool other) {
            std::string text = callee + "(";
            for (size_t i = 0; i < inputs.size(); ++i) {
                const auto& input = inputs[i];
                text += (i ? ", " : "") + input.label;
                switch (input.mode) {
                case Input::Mode::Value:
                    text += input.name;
                    break;
                case Input::Mode::Inout:
                    text += other ? "&agreement_" + input.name + "_other" : "&" + input.name;
                    break;
                case Input::Mode::Read:
                    text += slice(input, false);
                    break;
                case Input::Mode::Write:
                    text += "inout " + slice(input, other);
                    break;
                }
            }
            return text + ")";
        };
        bool wrapped = function.modifiers & Unsafe;
        for (bool other : {false, true}) {
            auto invoked = call(other ? reference : name, other);
            if (result) {
                auto target = std::string(other ? "agreement_right" : "agreement_left");
                body +=
                    in + "var " + target + ": " + result->spelling + " = " + zero(*result) + "\n";
                invoked = target + " = " + invoked;
            }
            body += in + (wrapped ? "unsafe { " + invoked + " }" : invoked) + "\n";
        }
        // The first difference fails the test, naming the inputs that were not buffers.
        auto report = [&](const std::string& indent) {
            std::string text = indent + "var agreement_report = test.agreement_report(\"" + name +
                               "\", \"" + reference + "\", sample: agreement_sample)\n";
            for (const auto& input : inputs) {
                if (input.span()) {
                    text += indent + "agreement_report.input(\"" + input.name +
                            ".count\", agreement_" + input.name + "_count)\n";
                } else if (input.shape.element.empty() && input.mode == Input::Mode::Value) {
                    text += indent + "agreement_report.input(\"" + input.name + "\", " +
                            input.name + ")\n";
                }
            }
            return text;
        };
        auto compare = [&](const Shape& shape, const std::string& left, const std::string& right,
                           const std::string& indent, const std::string& place) {
            unsigned level = 0;
            std::string indices;
            for (const auto* at = &shape; !at->element.empty(); at = &at->element[0]) {
                indices += "agreement_report.index(agreement_i" + std::to_string(level++) + ")\n";
            }
            return each(shape, "", 0, indent, [&](const std::string& at, const Shape&) {
                // `each` indents only the first line: the rest is laid out here.
                std::string deep = indent + std::string(4 * level, ' ');
                std::string text = "if " + left + at + " != " + right + at + " {\n" +
                                   report(deep + "    ") + deep + "    " + place + "\n";
                for (size_t begin = 0; begin < indices.size();) {
                    auto end = indices.find('\n', begin);
                    text += deep + "    " + indices.substr(begin, end - begin) + "\n";
                    begin = end + 1;
                }
                return text + deep + "    agreement_report.differ(" + left + at + ", " + right +
                       at + ")\n" + deep + "}";
            });
        };
        if (result) {
            body += compare(*result, "agreement_left", "agreement_right", in,
                            "agreement_report.place(\"the result\")");
        }
        for (const auto& input : inputs) {
            auto stored = "agreement_" + input.name;
            if (input.mode == Input::Mode::Inout) {
                body += compare(input.shape, input.name, stored + "_other", in,
                                "agreement_report.place(\"" + input.name + "\")");
            } else if (input.mode == Input::Mode::Write) {
                body += in + "for agreement_at in 0..<" + stored + "_count + " +
                        std::to_string(2 * span_guard) + " {\n" +
                        compare(input.shape, stored + "[agreement_at]",
                                stored + "_other[agreement_at]", in + "    ",
                                "agreement_report.element(\"" + input.name + "\", agreement_at - " +
                                    guard + ", count: " + stored + "_count)") +
                        in + "}\n";
            }
        }
        body += in +
                "agreement_checked += 1\n    }\n"
                "    if agreement_checked == 0 {\n        test.agreement_unsampled(\"" +
                name + "\")\n    }\n}\n";
        return body;
    }
};
}

std::string agreement_tests(const Compilation& c, size_t first_declaration) {
    std::string source;
    Generator generator{c, first_declaration};
    for (size_t at = first_declaration; at < c.ast.declarations.size(); ++at) {
        auto id = c.ast.declarations[at];
        const auto& function = c.ast[id];
        if (function.kind != NodeKind::Function) {
            continue;
        }
        NodeId attribute;
        for (auto candidate : c.ast.children(function.attributes)) {
            if (c.atoms.get(c.ast[candidate].name) == "reference") {
                attribute = candidate;
            }
        }
        auto arguments = attribute ? c.ast.children(attribute) : std::span<const NodeId>{};
        bool conditioned =
            arguments.size() == 2 && c.atoms.get(c.ast[arguments[1]].name) == "where";
        if ((arguments.size() != 1 && !conditioned) || !c.ast[arguments[0]].operand() ||
            c.ast[arguments[0]].name) {
            continue; // No pair, or a malformed one that Collect reports.
        }
        auto name = std::string(c.atoms.get(function.name));
        auto reference = std::string(c.sources.text(c.ast[c.ast[arguments[0]].operand()].span));
        std::string skip;
        if (c.options.asm_references || (!asm_dialect(c.module.target.architecture) &&
                                         holds_asm_block(c.ast, function.body()))) {
            skip = "the asm of '" + name + "' is not built here: this build uses its reference";
        } else if (function.modifiers & Private) {
            skip = "'" + name + "' is private to its file";
        } else if (function.generics.count) {
            skip = "'" + name + "' is generic";
        }
        auto test =
            skip.empty()
                ? generator.pair(id, name, reference,
                                 conditioned ? c.ast[arguments[1]].operand() : NodeId{}, skip)
                : std::string();
        if (source.empty()) {
            source = "import test\n";
        }
        source += skip.empty() ? test
                               : "@test(skip: \"" + escaped(skip) + "\") func agreement_of_" +
                                     name + "() {}\n";
    }
    return source;
}
}
