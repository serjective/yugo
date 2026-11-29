#include "runs.h"
#include "encodings.h"
#include "engine.h"
#include "sexpr.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <cctype>
#include <chrono>
#include <random>
#include <sstream>

namespace yugo::proof::runs {
using Kind = Shape::Kind;

namespace {
bool buffer_type(Compilation& c, sem::TypeId type) {
    const auto& t = c.semantics.types[type];
    if (t.kind != sem::TypeKind::Record ||
        !(t.name.starts_with("core.Buffer<") || t.name.starts_with("Buffer<"))) {
        return false;
    }
    const auto& fields = c.semantics.types.record(type).fields;
    return fields.size() == 1 && c.semantics.types[fields[0].type].kind == sem::TypeKind::Owner &&
           c.semantics.types.owner(fields[0].type).kind == cfg::OwnerKind::Storage;
}
bool private_fields(Compilation& c, sem::TypeId type, unsigned depth = 0) {
    auto& types = c.semantics.types;
    if (depth > 16 || !type || !types.valid(type)) {
        return false;
    }
    const auto& t = types[type];
    if (t.kind == sem::TypeKind::Record || t.kind == sem::TypeKind::Tuple) {
        if (t.declaration && t.kind == sem::TypeKind::Record) {
            for (auto member : c.ast.children(t.declaration)) {
                if (c.ast[member].kind == NodeKind::Field && (c.ast[member].modifiers & Private)) {
                    return true;
                }
            }
        }
        for (const auto& field : types.record(type).fields) {
            if (private_fields(c, field.type, depth + 1)) {
                return true;
            }
        }
    } else if (t.kind == sem::TypeKind::Enum) {
        for (const auto& variant : types.enumeration(type).variants) {
            if (private_fields(c, variant.payload, depth + 1)) {
                return true;
            }
        }
    }
    return false;
}
}

std::optional<Shape> shape(Compilation& c, sem::TypeId type, bool top, std::string& why,
                           unsigned depth, bool output) {
    auto& types = c.semantics.types;
    if (depth > 16) {
        why = "its values nest more than 16 levels deep";
        return std::nullopt;
    }
    Shape result;
    result.type = type;
    if (type == sem::builtin(mir::Builtin::Void)) {
        result.kind = Kind::Unit;
        return result;
    }
    if (type == sem::builtin(mir::Builtin::Bool)) {
        result.kind = Kind::Bool;
        return result;
    }
    if (types[type].kind == sem::TypeKind::Char) {
        result.kind = Kind::Char;
        result.bits = 21;
        return result;
    }
    if (types.integer(type)) {
        auto scalar = types.numeric(type);
        if (scalar.bits > 64) {
            why = "integers wider than 64 bits are not sampled";
            return std::nullopt;
        }
        result.kind = Kind::Integer;
        result.bits = scalar.bits;
        result.is_signed = scalar.is_signed;
        return result;
    }
    const auto& t = types[type];
    auto element = [&](sem::TypeId of) -> bool {
        auto inner = shape(c, of, false, why, depth + 1, output);
        if (!inner) {
            return false;
        }
        result.fields.push_back(std::move(*inner));
        return true;
    };
    switch (t.kind) {
    case sem::TypeKind::Record:
    case sem::TypeKind::Tuple: {
        const auto& record = types.record(type);
        if (record.closure || record.callable) {
            why = "closures run only through their callers";
            return std::nullopt;
        }
        if (buffer_type(c, type)) {
            if (!top && !output) {
                why = "a buffer inside another value is not built by drivers yet";
                return std::nullopt;
            }
            result.kind = Kind::Buffer;
            if (!element(types.owner(record.fields[0].type).element)) {
                return std::nullopt;
            }
            return result;
        }
        if (record.destructor || record.scoped || record.noncopyable) {
            why = "'" + t.name + "' is not a plain copyable value";
            return std::nullopt;
        }
        if (!output && private_fields(c, type)) {
            why = "'" + t.name + "' has private fields, which a driver cannot set";
            return std::nullopt;
        }
        result.kind = Kind::Record;
        result.tuple = t.kind == sem::TypeKind::Tuple;
        for (const auto& field : record.fields) {
            if (!element(field.type)) {
                return std::nullopt;
            }
        }
        return result;
    }
    case sem::TypeKind::Enum: {
        const auto& enumeration = types.enumeration(type);
        if (enumeration.variants.empty() || enumeration.noncopyable) {
            why = "'" + t.name + "' has no copyable values";
            return std::nullopt;
        }
        result.kind = Kind::Enum;
        for (const auto& variant : enumeration.variants) {
            std::vector<Shape> payload;
            for (const auto& field : types.record(variant.payload).fields) {
                auto inner = shape(c, field.type, false, why, depth + 1, output);
                if (!inner) {
                    return std::nullopt;
                }
                payload.push_back(std::move(*inner));
            }
            result.variants.push_back(std::move(payload));
        }
        return result;
    }
    case sem::TypeKind::Array: {
        const auto& array = types.array(type);
        result.kind = Kind::Array;
        if (array.count.parameter) {
            result.size = array.count.parameter;
        } else if (array.count.value > 64) {
            why = "arrays of more than 64 elements are not sampled";
            return std::nullopt;
        } else {
            result.extent = array.count.value;
        }
        if (!element(array.element)) {
            return std::nullopt;
        }
        return result;
    }
    case sem::TypeKind::Span: {
        if (!top) {
            why = "a stored view cannot be built by a driver";
            return std::nullopt;
        }
        const auto span = types.span(type);
        result.kind = Kind::Span;
        result.writable = span.writable;
        if (!element(span.element)) {
            return std::nullopt;
        }
        if (result.fields[0].kind == Kind::Buffer) {
            why = "spans of buffers are not built by drivers";
            return std::nullopt;
        }
        return result;
    }
    case sem::TypeKind::Owner:
        if (top && types.owner(type).kind == cfg::OwnerKind::Allocator) {
            result.kind = Kind::Allocator;
            return result;
        }
        break;
    default:
        break;
    }
    why = "values of type '" + t.name + "' cannot be built by a driver";
    return std::nullopt;
}

Extents extents(const Signature& signature, const Input& input) {
    Extents result;
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        const auto kind = signature.parameters[i].shape.kind;
        result.counts.push_back(
            kind == Kind::Span || kind == Kind::Buffer ? input.arguments.at(i).elements.size() : 0);
    }
    result.sizes = input.sizes;
    return result;
}

namespace {
constexpr std::string_view marker = "@yugo-run ";

std::optional<Signature> signature(Compilation& c, FunctionId id, std::string& why) {
    const auto& proof = c.proofs.functions[id.value];
    const auto& runtime = c.semantics.functions[proof.executable.value];
    if (proof.requirement) {
        why = "protocol requirements have no body to run";
        return std::nullopt;
    }
    if (runtime.closure) {
        why = "closures run only through their callers";
        return std::nullopt;
    }
    if (runtime.owner) {
        why = "methods run only through their callers";
        return std::nullopt;
    }
    Signature result;
    for (auto generic : runtime.generics) {
        if (!c.semantics.types.parameter(generic).size) {
            why = "generic functions run only through their concrete callers";
            return std::nullopt;
        }
        result.sizes.push_back(generic);
    }
    for (const auto& parameter : runtime.parameters) {
        auto parameter_shape = shape(c, parameter.type, true, why);
        if (!parameter_shape) {
            why = "parameter '" + parameter.name + "': " + why;
            return std::nullopt;
        }
        result.parameters.push_back(
            {std::move(*parameter_shape), parameter.label, parameter.name, parameter.convention});
    }
    std::string unprinted;
    auto result_shape = shape(c, runtime.result, true, unprinted, 0, true);
    if (!result_shape || result_shape->kind == Kind::Span ||
        result_shape->kind == Kind::Allocator || private_fields(c, runtime.result)) {
        // Run without reading the result back: traps and writes are still checked.
        result.result.kind = Kind::Opaque;
        result.result.type = runtime.result;
        return result;
    }
    result.result = std::move(*result_shape);
    return result;
}

std::vector<__int128> literals(Compilation& c, FunctionId id) {
    std::set<__int128> found;
    const auto& proof = c.proofs.functions[id.value];
    std::vector<ExprId> pending(proof.preconditions.begin(), proof.preconditions.end());
    pending.insert(pending.end(), proof.postconditions.begin(), proof.postconditions.end());
    size_t visited = 0;
    while (!pending.empty() && ++visited < 4096) {
        const auto& expression = c.proofs.expressions.at(pending.back().value);
        pending.pop_back();
        if (expression.kind == ExprKind::Integer && expression.literal.size() < 19 &&
            !expression.literal.empty() &&
            expression.literal.find_first_not_of("0123456789") == std::string::npos) {
            found.insert(std::stoll(expression.literal));
        }
        pending.insert(pending.end(), expression.arguments.begin(), expression.arguments.end());
    }
    for (const auto& block : c.semantics.bodies.at(proof.executable.value).blocks) {
        for (const auto& instruction : block.instructions) {
            if (instruction.op == cfg::Op::Constant && instruction.integer < (uint64_t{1} << 32)) {
                found.insert(static_cast<__int128>(instruction.integer));
            }
        }
    }
    std::set<__int128> result;
    for (auto value : found) {
        for (__int128 delta = -1; delta <= 1; ++delta) {
            result.insert(value + delta);
            result.insert(-(value + delta));
        }
        if (result.size() > 96) {
            break;
        }
    }
    return {result.begin(), result.end()};
}

void key(const Concrete& value, std::string& out) {
    out += value.integer + (value.boolean ? "t" : "f") + std::to_string(value.variant) + ":" +
           std::to_string(value.capacity) + "[";
    for (const auto& element : value.elements) {
        key(element, out);
        out += ",";
    }
    out += "]";
}
std::string decimal(__int128 value) {
    if (value == 0) {
        return "0";
    }
    bool negative = value < 0;
    unsigned __int128 magnitude =
        negative ? static_cast<unsigned __int128>(-(value + 1)) + 1 : value;
    std::string digits;
    while (magnitude) {
        digits.push_back(static_cast<char>('0' + magnitude % 10));
        magnitude /= 10;
    }
    if (negative) {
        digits.push_back('-');
    }
    std::reverse(digits.begin(), digits.end());
    return digits;
}
std::pair<__int128, __int128> bounds(unsigned bits, bool is_signed) {
    if (is_signed) {
        __int128 half = static_cast<__int128>(1) << (bits - 1);
        return {-half, half - 1};
    }
    return {0, (static_cast<__int128>(1) << bits) - 1};
}

class Chooser {
  public:
    Chooser(uint64_t seed, const std::string& name, std::vector<__int128> dictionary)
        : dictionary_(std::move(dictionary)) {
        uint32_t hash = 2166136261u;
        for (char ch : name) {
            hash = (hash ^ static_cast<uint8_t>(ch)) * 16777619u;
        }
        std::seed_seq sequence{static_cast<uint32_t>(seed), static_cast<uint32_t>(seed >> 32),
                               hash};
        random_.seed(sequence);
    }
    uint64_t below(uint64_t limit) {
        return limit ? random_() % limit : 0;
    }
    Extents extents(const Signature& signature, unsigned limit) {
        Extents result;
        for (const auto& parameter : signature.parameters) {
            auto kind = parameter.shape.kind;
            result.counts.push_back(kind == Kind::Span || kind == Kind::Buffer ? below(limit + 1)
                                                                               : 0);
        }
        for (auto size : signature.sizes) {
            result.sizes[size.value] = below(limit + 1);
        }
        return result;
    }
    std::vector<std::optional<std::string>> hints(const std::vector<Leaf>& leaves,
                                                  unsigned odds = 2, bool force = false) {
        std::vector<std::optional<std::string>> result(leaves.size());
        // A forced draw hints one scalar leaf at least, so a retry differs from the solver's
        // default model.
        std::optional<size_t> forced;
        if (force) {
            std::vector<size_t> scalars;
            for (size_t i = 0; i < leaves.size(); ++i) {
                if (leaves[i].path.empty() ||
                    (leaves[i].path.back().kind != Step::Kind::Tag &&
                     leaves[i].path.back().kind != Step::Kind::Capacity)) {
                    scalars.push_back(i);
                }
            }
            if (!scalars.empty()) {
                forced = scalars[below(scalars.size())];
            }
        }
        std::map<std::string, std::vector<size_t>> tags;
        for (size_t i = 0; i < leaves.size(); ++i) {
            const auto& leaf = leaves[i];
            if (!leaf.path.empty() && leaf.path.back().kind == Step::Kind::Tag) {
                auto node = std::to_string(leaf.parameter);
                for (size_t k = 0; k + 1 < leaf.path.size(); ++k) {
                    const auto& step = leaf.path[k];
                    node += "/" + std::to_string(static_cast<int>(step.kind)) + "." +
                            std::to_string(step.index) + "." + std::to_string(step.variant);
                }
                tags[node].push_back(i);
                continue;
            }
            if (!leaf.path.empty() && leaf.path.back().kind == Step::Kind::Capacity) {
                continue;
            }
            if (below(odds) != 0 && forced != i) {
                continue;
            }
            if (leaf.kind == Kind::Bool) {
                result[i] = below(2) ? "true" : "false";
                continue;
            }
            auto [low, high] = bounds(leaf.bits, leaf.is_signed);
            __int128 value = 0;
            switch (below(10)) {
            case 0:
            case 1:
            case 2: {
                std::vector<__int128> inside;
                for (auto literal : dictionary_) {
                    if (literal >= low && literal <= high) {
                        inside.push_back(literal);
                    }
                }
                value = inside.empty() ? 0 : inside[below(inside.size())];
                break;
            }
            case 3:
            case 4: {
                const __int128 edges[] = {0, 1, -1, low, high};
                value = edges[below(5)];
                value = std::clamp(value, low, high);
                break;
            }
            case 5:
            case 6:
            case 7:
                value = std::clamp(static_cast<__int128>(below(257)) - 128, low, high);
                break;
            default: {
                auto span = static_cast<unsigned __int128>(high - low);
                unsigned __int128 draw =
                    (static_cast<unsigned __int128>(random_()) << 64) | random_();
                value = low + static_cast<__int128>(span == ~static_cast<unsigned __int128>(0)
                                                        ? draw
                                                        : draw % (span + 1));
                break;
            }
            }
            result[i] = decimal(value);
        }
        for (const auto& [_, members] : tags) {
            if (below(odds) == 0 || below(2) == 0) {
                result[members[below(members.size())]] = "true";
            }
        }
        return result;
    }

  private:
    std::mt19937_64 random_;
    std::vector<__int128> dictionary_;
};

std::string decimal_text(unsigned __int128 value) {
    std::string digits;
    do {
        digits.insert(digits.begin(), static_cast<char>('0' + static_cast<int>(value % 10)));
        value /= 10;
    } while (value);
    return digits;
}
std::optional<std::string> bit_vector(const sexpr::Node& value) {
    unsigned __int128 bits = 0;
    unsigned width = 0;
    if (!value.list && value.atom.size() > 2 && value.atom[0] == '#' &&
        (value.atom[1] == 'x' || value.atom[1] == 'b')) {
        const unsigned radix = value.atom[1] == 'x' ? 16 : 2;
        for (size_t i = 2; i < value.atom.size(); ++i) {
            auto ch = static_cast<char>(std::tolower(static_cast<unsigned char>(value.atom[i])));
            unsigned digit = ch >= '0' && ch <= '9'                  ? unsigned(ch - '0')
                             : radix == 16 && ch >= 'a' && ch <= 'f' ? unsigned(ch - 'a' + 10)
                                                                     : radix;
            if (digit >= radix || width + (radix == 16 ? 4 : 1) > 128) {
                return std::nullopt;
            }
            bits = bits * radix + digit;
            width += radix == 16 ? 4 : 1;
        }
    } else if (value.list && value.items.size() == 3 && value.items[0].atom == "_" &&
               value.items[1].atom.starts_with("bv") && !value.items[2].list) {
        const auto digits = value.items[1].atom.substr(2);
        const auto& size = value.items[2].atom;
        if (digits.empty() || digits.size() > 39 || size.empty() || size.size() > 3 ||
            digits.find_first_not_of("0123456789") != std::string::npos ||
            size.find_first_not_of("0123456789") != std::string::npos) {
            return std::nullopt;
        }
        for (char digit : digits) {
            bits = bits * 10 + static_cast<unsigned>(digit - '0');
        }
        width = static_cast<unsigned>(std::stoul(size));
    } else {
        return std::nullopt;
    }
    if (width == 0 || width > 128 || (width < 128 && bits >> width)) {
        return std::nullopt;
    }
    return "#" + decimal_text(bits) + "/" + std::to_string(width);
}
std::optional<std::string> integer_value(const std::string& text, bool is_signed) {
    if (!text.starts_with("#")) {
        return text;
    }
    auto slash = text.find('/');
    unsigned __int128 bits = 0;
    for (size_t i = 1; i < slash; ++i) {
        bits = bits * 10 + static_cast<unsigned>(text[i] - '0');
    }
    const auto width = static_cast<unsigned>(std::stoul(text.substr(slash + 1)));
    if (!is_signed || width == 0 || !((bits >> (width - 1)) & 1)) {
        return decimal_text(bits);
    }
    // Two's complement: the magnitude is 2^width - bits.
    auto magnitude = (width == 128 ? 0 : (static_cast<unsigned __int128>(1) << width)) - bits;
    return "-" + decimal_text(magnitude);
}
std::optional<std::vector<std::string>> values(const std::string& text) {
    std::vector<sexpr::Node> nodes;
    try {
        nodes = sexpr::read(text);
    } catch (const std::exception&) {
        return std::nullopt;
    }
    if (nodes.size() != 1 || !nodes[0].list) {
        return std::nullopt;
    }
    std::vector<std::string> result;
    for (const auto& pair : nodes[0].items) {
        if (!pair.list || pair.items.size() != 2) {
            return std::nullopt;
        }
        const auto& value = pair.items[1];
        if (!value.list && (value.atom == "true" || value.atom == "false" ||
                            (!value.atom.empty() &&
                             value.atom.find_first_not_of("0123456789") == std::string::npos))) {
            result.push_back(value.atom);
        } else if (value.list && value.items.size() == 2 && value.items[0].atom == "-" &&
                   !value.items[1].list && !value.items[1].atom.empty() &&
                   value.items[1].atom.find_first_not_of("0123456789") == std::string::npos) {
            result.push_back("-" + value.items[1].atom);
        } else if (auto bits = bit_vector(value)) {
            result.push_back(std::move(*bits));
        } else {
            return std::nullopt;
        }
    }
    return result;
}

Concrete skeleton(const Shape& shape, const Extents& extents, uint64_t count) {
    Concrete value;
    switch (shape.kind) {
    case Kind::Record:
        for (const auto& field : shape.fields) {
            value.elements.push_back(skeleton(field, extents, 0));
        }
        break;
    case Kind::Array: {
        auto n = shape.size ? extents.sizes.at(shape.size.value) : shape.extent;
        for (uint64_t i = 0; i < n; ++i) {
            value.elements.push_back(skeleton(shape.fields[0], extents, 0));
        }
        break;
    }
    case Kind::Span:
    case Kind::Buffer:
        for (uint64_t i = 0; i < count; ++i) {
            value.elements.push_back(skeleton(shape.fields[0], extents, 0));
        }
        break;
    case Kind::Enum:
        value.variant = UINT32_MAX;
        break;
    default:
        break;
    }
    return value;
}
Concrete* slot(Concrete& root, const Shape& shape, const std::vector<Step>& path,
               const Extents& extents) {
    Concrete* value = &root;
    const Shape* current = &shape;
    for (const auto& step : path) {
        switch (step.kind) {
        case Step::Kind::Field:
            current = &current->fields.at(step.index);
            value = &value->elements.at(step.index);
            break;
        case Step::Kind::Element:
            current = &current->fields.at(0);
            value = &value->elements.at(step.index);
            break;
        case Step::Kind::Payload:
            if (value->variant != step.variant) {
                return nullptr;
            }
            if (value->elements.empty()) {
                for (const auto& field : current->variants.at(step.variant)) {
                    value->elements.push_back(skeleton(field, extents, 0));
                }
            }
            value = &value->elements.at(step.index);
            current = &current->variants[step.variant].at(step.index);
            break;
        case Step::Kind::Tag:
        case Step::Kind::Capacity:
            return value;
        }
    }
    return value;
}
std::optional<Input> decode(const Signature& signature, const Extents& extents,
                            const std::vector<Leaf>& leaves, const std::string& text) {
    auto chosen = values(text);
    // Without leaves the query asked for one placeholder value.
    if (!chosen || (chosen->size() != leaves.size() && !(leaves.empty() && chosen->size() == 1))) {
        return std::nullopt;
    }
    Input input;
    input.sizes = extents.sizes;
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        input.arguments.push_back(
            skeleton(signature.parameters[i].shape, extents, extents.counts.at(i)));
    }
    // Cases first, so payloads land only in the active one.
    for (size_t i = 0; i < leaves.size(); ++i) {
        const auto& leaf = leaves[i];
        if (leaf.path.empty() || leaf.path.back().kind != Step::Kind::Tag ||
            (*chosen)[i] != "true") {
            continue;
        }
        auto* node = slot(input.arguments.at(leaf.parameter),
                          signature.parameters[leaf.parameter].shape, leaf.path, extents);
        if (node && node->variant == UINT32_MAX) {
            node->variant = leaf.path.back().variant;
        }
    }
    for (size_t i = 0; i < leaves.size(); ++i) {
        const auto& leaf = leaves[i];
        auto* node = slot(input.arguments.at(leaf.parameter),
                          signature.parameters[leaf.parameter].shape, leaf.path, extents);
        if (!node || (!leaf.path.empty() && leaf.path.back().kind == Step::Kind::Tag)) {
            continue;
        }
        if (!leaf.path.empty() && leaf.path.back().kind == Step::Kind::Capacity) {
            if ((*chosen)[i].starts_with("-") || (*chosen)[i].starts_with("#")) {
                return std::nullopt;
            }
            node->capacity = std::stoull((*chosen)[i]);
        } else if (leaf.kind == Kind::Bool) {
            node->boolean = (*chosen)[i] == "true";
        } else {
            node->integer = *integer_value((*chosen)[i], leaf.is_signed);
        }
    }
    // A case whose payload has no leaves still needs its (empty) payload values.
    std::function<bool(Concrete&, const Shape&)> complete = [&](Concrete& value,
                                                                const Shape& shape) {
        if (shape.kind == Kind::Enum) {
            if (value.variant >= shape.variants.size()) {
                return false;
            }
            if (value.elements.size() != shape.variants[value.variant].size()) {
                value.elements.clear();
                for (const auto& field : shape.variants[value.variant]) {
                    value.elements.push_back(skeleton(field, extents, 0));
                }
            }
            for (size_t i = 0; i < value.elements.size(); ++i) {
                if (!complete(value.elements[i], shape.variants[value.variant][i])) {
                    return false;
                }
            }
            return true;
        }
        for (size_t i = 0; i < value.elements.size(); ++i) {
            const auto& inner = shape.kind == Kind::Record ? shape.fields[i] : shape.fields.at(0);
            if (!complete(value.elements[i], inner)) {
                return false;
            }
        }
        return true;
    };
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        if (!complete(input.arguments[i], signature.parameters[i].shape)) {
            return std::nullopt;
        }
    }
    return input;
}

bool holds_buffer(const Shape& shape);

class Source {
  public:
    Source(Compilation& c, std::string root) : c_(c), root_(std::move(root)) {}
    std::set<std::string> modules;
    std::map<uint32_t, uint64_t> sizes;

    std::string type(sem::TypeId type) {
        auto& types = c_.semantics.types;
        const auto& t = types[type];
        if (t.kind == sem::TypeKind::Array) {
            const auto& array = types.array(type);
            return "[" + this->type(array.element) + "; " + size(array.count) + "]";
        }
        if (t.kind == sem::TypeKind::Tuple) {
            const auto fields = types.record(type).fields;
            std::string name = "(";
            for (size_t i = 0; i < fields.size(); ++i) {
                name += (i ? ", " : "") + this->type(fields[i].type);
            }
            return name + (fields.size() == 1 ? ",)" : ")");
        }
        if (t.kind == sem::TypeKind::Enum) {
            const auto& enumeration = types.enumeration(type);
            if (enumeration.family != mir::EnumFamily::User) {
                const auto variants = enumeration.variants;
                auto payload = [&](size_t index) {
                    return this->type(types.record(variants[index].payload).fields.at(0).type);
                };
                if (enumeration.family == mir::EnumFamily::Optional) {
                    return "Optional<" + payload(1) + ">";
                }
                return "Result<" + payload(0) + ", " + payload(1) + ">";
            }
        }
        if (t.definition) {
            const auto arguments = t.arguments;
            std::string name = this->type(t.definition) + "<";
            for (size_t i = 0; i < arguments.size(); ++i) {
                const auto& argument = arguments[i];
                name += (i ? ", " : "") +
                        (argument.type ? this->type(argument.type) : size(argument.size));
            }
            return name + ">";
        }
        auto name = t.name;
        if (name.starts_with(root_ + ".")) {
            name = name.substr(root_.size() + 1);
        }
        for (const auto& module : c_.source_modules) {
            if (!module.name.empty() && module.name != root_ &&
                name.find(module.name + ".") != std::string::npos) {
                modules.insert(module.name);
            }
        }
        return name;
    }
    std::string size(sem::Size count) const {
        if (!count.parameter) {
            return std::to_string(count.value);
        }
        if (auto found = sizes.find(count.parameter.value); found != sizes.end()) {
            return std::to_string(found->second);
        }
        return c_.semantics.types.parameter(count.parameter).display_name;
    }
    std::string value(const Shape& shape, const Concrete& value) {
        auto& types = c_.semantics.types;
        switch (shape.kind) {
        case Kind::Bool:
            return value.boolean ? "true" : "false";
        case Kind::Integer: {
            auto [low, high] = bounds(shape.bits, shape.is_signed);
            (void)high;
            if (shape.is_signed && value.integer == decimal(low)) {
                return "(" + decimal(low + 1) + " - 1)";
            }
            return value.integer.starts_with("-") ? "(" + value.integer + ")" : value.integer;
        }
        case Kind::Char:
            return "Char(UInt(" + value.integer + "))";
        case Kind::Record: {
            const auto& fields = types.record(shape.type).fields;
            std::string text = shape.tuple ? "(" : this->type(shape.type) + "(";
            for (size_t i = 0; i < shape.fields.size(); ++i) {
                text += (i ? ", " : "") + (shape.tuple ? "" : fields[i].name + ": ") +
                        this->value(shape.fields[i], value.elements.at(i));
            }
            return text + (shape.tuple && shape.fields.size() == 1 ? ",)" : ")");
        }
        case Kind::Enum: {
            const auto& variant = types.enumeration(shape.type).variants.at(value.variant);
            std::string text = "." + variant.name;
            if (!shape.variants[value.variant].empty()) {
                text += "(";
                for (size_t i = 0; i < shape.variants[value.variant].size(); ++i) {
                    text += (i ? ", " : "") +
                            (variant.payload_labels.empty() ? ""
                                                            : variant.payload_labels.at(i) + ": ") +
                            this->value(shape.variants[value.variant][i], value.elements.at(i));
                }
                text += ")";
            }
            return text;
        }
        case Kind::Array: {
            std::string text = "[";
            for (size_t i = 0; i < value.elements.size(); ++i) {
                text += (i ? ", " : "") + this->value(shape.fields[0], value.elements[i]);
            }
            return text + "]";
        }
        default:
            throw std::logic_error("this value is built by statements");
        }
    }
    void print(const Shape& shape, const std::string& expression, std::string& out,
               const std::string& indent) {
        auto& types = c_.semantics.types;
        switch (shape.kind) {
        case Kind::Unit:
        case Kind::Allocator:
        case Kind::Opaque:
            return;
        case Kind::Bool:
        case Kind::Integer:
            out += indent + "print(" + expression + ")\n";
            return;
        case Kind::Char:
            out += indent + "print(UInt(" + expression + "))\n";
            return;
        case Kind::Record: {
            const auto& fields = types.record(shape.type).fields;
            for (size_t i = 0; i < shape.fields.size(); ++i) {
                print(shape.fields[i],
                      expression + "." + (shape.tuple ? std::to_string(i) : fields[i].name), out,
                      indent);
            }
            return;
        }
        case Kind::Enum: {
            const auto& variants = types.enumeration(shape.type).variants;
            // A noncopyable value (it holds a buffer) is printed once, by consuming it.
            out +=
                indent + "switch " + (holds_buffer(shape) ? "consume " : "") + expression + " {\n";
            for (uint32_t v = 0; v < variants.size(); ++v) {
                out += indent + "case ." + variants[v].name;
                std::vector<std::string> names;
                if (!shape.variants[v].empty()) {
                    out += "(";
                    for (size_t i = 0; i < shape.variants[v].size(); ++i) {
                        names.push_back("yugo_p" + std::to_string(++fresh_));
                        out += (i ? ", " : "") +
                               (variants[v].payload_labels.empty()
                                    ? ""
                                    : variants[v].payload_labels.at(i) + ": ") +
                               "let " + names.back();
                    }
                    out += ")";
                }
                out += ":\n" + indent + "    print(" + std::to_string(v) + ")\n";
                for (size_t i = 0; i < names.size(); ++i) {
                    print(shape.variants[v][i], names[i], out, indent + "    ");
                }
            }
            out += indent + "}\n";
            return;
        }
        case Kind::Array: {
            auto count = shape.size ? sizes.at(shape.size.value) : shape.extent;
            for (uint64_t i = 0; i < count; ++i) {
                print(shape.fields[0], expression + "[" + std::to_string(i) + "]", out, indent);
            }
            return;
        }
        case Kind::Span:
        case Kind::Buffer: {
            auto k = "yugo_k" + std::to_string(++fresh_), e = "yugo_e" + std::to_string(fresh_);
            out += indent + "print(" + expression + ".count())\n";
            if (shape.kind == Kind::Buffer) {
                out += indent + "print(" + expression + ".capacity())\n";
            }
            out += indent + "var " + k + " = 0\n" + indent + "while " + k + " < " + expression +
                   ".count() {\n" + indent + "    let " + e + " = " + expression + ".span()[" + k +
                   "]\n";
            print(shape.fields[0], e, out, indent + "    ");
            out += indent + "    " + k + " += 1\n" + indent + "}\n";
            return;
        }
        }
    }

  private:
    Compilation& c_;
    std::string root_;
    unsigned fresh_ = 0;
};

bool holds_buffer(const Shape& shape) {
    if (shape.kind == Kind::Buffer) {
        return true;
    }
    for (const auto& field : shape.fields) {
        if (holds_buffer(field)) {
            return true;
        }
    }
    for (const auto& variant : shape.variants) {
        for (const auto& field : variant) {
            if (holds_buffer(field)) {
                return true;
            }
        }
    }
    return false;
}

std::optional<Concrete> read(const Shape& shape, const std::vector<std::string>& lines, size_t& at,
                             const std::map<uint32_t, uint64_t>& sizes) {
    auto next = [&]() -> const std::string* { return at < lines.size() ? &lines[at++] : nullptr; };
    Concrete value;
    switch (shape.kind) {
    case Kind::Unit:
    case Kind::Allocator:
    case Kind::Opaque:
        return value;
    case Kind::Bool: {
        auto* line = next();
        if (!line || (*line != "true" && *line != "false")) {
            return std::nullopt;
        }
        value.boolean = *line == "true";
        return value;
    }
    case Kind::Integer:
    case Kind::Char: {
        auto* line = next();
        if (!line || line->empty()) {
            return std::nullopt;
        }
        auto digits = line->starts_with("-") ? line->substr(1) : *line;
        if (digits.empty() || digits.find_first_not_of("0123456789") != std::string::npos) {
            return std::nullopt;
        }
        value.integer = *line;
        return value;
    }
    case Kind::Record:
        for (const auto& field : shape.fields) {
            auto inner = read(field, lines, at, sizes);
            if (!inner) {
                return std::nullopt;
            }
            value.elements.push_back(std::move(*inner));
        }
        return value;
    case Kind::Enum: {
        auto* line = next();
        if (!line || line->empty() || line->find_first_not_of("0123456789") != std::string::npos ||
            line->size() > 6 || std::stoul(*line) >= shape.variants.size()) {
            return std::nullopt;
        }
        value.variant = static_cast<uint32_t>(std::stoul(*line));
        for (const auto& field : shape.variants[value.variant]) {
            auto inner = read(field, lines, at, sizes);
            if (!inner) {
                return std::nullopt;
            }
            value.elements.push_back(std::move(*inner));
        }
        return value;
    }
    case Kind::Array: {
        auto n = shape.size ? sizes.at(shape.size.value) : shape.extent;
        for (uint64_t i = 0; i < n; ++i) {
            auto inner = read(shape.fields[0], lines, at, sizes);
            if (!inner) {
                return std::nullopt;
            }
            value.elements.push_back(std::move(*inner));
        }
        return value;
    }
    case Kind::Span:
    case Kind::Buffer: {
        auto* count = next();
        if (!count || count->empty() || count->size() > 6 ||
            count->find_first_not_of("0123456789") != std::string::npos) {
            return std::nullopt;
        }
        if (shape.kind == Kind::Buffer) {
            auto* capacity = next();
            if (!capacity || capacity->empty() || capacity->size() > 19 ||
                capacity->find_first_not_of("0123456789") != std::string::npos) {
                return std::nullopt;
            }
            value.capacity = std::stoull(*capacity);
        }
        for (uint64_t i = 0; i < std::stoull(*count); ++i) {
            auto inner = read(shape.fields[0], lines, at, sizes);
            if (!inner) {
                return std::nullopt;
            }
            value.elements.push_back(std::move(*inner));
        }
        return value;
    }
    }
    return std::nullopt;
}

struct Run {
    size_t target = 0;
    Input input;
    std::optional<size_t> obligation;
    std::string name;
    std::string call;
    std::string test;
    Observation observation;
    std::string outcome, detail;
    SourceSpan span;
};

struct Plan {
    std::optional<Signature> signature;
    std::string untestable;
    std::string name;
    std::vector<size_t> runs;
};

std::string call_text(Source& source, const Plan& plan, const Signature& signature,
                      const Input& input) {
    std::string text = plan.name + "(";
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        const auto& parameter = signature.parameters[i];
        text += i ? ", " : "";
        if (parameter.label != "_" && !parameter.label.empty()) {
            text += parameter.label + ": ";
        }
        switch (parameter.shape.kind) {
        case Kind::Span:
        case Kind::Buffer: {
            text += "[";
            const auto& elements = input.arguments[i].elements;
            for (size_t k = 0; k < elements.size(); ++k) {
                text += (k ? ", " : "") + source.value(parameter.shape.fields[0], elements[k]);
            }
            text += "]";
            break;
        }
        case Kind::Allocator:
            text += "core.system_allocator()";
            break;
        default:
            text += source.value(parameter.shape, input.arguments[i]);
        }
    }
    return text + ")";
}

std::string driver(Source& source, const Plan& plan, const Signature& signature, const Run& run,
                   bool printing = true) {
    source.sizes = run.input.sizes;
    std::string out =
        printing ? "func " + run.name + "() {\n    print(\"" + std::string(marker) + "begin\")\n"
                 : "@test\nfunc " + run.name + "_regression() {\n";
    std::vector<std::string> arguments;
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        const auto& parameter = signature.parameters[i];
        const auto& shape = parameter.shape;
        const auto& value = run.input.arguments[i];
        auto local = "yugo_a" + std::to_string(i);
        std::string argument;
        switch (shape.kind) {
        case Kind::Span:
        case Kind::Buffer: {
            auto capacity = shape.kind == Kind::Buffer
                                ? std::max<uint64_t>(value.capacity, value.elements.size())
                                : value.elements.size();
            out += "    var " + local + " = core.buffer<" + source.type(shape.fields[0].type) +
                   ">(capacity: " + std::to_string(capacity) + ")\n";
            for (const auto& element : value.elements) {
                out += "    " + local + ".append(" + source.value(shape.fields[0], element) + ")\n";
            }
            if (shape.kind == Kind::Span) {
                argument = local + (shape.writable ? ".mutable_span()" : ".span()");
            } else if (parameter.convention == mir::Convention::Inout) {
                argument = "&" + local;
            } else if (parameter.convention == mir::Convention::Owned) {
                argument = "consume " + local;
            } else {
                argument = local;
            }
            break;
        }
        case Kind::Allocator:
            out += "    let " + local + " = core.system_allocator()\n";
            argument = local;
            break;
        default:
            out += std::string("    ") +
                   (parameter.convention == mir::Convention::Inout ? "var " : "let ") + local +
                   ": " + source.type(shape.type) + " = " + source.value(shape, value) + "\n";
            argument = (parameter.convention == mir::Convention::Inout ? "&" : "") + local;
        }
        if (parameter.label != "_" && !parameter.label.empty()) {
            argument = parameter.label + ": " + argument;
        }
        arguments.push_back(std::move(argument));
    }
    if (!printing) {
        out += "    " + std::string(signature.result.kind == Kind::Unit ? "" : "let _ = ") +
               plan.name + "(";
        for (size_t i = 0; i < arguments.size(); ++i) {
            out += (i ? ", " : "") + arguments[i];
        }
        return out + ")\n}\n";
    }
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        source.print(signature.parameters[i].shape, "yugo_a" + std::to_string(i), out, "    ");
    }
    out += "    print(\"" + std::string(marker) + "call\")\n    ";
    if (signature.result.kind != Kind::Unit) {
        out += "let yugo_result = ";
    }
    out += plan.name + "(";
    for (size_t i = 0; i < arguments.size(); ++i) {
        out += (i ? ", " : "") + arguments[i];
    }
    out += ")\n    print(\"" + std::string(marker) + "returned\")\n";
    source.print(signature.result, "yugo_result", out, "    ");
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        const auto& parameter = signature.parameters[i];
        if (parameter.convention == mir::Convention::Inout ||
            (parameter.shape.kind == Kind::Span && parameter.shape.writable)) {
            source.print(parameter.shape, "yugo_a" + std::to_string(i), out, "    ");
        }
    }
    out += "    print(\"" + std::string(marker) + "end\")\n}\n";
    return out;
}

void observe(const mir::Module& module, const Signature& signature, Run& run, uint64_t steps,
             Compilation& recompiled, Compilation& original) {
    auto& observation = run.observation;
    observation.input = run.input;
    mir::FunctionId entry;
    for (uint32_t i = 1; i < module.functions.size(); ++i) {
        const auto& name = module.functions[i].name;
        if (name == run.name || name.ends_with("." + run.name)) {
            entry = mir::FunctionId{i};
            break;
        }
    }
    if (!entry) {
        observation.detail = "the driver function was not lowered";
        return;
    }
    mir::InterpretOptions options;
    options.entry = entry;
    options.steps = steps;
    options.verified = true; // compilation verified the module; every run reuses it
    auto interpretation = mir::interpret(module, options);
    std::vector<std::string> lines;
    std::istringstream stream(interpretation.output);
    for (std::string line; std::getline(stream, line);) {
        lines.push_back(line);
    }
    auto find = [&](std::string_view what, size_t from) {
        auto expected = std::string(marker) + std::string(what);
        for (size_t i = from; i < lines.size(); ++i) {
            if (lines[i] == expected) {
                return i;
            }
        }
        return lines.size();
    };
    auto begin = find("begin", 0), call = find("call", begin);
    if (call == lines.size()) {
        observation.detail = "the driver stopped before the call: " + interpretation.error;
        return;
    }
    size_t at = begin + 1;
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        auto value = read(signature.parameters[i].shape, lines, at, run.input.sizes);
        if (!value) {
            observation.detail = "the driver printed an unreadable input";
            return;
        }
        if (signature.parameters[i].shape.kind != Kind::Allocator) {
            observation.input.arguments[i] = std::move(*value);
        }
    }
    auto returned = find("returned", call);
    if (returned == lines.size()) {
        if (interpretation.resource_limit) {
            observation.detail = "the interpreter budget ran out: " + interpretation.error;
            return;
        }
        observation.outcome = Observation::Outcome::Trap;
        observation.detail = interpretation.error;
        if (interpretation.trap_span.file) {
            const auto& file = recompiled.sources.file(interpretation.trap_span.file);
            if (auto found = original.sources.find(file.name)) {
                observation.span = {found, interpretation.trap_span.begin,
                                    interpretation.trap_span.end};
            }
        }
        return;
    }
    at = returned + 1;
    auto result = read(signature.result, lines, at, run.input.sizes);
    if (!result) {
        observation.detail = "the driver printed an unreadable result";
        return;
    }
    observation.result = std::move(*result);
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        const auto& parameter = signature.parameters[i];
        if (parameter.convention == mir::Convention::Inout ||
            (parameter.shape.kind == Kind::Span && parameter.shape.writable)) {
            auto value = read(parameter.shape, lines, at, run.input.sizes);
            if (!value) {
                observation.detail = "the driver printed an unreadable output";
                return;
            }
            observation.finals[static_cast<uint32_t>(i)] = std::move(*value);
        }
    }
    if (at >= lines.size() || lines[at] != std::string(marker) + "end") {
        observation.detail = "the driver's output did not end where expected";
        return;
    }
    observation.outcome = Observation::Outcome::Returned;
}

std::string replay_hint(Compilation& c, FunctionId id, const VerificationObligation& obligation) {
    if (obligation.kind == "invariant-step" || obligation.kind == "range-step") {
        return "strengthen-invariant";
    }
    const auto& proof = c.proofs.functions[id.value];
    const auto& span = obligation.span;
    const bool at_return = obligation.kind == "postcondition";
    auto before = [&](SourceSpan other) {
        return at_return || (other.file == span.file && other.begin <= span.begin);
    };
    if (auto body = c.proofs.bodies.find(proof.executable.value); body != c.proofs.bodies.end()) {
        for (const auto& [_, loop] : body->second.loops) {
            if (before(loop.span)) {
                return "invariant-too-weak";
            }
        }
    }
    for (const auto& block : c.semantics.bodies.at(proof.executable.value).blocks) {
        for (const auto& instruction : block.instructions) {
            if (instruction.op == cfg::Op::Call && before(instruction.span)) {
                return "strengthen-callee-postcondition";
            }
        }
    }
    return "needs-lemma-or-hint";
}
}

void execute(Compilation& c, VerificationReport& report, const std::vector<Target>& targets,
             const VerificationOptions& options, const std::map<uint32_t, uint32_t>& spec_groups,
             VerificationSolver& solver) {
    const auto& limits = options.limits;
    // A sample is one of many: one the solver cannot find quickly is dropped.
    auto sample_limits = limits;
    sample_limits.obligation_ms = std::min(limits.obligation_ms, 1000u);
    report.runs = options.runs.count;
    report.run_seed = options.runs.seed;
    auto plain = options;
    plain.lean.certify = false;
    auto generator = [&](const Target& target) {
        return Generator(c, target.function, plain, target.recursive, target.proved, spec_groups);
    };
    const std::string root = c.source_modules.size() > 1 ? c.source_modules[1].name : "Main";
    auto clock = std::chrono::steady_clock::now();
    auto lap = [&](std::string phase) {
        auto now = std::chrono::steady_clock::now();
        c.timings.push_back(
            {std::move(phase), std::chrono::duration<double, std::milli>(now - clock).count()});
        clock = now;
    };
    std::vector<Plan> plans(targets.size());
    std::vector<Run> runs;
    for (size_t t = 0; t < targets.size(); ++t) {
        const auto& target = targets[t];
        auto& plan = plans[t];
        auto& function = report.functions.at(target.report);
        function.runs.requested = options.runs.count;
        const auto& runtime =
            c.semantics.functions[c.proofs.functions[target.function.value].executable.value];
        plan.name = runtime.qualified_name.starts_with(root + ".")
                        ? runtime.qualified_name.substr(root.size() + 1)
                        : runtime.qualified_name;
        if (!runtime.qualified_name.starts_with(root + ".")) {
            plan.untestable = "only functions of the root module run";
        } else {
            plan.signature = signature(c, target.function, plan.untestable);
        }
        if (!plan.signature) {
            for (auto& obligation : function.obligations) {
                if (obligation.status == VerificationStatus::Unproven &&
                    obligation.kind != "verification") {
                    obligation.execution = Replay{"not-replayable", "", plan.untestable, {}, {}};
                }
            }
            continue;
        }
        const auto& sig = *plan.signature;
        try {
            Chooser chooser(options.runs.seed, function.name, literals(c, target.function));
            auto sampler = generator(target);
            std::vector<SolverQuery> queries;
            std::vector<std::pair<Extents, std::vector<Leaf>>> shapes;
            for (unsigned k = 0; k < options.runs.count; ++k) {
                auto extents = chooser.extents(sig, limits.run_elements);
                auto leaves = sampler.leaves(sig, extents);
                queries.push_back(sampler.sample(sig, extents, chooser.hints(leaves)));
                shapes.push_back({std::move(extents), std::move(leaves)});
            }
            auto answers = solver.solve(queries, sample_limits);
            std::set<std::string> seen;
            auto accept = [&](size_t k, const SolverAnswer& answer) {
                if (answer.status != VerificationStatus::Proved || answer.values.empty()) {
                    return false;
                }
                auto input = decode(sig, shapes[k].first, shapes[k].second, answer.values);
                if (!input) {
                    return false;
                }
                std::string text;
                for (const auto& argument : input->arguments) {
                    key(argument, text);
                    text += ";";
                }
                for (const auto& [size, value] : input->sizes) {
                    text += std::to_string(size) + "=" + std::to_string(value) + ";";
                }
                if (!seen.insert(std::move(text)).second) {
                    return false;
                }
                Run run;
                run.target = t;
                run.input = std::move(*input);
                plan.runs.push_back(runs.size());
                runs.push_back(std::move(run));
                return true;
            };
            std::vector<size_t> pending;
            for (size_t k = 0; k < answers.size(); ++k) {
                if (!accept(k, answers[k])) {
                    pending.push_back(k);
                }
            }
            for (unsigned round = 0; round < 3 && !pending.empty(); ++round) {
                std::vector<SolverQuery> again;
                for (auto k : pending) {
                    again.push_back(sampler.sample(
                        sig, shapes[k].first,
                        round < 2 ? chooser.hints(shapes[k].second, 3 + 2 * round, true)
                                  : std::vector<std::optional<std::string>>{}));
                }
                auto results = solver.solve(again, sample_limits);
                std::vector<size_t> next;
                for (size_t i = 0; i < results.size(); ++i) {
                    if (!accept(pending[i], results[i])) {
                        next.push_back(pending[i]);
                    }
                }
                pending = std::move(next);
            }
            std::vector<size_t> unproven;
            for (size_t i = 0; i < function.obligations.size(); ++i) {
                const auto& obligation = function.obligations[i];
                if (obligation.status == VerificationStatus::Unproven &&
                    obligation.kind != "verification" && obligation.kind != "entry-consistency" &&
                    unproven.size() < limits.replays) {
                    unproven.push_back(i);
                } else if (obligation.status == VerificationStatus::Unproven &&
                           obligation.kind == "entry-consistency") {
                    function.obligations[i].execution =
                        Replay{"not-replayable", "", "no input meets the preconditions", {}, {}};
                }
            }
            if (!unproven.empty()) {
                auto prover = generator(target);
                auto generated = prover.run();
                std::optional<Generator> bit_prover;
                std::vector<int64_t> pairs;
                if (std::any_of(unproven.begin(), unproven.end(), [&](size_t i) {
                        return function.obligations[i].encoding == "bits";
                    })) {
                    try {
                        bit_prover.emplace(c, target.function, plain, target.recursive,
                                           target.proved, spec_groups, Encoding::Bits);
                        pairs = paired_obligations(generated, bit_prover->run());
                    } catch (const std::exception&) {
                        pairs.clear();
                    }
                }
                auto replaying = [&](size_t i) -> std::pair<Generator*, size_t> {
                    if (function.obligations[i].encoding == "bits" && i < pairs.size() &&
                        pairs[i] >= 0) {
                        return {&*bit_prover, static_cast<size_t>(pairs[i])};
                    }
                    return {&prover, i};
                };
                std::vector<SolverQuery> first;
                for (auto i : unproven) {
                    auto [replayer, index] = replaying(i);
                    first.push_back(replayer->replay_extents(sig, index, limits.run_elements));
                }
                auto counts = solver.solve(first, limits);
                std::vector<SolverQuery> leaves_queries;
                std::vector<std::pair<size_t, std::pair<Extents, std::vector<Leaf>>>> pending;
                for (size_t j = 0; j < unproven.size(); ++j) {
                    auto& obligation = function.obligations[unproven[j]];
                    auto chosen = counts[j].status == VerificationStatus::Proved
                                      ? values(counts[j].values)
                                      : std::nullopt;
                    if (!chosen) {
                        obligation.execution =
                            Replay{"not-replayable",
                                   "",
                                   counts[j].status == VerificationStatus::Unproven
                                       ? "the counterexample needs more than " +
                                             std::to_string(limits.run_elements) + " elements"
                                       : "the solver found no bounded counterexample",
                                   {},
                                   {}};
                        continue;
                    }
                    Extents extents;
                    size_t at = 0;
                    bool readable = true;
                    for (const auto& parameter : sig.parameters) {
                        auto kind = parameter.shape.kind;
                        if (kind == Kind::Span || kind == Kind::Buffer) {
                            readable &= at < chosen->size() && !(*chosen)[at].starts_with("-") &&
                                        !(*chosen)[at].starts_with("#");
                            extents.counts.push_back(readable ? std::stoull((*chosen)[at]) : 0);
                            ++at;
                        } else {
                            extents.counts.push_back(0);
                        }
                    }
                    for (auto size : sig.sizes) {
                        readable &= at < chosen->size() && !(*chosen)[at].starts_with("-") &&
                                    !(*chosen)[at].starts_with("#");
                        extents.sizes[size.value] = readable ? std::stoull((*chosen)[at]) : 0;
                        ++at;
                    }
                    if (!readable) {
                        obligation.execution =
                            Replay{"not-replayable", "", "unreadable solver values", {}, {}};
                        continue;
                    }
                    auto [replayer, index] = replaying(unproven[j]);
                    auto leaves = replayer->leaves(sig, extents);
                    leaves_queries.push_back(replayer->replay_leaves(sig, index, extents));
                    pending.push_back({unproven[j], {std::move(extents), std::move(leaves)}});
                }
                auto inputs = solver.solve(leaves_queries, limits);
                for (size_t j = 0; j < inputs.size(); ++j) {
                    auto& obligation = function.obligations[pending[j].first];
                    auto input = inputs[j].status == VerificationStatus::Proved
                                     ? decode(sig, pending[j].second.first,
                                              pending[j].second.second, inputs[j].values)
                                     : std::nullopt;
                    if (!input) {
                        obligation.execution =
                            Replay{"not-replayable",
                                   "",
                                   "the counterexample's input could not be read",
                                   {},
                                   {}};
                        continue;
                    }
                    Run run;
                    run.target = t;
                    run.input = std::move(*input);
                    run.obligation = pending[j].first;
                    plan.runs.push_back(runs.size());
                    runs.push_back(std::move(run));
                }
            }
        } catch (const std::exception& error) {
            plan.untestable = std::string("inputs could not be sampled: ") + error.what();
            plan.signature.reset();
        }
    }
    lap("verification runs: inputs");
    std::unique_ptr<Compilation> compiled;
    if (!runs.empty()) {
        if (!options.recompile) {
            for (auto& plan : plans) {
                if (plan.signature) {
                    plan.untestable = "this verification has no recompiler for driver code";
                    plan.signature.reset();
                }
            }
        }
        for (int attempt = 0; attempt < 2 && options.recompile; ++attempt) {
            Source source(c, root);
            std::string body;
            std::vector<std::pair<size_t, size_t>> lines;
            size_t counter = 0;
            for (size_t t = 0; t < plans.size(); ++t) {
                auto& plan = plans[t];
                size_t first = static_cast<size_t>(std::count(body.begin(), body.end(), '\n'));
                if (plan.signature) {
                    for (auto index : plan.runs) {
                        auto& run = runs[index];
                        run.name = "yugo_run_" + std::to_string(counter++);
                        run.call = call_text(source, plan, *plan.signature, run.input);
                        run.test = driver(source, plan, *plan.signature, run, false);
                        body += driver(source, plan, *plan.signature, run);
                    }
                }
                lines.push_back(
                    {first, static_cast<size_t>(std::count(body.begin(), body.end(), '\n'))});
            }
            std::string header = "import core\n";
            for (const auto& module : source.modules) {
                if (module != "core") {
                    header += "import " + module + "\n";
                }
            }
            const auto offset = static_cast<size_t>(std::count(header.begin(), header.end(), '\n'));
            SourceInput input{"<yugo-execution-checks>", header + body};
            compiled = options.recompile(input);
            if (compiled && compiled->ok()) {
                break;
            }
            std::set<size_t> failed;
            std::string first_error = compiled ? "" : "the program could not be compiled again";
            if (compiled) {
                for (const auto& diagnostic : compiled->diagnostics.all()) {
                    if (diagnostic.severity != Severity::Error) {
                        continue;
                    }
                    if (first_error.empty()) {
                        first_error = diagnostic.code + ": " + diagnostic.message;
                    }
                    if (!diagnostic.span.file ||
                        compiled->sources.file(diagnostic.span.file).name != input.name) {
                        continue;
                    }
                    auto line = compiled->sources.position(diagnostic.span).line;
                    for (size_t t = 0; t < lines.size(); ++t) {
                        if (line > lines[t].first + offset && line <= lines[t].second + offset) {
                            failed.insert(t);
                        }
                    }
                }
            }
            if (failed.empty()) {
                for (size_t t = 0; t < plans.size(); ++t) {
                    failed.insert(t);
                }
            }
            for (auto t : failed) {
                if (plans[t].signature) {
                    plans[t].untestable = "the generated driver did not compile: " + first_error;
                    plans[t].signature.reset();
                }
            }
            compiled.reset();
        }
    }
    lap("verification runs: driver");
    double interpret_ms = 0, check_ms = 0;
    for (size_t t = 0; t < targets.size(); ++t) {
        auto& plan = plans[t];
        auto& function = report.functions.at(targets[t].report);
        if (!plan.signature || !compiled) {
            if (!plan.untestable.empty()) {
                function.runs.untestable = plan.untestable;
            } else if (plan.runs.empty()) {
                function.runs.untestable = "no input meeting the preconditions was found within " +
                                           std::to_string(limits.run_elements) + " elements";
            }
            for (auto index : plan.runs) {
                if (auto obligation = runs[index].obligation) {
                    function.obligations[*obligation].execution =
                        Replay{"not-replayable", "", function.runs.untestable, {}, {}};
                }
            }
            continue;
        }
        const auto& sig = *plan.signature;
        if (std::none_of(plan.runs.begin(), plan.runs.end(),
                         [&](size_t index) { return !runs[index].obligation; })) {
            function.runs.untestable = "no input meeting the preconditions was found within " +
                                       std::to_string(limits.run_elements) + " elements";
        }
        std::vector<Observation> observations;
        auto interpret_start = std::chrono::steady_clock::now();
        for (auto index : plan.runs) {
            observe(compiled->module, sig, runs[index], limits.run_steps, *compiled, c);
            observations.push_back(runs[index].observation);
        }
        auto check_start = std::chrono::steady_clock::now();
        interpret_ms +=
            std::chrono::duration<double, std::milli>(check_start - interpret_start).count();
        try {
            std::vector<std::pair<size_t, size_t>> ranges;
            auto checker = generator(targets[t]);
            auto generated = checker.check(sig, observations, ranges);
            std::vector<SolverQuery> holds, possible;
            std::vector<size_t> open;
            for (size_t q = 0; q < generated.queries.size(); q += 2) {
                holds.push_back(std::move(generated.queries[q]));
            }
            auto held = solver.solve(holds, limits);
            std::vector<SolverAnswer> answers(generated.queries.size());
            for (size_t o = 0; o < held.size(); ++o) {
                if (held[o].status != VerificationStatus::Proved) {
                    possible.push_back(std::move(generated.queries[2 * o + 1]));
                    open.push_back(o);
                }
                answers[2 * o] = std::move(held[o]);
            }
            auto refuted = solver.solve(possible, limits);
            for (size_t i = 0; i < refuted.size(); ++i) {
                answers[2 * open[i] + 1] = std::move(refuted[i]);
            }
            for (size_t r = 0; r < plan.runs.size(); ++r) {
                auto& run = runs[plan.runs[r]];
                const auto& observation = run.observation;
                if (observation.outcome == Observation::Outcome::Inconclusive) {
                    run.outcome = "inconclusive";
                    run.detail = observation.detail;
                    continue;
                }
                std::string outcome =
                    observation.outcome == Observation::Outcome::Trap ? "trap" : "passed";
                std::string detail = observation.detail;
                SourceSpan span = observation.span;
                for (size_t o = ranges[r].first; o < ranges[r].second; ++o) {
                    const auto& obligation = generated.report.obligations[o];
                    if (answers.at(2 * o).status == VerificationStatus::Proved) {
                        continue;
                    }
                    const bool refuted =
                        answers.at(2 * o + 1).status == VerificationStatus::Unproven;
                    if (!refuted || obligation.kind == "run-requires") {
                        outcome = "inconclusive";
                        detail = refuted ? "the input does not meet a precondition"
                                         : "the solver could not decide the contract on this run";
                        span = obligation.span;
                        break;
                    }
                    if (outcome != "passed") {
                        continue;
                    }
                    outcome = obligation.kind == "frame" ? "frame" : "postcondition";
                    detail = obligation.goal;
                    span = obligation.span;
                }
                run.outcome = outcome;
                run.detail = detail;
                run.span = span;
            }
        } catch (const std::exception& error) {
            for (auto index : plan.runs) {
                runs[index].outcome = "inconclusive";
                runs[index].detail =
                    std::string("the contract could not be checked: ") + error.what();
            }
        }
        check_ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() -
                                                              check_start)
                        .count();
        // Sampled runs count; replays classify their obligations. A confirmed failure, from
        // a replay or from a sampled run on the same clause, is never downgraded.
        auto confirmed = [](const VerificationObligation& obligation) {
            return obligation.execution && obligation.execution->status == "confirmed";
        };
        for (auto index : plan.runs) {
            const auto& run = runs[index];
            Execution execution{run.call, run.outcome, run.detail, run.span};
            const bool failed =
                run.outcome == "trap" || run.outcome == "postcondition" || run.outcome == "frame";
            if (run.obligation) {
                auto& obligation = function.obligations[*run.obligation];
                Replay replay;
                replay.execution = execution;
                if (failed) {
                    replay.status = "confirmed";
                    replay.hint = "fix-code-or-contract";
                    replay.test = run.test;
                } else if (run.outcome == "passed") {
                    replay.status = "not-reproduced";
                    replay.hint = replay_hint(c, targets[t].function, obligation);
                } else {
                    replay.status = "not-replayable";
                    replay.reason = run.detail;
                }
                if (!confirmed(obligation)) {
                    obligation.execution = std::move(replay);
                }
                continue;
            }
            if (run.outcome == "passed") {
                ++function.runs.passed;
            } else if (failed) {
                ++function.runs.failed;
                if (function.runs.failures.size() < 8) {
                    function.runs.failures.push_back(execution);
                }
                for (auto& obligation : function.obligations) {
                    if (obligation.status == VerificationStatus::Proved || confirmed(obligation) ||
                        !run.span.file || obligation.span.file != run.span.file ||
                        obligation.span.begin > run.span.begin ||
                        obligation.span.end < run.span.begin) {
                        continue;
                    }
                    obligation.execution =
                        Replay{"confirmed", "fix-code-or-contract", "", execution, run.test};
                }
            } else {
                ++function.runs.inconclusive;
            }
        }
        if (function.status == VerificationStatus::Proved && function.runs.failed) {
            report.complete = false;
            report.error_code = "E0415";
        }
    }
    c.timings.push_back({"verification runs: interpreter", interpret_ms});
    c.timings.push_back({"verification runs: contracts", check_ms});
}
}
