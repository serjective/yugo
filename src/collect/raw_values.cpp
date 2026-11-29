#include "collect.h"
#include "yugo/unicode.h"
#include <algorithm>

namespace yugo::detail {
namespace {
constexpr std::string_view synthesized_names[] = {"raw_value", "from_raw_value", "all_cases"};
}
NodeId Collector::raw_type_syntax(NodeId id) const {
    if (node(id).kind != NodeKind::Enum) {
        return {};
    }
    const auto bases = c_.ast.children(node(id).annotation());
    if (bases.empty()) {
        return {};
    }
    const auto first = bases.front();
    const auto spelling = name(node(first).name);
    if (node(first).kind != NodeKind::Type || !c_.ast.children(first).empty() ||
        sem::reflection_marker(spelling).read || spelling == "ZeroValid" ||
        spelling == "AnyBitsValid" || protocol_names_.contains(lookup_key(spelling, first))) {
        return {};
    }
    return first;
}
void Collector::raw_values(NodeId id, sem::TypeId type) {
    const auto members_span = c_.ast.children(id);
    const std::vector<NodeId> members(members_span.begin(), members_span.end());
    const auto representation = sem_.types.enumeration(type).representation;
    auto raw_syntax = raw_type_syntax(id);
    if (!raw_syntax && representation) {
        auto argument = enum_representations_.at(type.value);
        Node implied{NodeKind::Type, node(argument).span};
        implied.name = c_.atoms.intern(sem_.types[representation].name);
        raw_syntax = synthesized(std::move(implied));
    }
    if (!raw_syntax) {
        for (auto member : members) {
            if (node(member).kind == NodeKind::EnumCase && node(member).initializer()) {
                error(node(member).initializer(), "E0238",
                      "this enum declares no raw type; write it first after ':', as in "
                      "'enum " +
                          name(node(id).name) + ": Int'");
                return;
            }
        }
        return;
    }
    auto raw = resolve_type(raw_syntax);
    if (!raw) {
        return;
    }
    if (representation && raw != representation) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0846",
             "the raw type '" + type_name(raw) + "' differs from the enum's @repr(" +
                 type_name(representation) + ")",
             node(raw_syntax).span,
             {{node(enum_representations_.at(type.value)).span, "representation given here"}},
             {"a @repr enum's raw type is its representation; it may be omitted"},
             {}});
        return;
    }
    bool integer = sem_.types.integer(raw);
    bool character = raw == builtin(mir::Builtin::Char);
    bool text = raw == builtin(mir::Builtin::String);
    if (!integer && !character && !text) {
        error(raw_syntax, "E0238",
              "a raw type is an integer type, Char or StaticString, not '" + type_name(raw) + "'");
        return;
    }
    if (!sem_.types[type].parameters.empty()) {
        error(raw_syntax, "E0238", "an enum with generic parameters cannot declare raw values");
        return;
    }
    if (sem_.types.enumeration(type).noncopyable) {
        error(id, representation ? "E0846" : "E0238",
              "an enum with raw values is Copyable; remove 'noncopyable'");
        return;
    }
    auto raw_label = Label{node(raw_syntax).span,
                           representation ? "representation given here" : "raw type declared here"};
    struct Value {
        uint64_t integer = 0;
        std::string text;
        NodeId syntax;
    };
    std::vector<Value> values;
    auto spell = [&](const Value& value) {
        if (text) {
            return "\"" + value.text + "\"";
        }
        if (character) {
            char bytes[4];
            auto scalar = static_cast<uint32_t>(value.integer);
            return "'" + std::string(bytes, encode_utf8_scalar(scalar, bytes)) + "'";
        }
        return sem_.types.numeric(raw).is_signed
                   ? std::to_string(static_cast<int64_t>(value.integer))
                   : std::to_string(value.integer);
    };
    bool ok = true;
    for (auto member : members) {
        const auto syntax = node(member);
        if (syntax.kind != NodeKind::EnumCase) {
            continue;
        }
        if (!c_.ast.children(member).empty() || (syntax.marks & Conversion)) {
            c_.diagnostics.emit({Severity::Error,
                                 representation ? "E0846" : "E0238",
                                 representation
                                     ? "a case of a @repr enum cannot have a payload: the enum "
                                       "is stored as its raw value"
                                     : "a case of an enum with raw values cannot have a payload",
                                 syntax.span,
                                 {raw_label},
                                 {},
                                 {}});
            ok = false;
            continue;
        }
        Value value{0, {}, member};
        if (auto literal = syntax.initializer()) {
            const auto written = node(literal);
            bool negative = written.kind == NodeKind::Unary && written.op == TokenKind::Minus &&
                            node(written.operand()).kind == NodeKind::Integer;
            if (written.kind != NodeKind::Integer && written.kind != NodeKind::Byte &&
                written.kind != NodeKind::Character && written.kind != NodeKind::String &&
                !negative) {
                error(literal, "E0238",
                      "a raw value is a literal: an integer, a byte, a character or a string");
                ok = false;
                continue;
            }
            auto errors = c_.diagnostics.error_count();
            auto actual = expression(literal, raw);
            mismatch(literal, raw, actual);
            if (c_.diagnostics.error_count() != errors) {
                ok = false;
                continue;
            }
            value.integer = info(literal).integer;
            if (text) {
                value.text = name(written.name);
            }
        } else if (text) {
            value.text = name(syntax.name);
        } else if (character) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0238",
                                 "a Char raw value must be written",
                                 syntax.span,
                                 {raw_label},
                                 {},
                                 {}});
            ok = false;
            continue;
        } else if (!values.empty()) {
            auto scalar = sem_.types.numeric(raw);
            auto previous = values.back().integer;
            bool overflow =
                scalar.is_signed
                    ? static_cast<int64_t>(previous) ==
                          static_cast<int64_t>((uint64_t{1} << (scalar.bits - 1)) - 1)
                    : previous ==
                          (scalar.bits == 64 ? UINT64_MAX : (uint64_t{1} << scalar.bits) - 1);
            if (overflow) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0238",
                                     "the implicit raw value after " + spell(values.back()) +
                                         " overflows '" + type_name(raw) + "'",
                                     syntax.span,
                                     {{node(values.back().syntax).span, "previous case"}},
                                     {"write this case's raw value"},
                                     {}});
                ok = false;
                continue;
            }
            value.integer = previous + 1;
        }
        for (const auto& earlier : values) {
            if (text ? earlier.text == value.text : earlier.integer == value.integer) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0238",
                                     "raw value " + spell(value) + " repeats case '" +
                                         name(node(earlier.syntax).name) + "'",
                                     syntax.span,
                                     {{node(earlier.syntax).span, "first used here"}},
                                     {},
                                     {}});
                ok = false;
                break;
            }
        }
        values.push_back(std::move(value));
    }
    if (ok && values.empty() && representation) {
        error(enum_representations_.at(type.value), "E0846", "a @repr enum has at least one case");
    }
    if (!ok || values.empty()) {
        return;
    }
    if (representation) {
        auto bits = sem_.types.numeric(representation).bits;
        auto mask = bits == 64 ? UINT64_MAX : (uint64_t{1} << bits) - 1;
        auto& raw_values = sem_.types.enumeration(type).raw_values;
        for (const auto& value : values) {
            raw_values.push_back(value.integer & mask);
        }
    }
    // from_raw_value matches StaticString patterns with core's string equality.
    if (text && std::none_of(c_.source_modules.begin(), c_.source_modules.end(),
                             [](const SourceModule& module) { return module.name == "core"; })) {
        c_.diagnostics.emit({Severity::Error,
                             "E0238",
                             "StaticString raw values need the core module",
                             node(raw_syntax).span,
                             {},
                             {"add 'import core'"},
                             {}});
        return;
    }
    bool provided[3] = {true, true, true};
    for (auto member : members) {
        for (size_t i = 0; i < 3; ++i) {
            if (node(member).name && name(node(member).name) == synthesized_names[i] &&
                (node(member).kind == NodeKind::Function ||
                 node(member).kind == NodeKind::EnumCase ||
                 node(member).kind == NodeKind::Constant)) {
                const auto& syntax = node(member);
                const SourceSpan spelled{syntax.span.file, syntax.name_offset,
                                         syntax.name_offset +
                                             static_cast<uint32_t>(synthesized_names[i].size())};
                c_.diagnostics.emit({Severity::Error,
                                     "E0238",
                                     "'" + std::string(synthesized_names[i]) +
                                         "' is provided for enums with raw values",
                                     spelled,
                                     {raw_label},
                                     {"rename this member"},
                                     {}});
                provided[i] = false;
            }
        }
    }

    const auto declaration = node(id);
    const SourceSpan where{declaration.span.file, declaration.name_offset,
                           declaration.name_offset +
                               static_cast<uint32_t>(name(declaration.name).size())};
    const auto visibility = NodeModifier(declaration.modifiers & AccessModifiers);
    auto add = [&](Node n) {
        n.span = where;
        auto result = c_.ast.add(std::move(n));
        sem_.info.resize(c_.ast.size());
        return result;
    };
    auto named = [&](NodeKind kind, std::string_view spelling) {
        Node n{kind, where};
        n.name = c_.atoms.intern(spelling);
        return add(std::move(n));
    };
    auto literal = [&](const Value& value) {
        if (text) {
            return named(NodeKind::String, value.text);
        }
        if (character) {
            char bytes[4];
            auto length = encode_utf8_scalar(static_cast<uint32_t>(value.integer), bytes);
            return named(NodeKind::Character, std::string_view(bytes, length));
        }
        bool negative =
            sem_.types.numeric(raw).is_signed && static_cast<int64_t>(value.integer) < 0;
        auto result = add(Node{NodeKind::Integer, where});
        synthesized_literals_[result.value] =
            negative ? uint64_t{0} - value.integer : value.integer;
        if (!negative) {
            return result;
        }
        Node minus{NodeKind::Unary, where};
        minus.op = TokenKind::Minus;
        minus.set_operand(result);
        return add(std::move(minus));
    };
    auto block = [&](std::vector<NodeId> statements) {
        Node n{NodeKind::Block, where};
        n.children = c_.ast.list(statements);
        return add(std::move(n));
    };
    auto returning = [&](NodeId value) {
        Node n{NodeKind::Return, where};
        n.set_operand(value);
        return add(std::move(n));
    };
    auto arm = [&](std::vector<NodeId> patterns, NodeId result) {
        Node n{NodeKind::SwitchArm, where};
        n.children = c_.ast.list(patterns);
        n.set_body(block({returning(result)}));
        return add(std::move(n));
    };
    auto selection = [&](NodeId subject, std::vector<NodeId> arms) {
        Node n{NodeKind::Switch, where};
        n.set_operand(subject);
        n.children = c_.ast.list(arms);
        return add(std::move(n));
    };
    auto self_type = [&](bool optional) {
        Node n{NodeKind::Type, where};
        n.name = c_.atoms.intern("Self");
        n.marks = optional ? Optional : NodeMark{};
        return add(std::move(n));
    };
    auto function = [&](std::string_view spelling, NodeModifier modifiers,
                        std::vector<NodeId> parameters, NodeId result, NodeId body) {
        Node n{NodeKind::Function, where};
        n.name = c_.atoms.intern(spelling);
        n.name_offset = declaration.name_offset;
        // Safe in an unsafe module too: the members only read the enum and its literals.
        n.modifiers = visibility | modifiers | Safe;
        n.children = c_.ast.list(parameters);
        n.set_return_type(result);
        n.set_body(block({body}));
        auto function = add(std::move(n));
        synthesized_members_[id.value].push_back(function);
        sem_.synthesized[function.value] = id;
        return function;
    };
    if (provided[0]) {
        std::vector<NodeId> arms;
        for (const auto& value : values) {
            Node pattern{NodeKind::PatternConstructor, where};
            pattern.name = node(value.syntax).name;
            arms.push_back(arm({add(std::move(pattern))}, literal(value)));
        }
        auto raw_value = function("raw_value", {}, {}, raw_syntax,
                                  selection(named(NodeKind::Name, "self"), std::move(arms)));
        if (representation) {
            enum_bits_functions_.insert(raw_value.value);
        }
    }
    // A StaticString switch calls core's string equality, which constants cannot.
    const auto constant = text ? NodeModifier{} : CompileTime;
    if (provided[1]) {
        std::vector<NodeId> arms;
        for (const auto& value : values) {
            Node pattern{NodeKind::PatternLiteral, where};
            pattern.set_operand(literal(value));
            Node argument{NodeKind::Argument, where};
            Node member{NodeKind::Member, where};
            member.name = node(value.syntax).name;
            argument.set_operand(add(std::move(member)));
            Node some{NodeKind::Call, where};
            some.set_callee(named(NodeKind::Member, "some"));
            some.children = c_.ast.list({add(std::move(argument))});
            arms.push_back(arm({add(std::move(pattern))}, add(std::move(some))));
        }
        arms.push_back(arm({}, add(Node{NodeKind::Nil, where})));
        Node parameter{NodeKind::Parameter, where};
        parameter.name = c_.atoms.intern("raw");
        parameter.label = c_.atoms.intern("_");
        parameter.name_offset = declaration.name_offset;
        parameter.set_annotation(raw_syntax);
        function("from_raw_value", Static | constant, {add(std::move(parameter))}, self_type(true),
                 selection(named(NodeKind::Name, "raw"), std::move(arms)));
    }
    if (provided[2]) {
        std::vector<NodeId> cases;
        for (const auto& value : values) {
            Node member{NodeKind::Member, where};
            member.name = node(value.syntax).name;
            cases.push_back(add(std::move(member)));
        }
        Node array{NodeKind::Array, where};
        array.children = c_.ast.list(cases);
        auto count = add(Node{NodeKind::Integer, where});
        synthesized_literals_[count.value] = values.size();
        Node result{NodeKind::Type, where};
        result.name = c_.atoms.intern("FixedArray");
        result.children = c_.ast.list({self_type(false)});
        result.set_extent(count);
        function("all_cases", Static | CompileTime, {}, add(std::move(result)),
                 returning(add(std::move(array))));
    }
}
}
