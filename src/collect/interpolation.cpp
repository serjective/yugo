#include "collect.h"
#include <array>

namespace yugo::detail {
namespace {
constexpr std::array format_witnesses{
    std::pair{mir::Builtin::I8, "i8"},        std::pair{mir::Builtin::I16, "i16"},
    std::pair{mir::Builtin::I32, "i32"},      std::pair{mir::Builtin::I64, "int"},
    std::pair{mir::Builtin::U8, "u8"},        std::pair{mir::Builtin::U16, "u16"},
    std::pair{mir::Builtin::U32, "u32"},      std::pair{mir::Builtin::U64, "uint"},
    std::pair{mir::Builtin::F32, "f32"},      std::pair{mir::Builtin::F64, "f64"},
    std::pair{mir::Builtin::F16, "f16"},      std::pair{mir::Builtin::BF16, "bf16"},
    std::pair{mir::Builtin::Bool, "bool"},    std::pair{mir::Builtin::Char, "char"},
    std::pair{mir::Builtin::String, "string"}};
}

bool Collector::place_syntax(NodeId id) const {
    const auto& syntax = node(id);
    if (syntax.kind == NodeKind::Name) {
        return local(syntax.name) || named_global(name(syntax.name), id);
    }
    return syntax.kind == NodeKind::Member && syntax.base() && place_syntax(syntax.base());
}

sem::TypeId Collector::interpolation(NodeId id) {
    if (auto found = sem_.interpolations.find(id.value); found != sem_.interpolations.end()) {
        return info(id).type = info(found->second).type;
    }
    auto format = protocol_names_.find("core.Format");
    auto sink = protocol_names_.find("core.Sink");
    auto failure = sem_.types.named("core.FormatError");
    if (format == protocol_names_.end() || sink == protocol_names_.end() || !failure) {
        c_.diagnostics.emit({Severity::Error,
                             "E0228",
                             "string interpolation needs the core module",
                             node(id).span,
                             {},
                             {"add 'import core'"},
                             {}});
        return {};
    }
    const auto syntax = node(id);
    const auto segments_span = c_.ast.children(id);
    std::vector<NodeId> segments(segments_span.begin(), segments_span.end());
    if (segments.size() > 2 * 64 + 1) {
        error(id, "E0252", "a string interpolation has more than 64 interpolated values");
        return {};
    }
    auto span = syntax.span;
    auto add = [&](Node value) {
        auto added = c_.ast.add(std::move(value));
        sem_.info.resize(c_.ast.size());
        return added;
    };
    auto named = [&](NodeKind kind, std::string_view text) {
        Node value{kind, span};
        value.name = c_.atoms.intern(text);
        return value;
    };
    std::vector<NodeId> captures;
    for (size_t i = 1; i < segments.size(); i += 2) {
        auto expression = segments[i];
        Node capture = named(NodeKind::Capture, "$" + std::to_string(captures.size()));
        capture.span = node(expression).span;
        if (place_syntax(expression)) {
            Node borrowed{NodeKind::Unary, node(expression).span};
            borrowed.op = TokenKind::Borrow;
            borrowed.set_operand(expression);
            capture.set_initializer(add(borrowed));
        } else {
            capture.set_initializer(expression);
        }
        captures.push_back(add(capture));
    }
    Node parameter = named(NodeKind::Parameter, "$sink");
    parameter.modifiers = Inout;
    Node closure{NodeKind::Closure, span};
    closure.set_captures(c_.ast.list(captures));
    closure.children = c_.ast.list({add(parameter)});
    closure.modifiers = Safe;
    closure.set_body(add(Node{NodeKind::Block, span}));
    auto literal = add(closure);
    sem_.interpolations[id.value] = literal;

    ClosureContext context;
    sem::DynamicType erased;
    erased.protocol = sink->second;
    erased.protocol_name = "core.Sink";
    context.signature.parameters = {sem_.types.dynamic(std::move(erased))};
    context.signature.conventions = {mir::Convention::Inout};
    context.signature.result = sem_.types.result(sem_.types.tuple({}), failure);
    auto type = closure_with(literal, {}, &context);
    if (!type) {
        return {};
    }
    auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
    const auto fields = sem_.types.record(definition).fields;
    bool valid = true;
    std::vector<NodeId> statements;
    auto write = [&](NodeId receiver) {
        Node callee = named(NodeKind::Member, "format");
        callee.set_base(receiver);
        Node reference{NodeKind::Unary, span};
        reference.op = TokenKind::Amp;
        reference.set_operand(add(named(NodeKind::Name, "$sink")));
        Node argument{NodeKind::Argument, span};
        argument.set_operand(add(reference));
        Node call{NodeKind::Call, node(receiver).span};
        call.set_callee(add(callee));
        call.children = c_.ast.list({add(argument)});
        Node propagate{NodeKind::Unary, node(receiver).span};
        propagate.op = TokenKind::Question;
        propagate.set_operand(add(call));
        Node statement{NodeKind::ExpressionStatement, node(receiver).span};
        statement.set_operand(add(propagate));
        statements.push_back(add(statement));
    };
    for (size_t i = 0; i < segments.size(); ++i) {
        if (i % 2 == 0) {
            if (!c_.atoms.get(node(segments[i]).name).empty()) {
                // A literal receiver needs storage: `let $tN = "text"`.
                auto local = "$t" + std::to_string(i / 2);
                Node binding = named(NodeKind::Binding, local);
                binding.span = node(segments[i]).span;
                binding.set_initializer(segments[i]);
                statements.push_back(add(binding));
                Node receiver = named(NodeKind::Name, local);
                receiver.span = node(segments[i]).span;
                write(add(receiver));
            }
            continue;
        }
        auto index = i / 2;
        auto captured = fields.at(index).type;
        auto value = captured;
        Node receiver = named(NodeKind::Name, "$" + std::to_string(index));
        receiver.span = node(segments[i]).span;
        auto base = add(receiver);
        if (sem_.types[captured].kind == sem::TypeKind::Reference) {
            value = sem_.types.pointer(captured).element;
            Node pointee = named(NodeKind::Member, "pointee");
            pointee.span = receiver.span;
            pointee.set_base(base);
            base = add(pointee);
        }
        if (!sem_.types.conforms(value, format->second)) {
            Diagnostic explanation;
            if (explain_condition(value, format->second, explanation)) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0228",
                                     "'" + type_name(value) + "' does not conform to core.Format",
                                     node(segments[i]).span,
                                     std::move(explanation.labels),
                                     std::move(explanation.notes),
                                     {}});
                valid = false;
                continue;
            }
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0228",
                 "'" + type_name(value) + "' does not conform to core.Format",
                 node(segments[i]).span,
                 {},
                 sem_.types.structural(value)
                     ? structural_notes(value, format->second)
                     : std::vector<
                           std::string>{"interpolated values conform to core.Format; declare "
                                        "the conformance or interpolate a formatted field"},
                 {}});
            valid = false;
            continue;
        }
        write(base);
    }
    Node unit{NodeKind::Tuple, span};
    Node argument{NodeKind::Argument, span};
    argument.set_operand(add(unit));
    Node callee{NodeKind::Member, span};
    callee.name = c_.atoms.intern("ok");
    Node success{NodeKind::Call, span};
    success.set_callee(add(callee));
    success.children = c_.ast.list({add(argument)});
    Node done{NodeKind::Return, span};
    done.set_operand(add(success));
    statements.push_back(add(done));
    c_.ast[c_.ast[literal].body()].children = c_.ast.list(statements);
    auto lifted = sem_.types.record(definition).closure;
    if (!valid) {
        // Never checked, so it has no locals: analysis after errors must skip it.
        sem_.functions[lifted.value].body_checked = true;
        sem_.functions[lifted.value].body_errors = true;
        return {};
    }
    const auto& protocol = sem_.protocols[format->second.value];
    sem_.types[definition].protocols.push_back(format->second);
    for (auto requirement : protocol.inherited_requirements) {
        if (name(sem_.functions[requirement.value].name) == "format") {
            sem_.conformances[definition.value][requirement.value] = lifted;
        }
    }
    return info(id).type = type;
}

sem::TypeId Collector::interpolated_print(NodeId call, NodeId value) {
    auto line = sem_.names.find("io.print_line");
    if (line == sem_.names.end()) {
        c_.diagnostics.emit({Severity::Error,
                             "E0228",
                             "an interpolated print needs the io module",
                             node(value).span,
                             {},
                             {"add 'import io'; plain print accepts only a scalar or a static "
                              "string"},
                             {}});
        return {};
    }
    auto type = expression(value);
    if (!type) {
        return {};
    }
    info(call).resolution = sem::Resolution::Function;
    info(call).target = line->second.value;
    info(call).arguments = {{type, {}}};
    sem_.functions[function_.value].calls.push_back(call);
    return info(call).type = builtin(mir::Builtin::Void);
}

void Collector::declare_format_conformances() {
    auto format = protocol_names_.find("core.Format");
    if (format == protocol_names_.end()) {
        return;
    }
    for (auto [type, suffix] : format_witnesses) {
        (void)suffix;
        sem_.types[sem::builtin(type)].protocols.push_back(format->second);
    }
}
void Collector::bind_format_conformances() {
    auto format = protocol_names_.find("core.Format");
    if (format == protocol_names_.end()) {
        return;
    }
    const auto& protocol = sem_.protocols[format->second.value];
    for (auto [builtin_type, suffix] : format_witnesses) {
        auto type = sem::builtin(builtin_type);
        for (auto requirement : protocol.inherited_requirements) {
            auto implementation = sem_.names.find(std::string("core.format_") + suffix);
            if (implementation == sem_.names.end() ||
                !same_requirement(requirement, implementation->second, type, true)) {
                error(protocol.syntax, "E0251",
                      "missing or incompatible standard format implementation for '" +
                          type_name(type) + "'");
                continue;
            }
            sem_.conformances[type.value][requirement.value] = implementation->second;
            sem_.functions[implementation->second.value].builtin_witness = true;
        }
    }
}
}
